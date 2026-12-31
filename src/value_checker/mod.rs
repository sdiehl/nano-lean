mod conv;
mod decl;
mod derive;
mod eval;
mod infer;
mod intern;
#[cfg(feature = "memocheck")]
mod memocheck;
mod pin;
mod primitive;
mod session;
#[cfg(feature = "vstats")]
mod stats;
mod tables;
#[cfg(test)]
mod tests;
mod value;
mod whnf;

use crate::checker::Limits;
use crate::checker::env::Decls;
use crate::resource::{Budget, stack_exhausted, stack_floor};
#[cfg(feature = "vstats")]
use crate::term::FxHashMap;
use crate::term::arena::Arena;
use crate::term::ctx::Ctx;
use crate::term::decl::Declar;
use crate::term::intern::{Names, Store};
use crate::term::level::Level;
use crate::term::ops::LEVEL_FORM;
use crate::term::outcome::{Decline, Failure, R, Stop};
use crate::term::ptr::{LevelPtr, LevelsPtr, NamePtr};
use crate::{ensure, reject};
use smallvec::SmallVec;
#[cfg(feature = "vstats")]
use stats::Stats;
use std::fmt;
use std::mem::take;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use tables::{POOL, Tables};
use value::{Head, K, Memo, Sub, V, Val};

pub(crate) use decl::{RecCheck, RecChecker};
pub use pin::pins;
pub use primitive::distrust;
pub use session::{BRIDGED, Session};
#[cfg(feature = "vstats")]
pub use stats::{RESETS, TOTAL, report};
pub use tables::cap_tables;

const ARENA_STRIDE_MASK: u64 = 1023;
const INCLUDED_MAX: usize = 8;

static EPOCH: AtomicU32 = AtomicU32::new(0);

/// Bumps a vstats counter by one or by `n`, or one of two counters by a condition.
macro_rules! stat {
    ($s:expr, $f:ident) => {
        #[cfg(feature = "vstats")]
        {
            $s.stats.$f += 1;
        }
    };
    ($s:expr, $f:ident, $n:expr) => {
        #[cfg(feature = "vstats")]
        {
            $s.stats.$f += ($n) as u64;
        }
    };
    ($s:expr, if $c:expr => $a:ident, $b:ident) => {
        #[cfg(feature = "vstats")]
        {
            if $c {
                $s.stats.$a += 1;
            } else {
                $s.stats.$b += 1;
            }
        }
    };
}
pub(crate) use stat;

struct Vc<'t, 'a: 't> {
    ctx: Ctx<'t, 'a>,
    names: Names<'t>,
    uparams: LevelsPtr<'t>,
    limit: u32,
    limits: Limits,
    steps_left: u64,
    /// The suspended outer step budget while an argument probe runs on its own.
    probe_outer: Option<u64>,
    next_local: u32,
    depth: usize,
    /// Bumped whenever a check depends on the universe parameters in scope.
    scoped: u64,
    included: SmallVec<[(LevelsPtr<'t>, bool); 4]>,
    empty_levels: LevelsPtr<'t>,
    dummy: V<'t>,
    fxk: u64,
    t: Tables<'t>,
    base: usize,
    floor: usize,
    fail: Option<Failure>,
    /// Set while a rule is derived over locals whose types are placeholders.
    deriving: bool,
    derivations: u32,
    /// Tags the memos this checker writes on values, so older ones read as absent.
    epoch: u32,
    #[cfg(feature = "memocheck")]
    audit: memocheck::Audit,
    #[cfg(feature = "vstats")]
    stats: Stats,
    #[cfg(feature = "vstats")]
    unfolded: FxHashMap<NamePtr<'t>, u64>,
}

impl Drop for Vc<'_, '_> {
    fn drop(&mut self) {
        let t = take(&mut self.t).recycle();
        POOL.with(|p| *p.borrow_mut() = Some(t));
    }
}

impl<'t, 'a: 't> Vc<'t, 'a> {
    pub fn new(store: &'a Store<'a>, arena: &'t Arena, limits: Limits) -> Self {
        let mut ctx = Ctx::new(store, arena);
        let e = ctx.levels(&[]);
        let z = ctx.zero();
        let dummy = arena.alloc(Val::new(K::Sort(z), false));
        Self {
            names: store.names,
            ctx,
            uparams: e,
            limit: 0,
            limits,
            steps_left: limits.steps,
            probe_outer: None,
            next_local: 0,
            depth: 0,
            scoped: 0,
            included: SmallVec::new(),
            empty_levels: e,
            dummy,
            fxk: tables::FX_K,
            t: POOL
                .with(|p| p.borrow_mut().take())
                .map_or_else(Default::default, tables::Spare::revive),
            base: arena.used_bytes(),
            floor: stack_floor(),
            fail: None,
            deriving: false,
            derivations: 0,
            epoch: EPOCH
                .try_update(Relaxed, Relaxed, |e| e.checked_add(1))
                .expect("value memo epochs exhausted")
                + 1,
            #[cfg(feature = "memocheck")]
            audit: Default::default(),
            #[cfg(feature = "vstats")]
            stats: Stats::default(),
            #[cfg(feature = "vstats")]
            unfolded: Default::default(),
        }
    }

    /// True only for the lookup a memocheck audit is recomputing.
    #[inline(always)]
    fn bypassed(&self) -> bool {
        #[cfg(feature = "memocheck")]
        return self.audit.bypass;
        #[cfg(not(feature = "memocheck"))]
        false
    }

    #[inline(always)]
    fn memo(&self, v: V<'t>) -> Option<&'t Memo<'t>> {
        v.memo.get().filter(|m| m.epoch.get() == self.epoch)
    }

    fn memo_of(&mut self, v: V<'t>) -> &'t Memo<'t> {
        match v.memo.get() {
            Some(m) => {
                if m.epoch.get() != self.epoch {
                    m.reset(self.epoch);
                }
                m
            }
            None => {
                let m = &*self.ctx.arena.alloc(Memo::default());
                m.epoch.set(self.epoch);
                v.memo.set(Some(m));
                m
            }
        }
    }

    fn used(&self) -> usize {
        self.ctx.arena.used_bytes() - self.base
    }

    #[cold]
    #[inline(never)]
    fn reject(&mut self, msg: fmt::Arguments<'_>) -> Stop {
        self.fail = Some(Failure::Rejected(msg.to_string()));
        Stop
    }

    #[cold]
    #[inline(never)]
    fn internal(&mut self, msg: &str) -> Stop {
        self.fail = Some(Failure::Internal(msg.to_owned()));
        Stop
    }

    #[cold]
    #[inline(never)]
    fn decline(&mut self, budget: Budget) -> Stop {
        self.fail = Some(Failure::Declined(Decline::Exhausted(budget)));
        Stop
    }

    /// The failure behind a `Stop` that reached the top of the check.
    fn failure(&mut self) -> Failure {
        Failure::escaped(&mut self.fail)
    }

    #[inline(always)]
    fn guard(&mut self) -> R<()> {
        if stack_exhausted(self.floor) {
            return Err(self.decline(Budget::Stack));
        }
        Ok(())
    }

    fn ensure_arena(&mut self) -> R<()> {
        if self.used() > self.limits.arena_bytes {
            return Err(self.decline(Budget::Arena));
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn tick(&mut self) -> R<()> {
        if self.tick_fast() {
            return Ok(());
        }
        self.tick_slow()
    }

    /// False means the step needs `tick_slow`. Frameless entries take a cold path then so
    /// nothing stays live across the call.
    #[inline(always)]
    fn tick_fast(&mut self) -> bool {
        if self.steps_left & ARENA_STRIDE_MASK >= 2 {
            self.steps_left -= 1;
            return true;
        }
        false
    }

    #[inline(never)]
    fn tick_slow(&mut self) -> R<()> {
        if self.steps_left == 0 {
            return Err(match self.probe_outer {
                Some(_) => Stop,
                None => self.decline(Budget::Work),
            });
        }
        self.steps_left -= 1;
        if self.steps_left & ARENA_STRIDE_MASK == 0 {
            self.ensure_arena()?;
        }
        Ok(())
    }

    fn level_eq(&mut self, a: LevelPtr<'t>, b: LevelPtr<'t>) -> R<bool> {
        let Some(r) = self.ctx.try_level_eq(a, b) else {
            reject!(self, "{LEVEL_FORM}")
        };
        Ok(r)
    }

    fn levels_eq(&mut self, a: LevelsPtr<'t>, b: LevelsPtr<'t>) -> R<bool> {
        let Some(r) = self.ctx.try_levels_eq(a, b) else {
            reject!(self, "{LEVEL_FORM}")
        };
        Ok(r)
    }

    fn leq(&mut self, a: LevelPtr<'t>, b: LevelPtr<'t>) -> R<bool> {
        let Some(r) = self.ctx.try_leq(a, b) else {
            reject!(self, "{LEVEL_FORM}")
        };
        Ok(r)
    }

    pub(crate) fn sub(&mut self, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> Sub<'t> {
        if ks.is_empty() || ks == vs {
            return Sub::ID;
        }
        stat!(self, sub_req);
        let pair = (ks, vs);
        let h = tables::fx_at(self.fxk, &pair);
        if let Some(p) = self.t.subs.find(h, |p| *p == pair) {
            return Sub(Some(p));
        }
        let p = self.ctx.arena.alloc(pair);
        stat!(self, b_sub, size_of_val(p));
        self.t.subs.insert(h, p);
        Sub(Some(p))
    }

    #[inline]
    fn subst_levels(&mut self, sub: Sub<'t>, levels: LevelsPtr<'t>) -> LevelsPtr<'t> {
        match sub.0 {
            Some(&(ks, vs)) => self.ctx.subst_levels(levels, ks, vs),
            None => levels,
        }
    }

    pub(crate) fn fresh_local(&mut self, ty: V<'t>) -> V<'t> {
        self.local(ty, None)
    }

    pub(crate) fn local(&mut self, ty: V<'t>, val: Option<V<'t>>) -> V<'t> {
        self.next_local = self.next_local.checked_add(1).expect("local ids exhausted");
        let id = self.next_local;
        // Ids are never reused, so interning could only miss.
        stat!(self, vals);
        stat!(self, b_val, size_of::<Val>());
        self.ctx
            .arena
            .alloc(Val::new(K::Neu(Head::Local(id, ty, val), &[]), true))
    }

    pub(crate) fn konst0(&mut self, n: Option<NamePtr<'t>>) -> R<V<'t>> {
        let Some(n) = n else {
            reject!(self, "missing builtin constant")
        };
        let e = self.ctx.levels(&[]);
        Ok(self.mk(K::Neu(Head::Const(n, e), &[]), false))
    }

    fn within(&mut self, ls: LevelsPtr<'t>) -> bool {
        if ls.is_empty() || ls == self.uparams {
            return true;
        }
        if let Some(&(_, ok)) = self.included.iter().find(|w| w.0 == ls) {
            return ok;
        }
        let ok = ls.iter().all(|l| self.uparams.contains(l));
        if self.included.len() < INCLUDED_MAX {
            self.included.push((ls, ok));
        }
        ok
    }

    fn check_level(&mut self, l: LevelPtr<'t>) -> R<()> {
        fn has_param(l: LevelPtr<'_>) -> bool {
            match *l {
                Level::Zero => false,
                Level::Succ(l, _) => has_param(l),
                Level::Max(l, r, _) | Level::IMax(l, r, _) => has_param(l) || has_param(r),
                Level::Param(..) => true,
            }
        }
        if has_param(l) {
            self.scoped += 1;
            ensure!(
                self,
                l.params_in(self.uparams),
                "undeclared universe parameter"
            );
        }
        Ok(())
    }
}

impl<'t, 'a: 't> Decls<'t> for Vc<'t, 'a> {
    #[inline]
    fn declar(&self, n: NamePtr<'t>) -> Option<Declar<'t>> {
        let i = n.decl_idx()?;
        (i < self.limit).then(|| self.ctx.store.declars[i as usize])
    }

    #[inline]
    fn names(&self) -> &Names<'t> {
        &self.names
    }
}
