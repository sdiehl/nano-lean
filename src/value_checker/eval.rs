use super::intern::{Ptrs, SpineHash};
use super::tables::{Mode, fx, fx_at};
use super::value::{Clo, Env, EnvNode, EnvObj, Frame, Head, K, Lazy, Lit, Sub, V, View, addr, key};
use super::{R, Vc, stat};
use crate::checker::env::Decls;
use crate::resource::stack_exhausted;
use crate::term::decl::Declar;
use crate::term::expr::{Expr, NLB_MASK, WIDE};
use crate::term::ptr::{ExprPtr, LevelPtr, LevelsPtr, NamePtr};
use crate::term::{FxHashMap, FxHashSet};
use crate::{ensure, reject};
use smallvec::SmallVec;
use std::cell::Cell;
use std::mem::MaybeUninit;
use std::num::NonZeroUsize;
use std::ptr;
use std::slice::Iter;

/// Arguments an application spine holds before evaluation spills to the heap.
pub(super) const SPINE: usize = 16;
pub(super) const WIDE_SPINE: usize = 32;

/// Only an unapplied neutral can go straight to the interning table.
enum AppHead<'t> {
    Bare(Head<'t>),
    Apply(V<'t>),
}

/// The evaluation key extends the projection key with the environment.
#[derive(Clone, Copy)]
pub(super) struct ExprHash {
    pub(super) exact: u64,
    pub(super) projected: u64,
}

const SHALLOW: u32 = 8;
/// A wide support at least `WIDE_FLOOR` long and this many times sparser than its span keeps the
/// environment: the dense frame would cost more to build and hash than the lookups it saves.
const SPARSE: usize = 4;
const WIDE_FLOOR: usize = 128;
const RUN: u32 = 64;
const EXACT: usize = 256;

impl<'t, 'a: 't> Vc<'t, 'a> {
    pub(crate) fn push(&mut self, env: Env<'t>, v: V<'t>) -> Env<'t> {
        stat!(self, push_req);
        let k = (addr(v), env.key());
        let open = v.open || env.open();
        stat!(self, push_open_req, open);
        let h = match self.t.envs[usize::from(open)].probe_hashed(fx_at(self.fxk, &k), &k) {
            Ok(&e) => return e,
            Err(h) => h,
        };
        self.push_new(env, v, open, h)
    }

    #[inline(never)]
    fn push_new(&mut self, env: Env<'t>, v: V<'t>, open: bool, h: u64) -> Env<'t> {
        let k = (addr(v), env.key());
        stat!(self, push_new);
        stat!(self, push_open_new, open);
        stat!(self, b_env, size_of::<EnvObj>());
        let (base, depth) = match env.view() {
            View::Node(n) => (n.base, n.depth),
            _ => (env, 0),
        };
        if depth >= RUN {
            return self.collapse(env, v, open, h, k);
        }
        let e = Env::new(self.ctx.arena.alloc(EnvObj::Node(EnvNode {
            head: v,
            tail: env,
            base,
            depth: depth + 1,
            open,
        })));
        self.t.envs[usize::from(open)].insert_new(h, k, e);
        e
    }

    /// A run deeper than `RUN` becomes a frame, so lookups stay within `RUN` steps of one.
    #[cold]
    #[inline(never)]
    fn collapse(
        &mut self,
        env: Env<'t>,
        v: V<'t>,
        open: bool,
        h: u64,
        k: (NonZeroUsize, usize),
    ) -> Env<'t> {
        let buf: Vec<V<'t>> = std::iter::once(v).chain(env.iter()).collect();
        let e = self.frame_in(&buf, open);
        self.t.envs[usize::from(open)].insert_new(h, k, e);
        e
    }

    /// Variables are read in place so the common lookup skips the call.
    #[inline(always)]
    pub(crate) fn eval(&mut self, env: Env<'t>, sub: Sub<'t>, e: ExprPtr<'t>) -> R<V<'t>> {
        if let Expr::Var { idx, .. } = *e {
            return match env.get(idx) {
                Some(v) => Ok(v),
                None => Err(self.reject(format_args!("unexpected bound variable"))),
            };
        }
        self.eval_compound(env, sub, e)
    }

    /// Inference and evaluation use the same key for a non-variable expression.
    #[inline(always)]
    pub(super) fn expr_hash(&self, env: Env<'t>, sub: Sub<'t>, e: ExprPtr<'t>) -> ExprHash {
        let projected = fx_at(self.fxk, &(e, sub));
        let exact = if e.closed() {
            projected
        } else {
            fx_at(self.fxk, &(e, sub, env.key()))
        };
        ExprHash { exact, projected }
    }

    fn eval_compound(&mut self, env: Env<'t>, sub: Sub<'t>, e: ExprPtr<'t>) -> R<V<'t>> {
        self.eval_hashed(env, sub, e, self.expr_hash(env, sub, e))
    }

    /// Hits return from a frameless probe. The body's frame is paid only on a miss.
    #[inline]
    pub(super) fn eval_hashed(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        hash: ExprHash,
    ) -> R<V<'t>> {
        let h = hash.exact;
        let closed = e.closed();
        let env = if closed { Env::EMPTY } else { env };
        match if closed {
            self.t.eval_closed.probe_hashed(h, &(e, sub))
        } else {
            self.t.eval_memo.probe_hashed(h, &(e, sub, env.key()))
        } {
            Ok(&v) => {
                stat!(self, memo_hits);
                #[cfg(feature = "memocheck")]
                self.audit_value("evaluation", v, |c| {
                    c.audit_bypass();
                    c.eval_miss(env, sub, e, closed, hash)
                });
                #[cfg(feature = "vstats")]
                {
                    match *e {
                        Expr::App { .. } => self.stats.hit_app += 1,
                        Expr::Lam { .. } => self.stats.hit_lam += 1,
                        Expr::Pi { .. } => self.stats.hit_pi += 1,
                        Expr::Let { .. } => self.stats.hit_let += 1,
                        _ => self.stats.hit_leaf += 1,
                    }
                    if closed {
                        self.stats.hit_closed += 1;
                    } else {
                        self.stats.hit_open += 1;
                    }
                }
                Ok(v)
            }
            Err(_) => self.eval_miss(env, sub, e, closed, hash),
        }
    }

    #[inline(never)]
    fn eval_miss(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        closed: bool,
        hash: ExprHash,
    ) -> R<V<'t>> {
        let h = hash.exact;
        let audited = self.bypassed();
        #[cfg(feature = "memocheck")]
        self.audit_entered();
        self.guard()?;
        stat!(self, evals);
        #[cfg(feature = "vstats")]
        match *e {
            Expr::App { .. } => self.stats.ev_app += 1,
            Expr::Lam { .. } => self.stats.ev_lam += 1,
            Expr::Pi { .. } => self.stats.ev_pi += 1,
            Expr::Let { .. } => self.stats.ev_let += 1,
            _ => self.stats.ev_other += 1,
        }
        self.tick()?;
        // The two innermost binders rarely both survive a change of environment.
        let proj =
            !closed && !audited && matches!(*e, Expr::App { sup, .. } if sup != 0 && sup != 0b11);
        let hp = hash.projected;
        if proj {
            stat!(self, eproj_probe);
            if let Some(&(o, v)) = self.t.eval_proj.find(hp, &(e, sub))
                && self.projects(o, env, e)
            {
                self.t.eval_memo.insert_new(h, (e, sub, env.key()), v);
                return Ok(v);
            }
        }
        let v = match *e {
            Expr::Var { idx, .. } => match env.get(idx) {
                Some(v) => v,
                None => reject!(self, "unexpected bound variable"),
            },
            Expr::Sort { level, .. } => {
                let l = self.subst_level(sub, level);
                self.mk(K::Sort(l), false)
            }
            Expr::Const { name, levels, .. } => {
                let ls = self.subst_levels(sub, levels);
                self.mk(K::Neu(Head::Const(name, ls), &[]), false)
            }
            Expr::App { fun, arg, .. } => 'app: {
                // Unary and binary applications need no stack of pending arguments.
                let Expr::App { fun: f, arg: x, .. } = *fun else {
                    break 'app self.eval_args(env, sub, fun, &[arg])?;
                };
                if !matches!(*f, Expr::App { .. }) {
                    break 'app self.eval_args(env, sub, f, &[arg, x])?;
                }
                let mut args = [MaybeUninit::<ExprPtr<'t>>::uninit(); SPINE];
                args[0].write(arg);
                args[1].write(x);
                let mut n = 2;
                let mut f = f;
                while let Expr::App { fun, arg, .. } = *f {
                    if n == SPINE {
                        break 'app self.eval_app_wide(env, sub, e)?;
                    }
                    args[n].write(arg);
                    n += 1;
                    f = fun;
                }
                // SAFETY: the walk above wrote the first `n` arguments.
                let args = unsafe { args[..n].assume_init_ref() };
                self.eval_args(env, sub, f, args)?
            }
            Expr::Lam { ty, body, .. } => {
                let env = self.trim(env, e)?;
                let dom = self.lazy(env, sub, ty);
                self.mk(K::Lam(dom, Clo::new(env, sub, body, false)), env.open())
            }
            Expr::Pi { ty, body, .. } => {
                let env = self.trim(env, e)?;
                let d = self.eval(env, sub, ty)?;
                self.mk(
                    K::Pi(d, Clo::new(env, sub, body, false)),
                    d.open || env.open(),
                )
            }
            Expr::Let { data, .. } => {
                let v = self.eval(env, sub, data.val)?;
                let env = self.push(env, v);
                self.eval(env, sub, data.body)?
            }
            Expr::Proj {
                name, idx, e: s, ..
            } => {
                let s = self.eval(env, sub, s)?;
                self.proj(name, idx, s)
            }
            Expr::NatLit { n, .. } => self.mk(K::Nat(n.as_ref()), false),
            Expr::StrLit { s, .. } => self.mk(K::Lit(Lit::Str(s.as_ref().s)), false),
            Expr::BytesLit { s, .. } => self.mk(K::Lit(Lit::Bytes(s.as_ref().s)), false),
            Expr::Local { .. } => reject!(self, "unexpected local in syntax"),
        };
        // Evaluation never revisits its own key, so the probe's hash still fits.
        if audited {
        } else if closed {
            self.t.eval_closed.insert_new(h, (e, sub), v);
        } else {
            self.t.eval_memo.insert_new(h, (e, sub, env.key()), v);
            if proj {
                self.t.eval_proj.insert_new(hp, (e, sub), (env, v));
            }
        }
        Ok(v)
    }

    /// Whether an earlier environment `o` agrees with this one on every slot `e` reads.
    #[inline(never)]
    fn projects(&mut self, o: Env<'t>, env: Env<'t>, e: ExprPtr<'t>) -> bool {
        let hit = self.slots(e).is_some_and(|sl| agree(o, env, sl));
        stat!(self, eproj_hit, hit);
        hit
    }

    /// Evaluate short spines left to right, hashing each argument on arrival.
    /// `args` is in reverse application order.
    #[inline(always)]
    fn eval_args(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        f: ExprPtr<'t>,
        args: &[ExprPtr<'t>],
    ) -> R<V<'t>> {
        let head = self.eval_head(env, sub, f)?;
        // Keep the loop branch-free. On the uncommon apply path the hash
        // is discarded since beta reduction can change the head and spine.
        let mut hash = match head {
            AppHead::Bare(h) => SpineHash::new(h, args.len()),
            AppHead::Apply(_) => SpineHash::default(),
        };
        let mut vs = [MaybeUninit::<V<'t>>::uninit(); SPINE];
        let vs = &mut vs[..args.len()];
        for (slot, &a) in vs.iter_mut().zip(args.iter().rev()) {
            let v = self.eval(env, sub, a)?;
            hash.push(v);
            slot.write(v);
        }
        // SAFETY: the equal-length zip above initialized every slot.
        let vs = unsafe { vs.assume_init_ref() };
        match head {
            AppHead::Bare(h) => Ok(self.neu_hashed(h, &[], vs, hash)),
            AppHead::Apply(f) => self.apply(f, vs),
        }
    }

    /// Unapplied neutrals can be interned directly after evaluating the arguments.
    #[inline(always)]
    fn eval_head(&mut self, env: Env<'t>, sub: Sub<'t>, f: ExprPtr<'t>) -> R<AppHead<'t>> {
        if let Expr::Const { name, levels, .. } = *f
            && (sub.is_id() || levels.is_empty())
        {
            return Ok(AppHead::Bare(Head::Const(name, levels)));
        }
        let v = self.eval(env, sub, f)?;
        Ok(match v.k {
            K::Neu(h, []) => AppHead::Bare(h),
            _ => AppHead::Apply(v),
        })
    }

    #[cold]
    #[inline(never)]
    fn eval_app_wide(&mut self, env: Env<'t>, sub: Sub<'t>, e: ExprPtr<'t>) -> R<V<'t>> {
        let mut args = SmallVec::<[ExprPtr<'t>; WIDE_SPINE]>::new();
        let mut f = e;
        while let Expr::App { fun, arg, .. } = *f {
            args.push(arg);
            f = fun;
        }
        let head = self.eval_head(env, sub, f)?;
        let mut vs = SmallVec::<[V<'t>; WIDE_SPINE]>::with_capacity(args.len());
        for &a in args.iter().rev() {
            vs.push(self.eval(env, sub, a)?);
        }
        match head {
            AppHead::Bare(h) => Ok(self.neu(h, &[], &vs)),
            AppHead::Apply(f) => self.apply(f, &vs),
        }
    }

    fn lazy(&mut self, env: Env<'t>, sub: Sub<'t>, ty: ExprPtr<'t>) -> &'t Lazy<'t> {
        let o = usize::from(env.open());
        let ek = env.key();
        let h = fx(&(ek, sub, ty));
        if let Some(d) =
            self.t.lazies[o].find(h, |d| d.env.key() == ek && d.sub == sub && d.e == ty)
        {
            return d;
        }
        stat!(self, b_lazy, size_of::<Lazy>());
        let d = &*self.ctx.arena.alloc(Lazy {
            env,
            sub,
            e: ty,
            val: Cell::new(None),
        });
        self.t.lazies[o].insert(h, d);
        d
    }

    /// Replaces the let-bound local `x` with its value `v`, sharing every part that never met `x`.
    pub(crate) fn zeta(&mut self, x: V<'t>, v: V<'t>, t: V<'t>) -> R<V<'t>> {
        let K::Neu(Head::Local(x, ..), _) = x.k else {
            unreachable!("zeta of a non-local")
        };
        self.subst(&[(x, v)], t)
    }

    /// Replaces each local `x` in `s` with its paired value.
    pub(crate) fn subst(&mut self, s: &[(u32, V<'t>)], t: V<'t>) -> R<V<'t>> {
        let mut memo = FxHashMap::default();
        self.zeta_val(s, t, &mut memo)
    }

    #[inline(always)]
    fn zeta_val(
        &mut self,
        sub: &[(u32, V<'t>)],
        t: V<'t>,
        memo: &mut FxHashMap<usize, V<'t>>,
    ) -> R<V<'t>> {
        if !t.open {
            return Ok(t);
        }
        self.zeta_open(sub, t, memo)
    }

    #[inline(never)]
    fn zeta_open(
        &mut self,
        sub: &[(u32, V<'t>)],
        t: V<'t>,
        memo: &mut FxHashMap<usize, V<'t>>,
    ) -> R<V<'t>> {
        if let Some(&r) = memo.get(&key(t)) {
            return Ok(r);
        }
        self.guard()?;
        self.tick()?;
        let r = match t.k {
            K::Neu(h, args) => {
                let mut vs = SmallVec::<[V<'t>; 8]>::with_capacity(args.len());
                for &a in args {
                    vs.push(self.zeta_val(sub, a, memo)?);
                }
                let head = match h {
                    Head::Local(i, ..) => match sub.iter().find(|p| p.0 == i) {
                        Some(&(_, v)) => Err(v),
                        None => Ok(h),
                    },
                    Head::Proj(n, i, s) => {
                        let s1 = self.zeta_val(sub, s, memo)?;
                        if ptr::eq(s, s1) {
                            Ok(h)
                        } else {
                            Err(self.proj(n, i, s1))
                        }
                    }
                    _ => Ok(h),
                };
                match head {
                    Ok(_) if vs.iter().zip(args).all(|(a, b)| ptr::eq(*a, *b)) => t,
                    Ok(h) => self.neu(h, &[], &vs),
                    Err(f) => self.apply(f, &vs)?,
                }
            }
            K::Pi(d, c) => {
                let d1 = self.zeta_val(sub, d, memo)?;
                let env = self.zeta_env(sub, c.env, memo)?;
                if ptr::eq(d, d1) && env.key() == c.env.key() {
                    t
                } else {
                    self.mk_pi(d1, Clo { env, ..c }, d1.open || env.open())
                }
            }
            K::Lam(l, c) => {
                let le = self.zeta_env(sub, l.env, memo)?;
                let env = self.zeta_env(sub, c.env, memo)?;
                if le.key() == l.env.key() && env.key() == c.env.key() {
                    t
                } else {
                    let l1 = self.lazy(le, l.sub, l.e);
                    self.mk(K::Lam(l1, Clo { env, ..c }), env.open())
                }
            }
            _ => t,
        };
        memo.insert(key(t), r);
        Ok(r)
    }

    fn zeta_env(
        &mut self,
        sub: &[(u32, V<'t>)],
        env: Env<'t>,
        memo: &mut FxHashMap<usize, V<'t>>,
    ) -> R<Env<'t>> {
        if !env.open() {
            return Ok(env);
        }
        self.guard()?;
        Ok(match env.view() {
            View::Nil => env,
            View::Node(n) => {
                let tail = self.zeta_env(sub, n.tail, memo)?;
                let head = self.zeta_val(sub, n.head, memo)?;
                if tail.key() == n.tail.key() && ptr::eq(head, n.head) {
                    env
                } else {
                    self.push(tail, head)
                }
            }
            View::Frame(f) => {
                let mut vs = SmallVec::<[V<'t>; 32]>::with_capacity(f.vals.len());
                for &a in f.vals {
                    vs.push(self.zeta_val(sub, a, memo)?);
                }
                if vs.iter().zip(f.vals).all(|(a, b)| ptr::eq(*a, *b)) {
                    env
                } else {
                    self.frame(&vs)
                }
            }
        })
    }

    /// Keep only the slots `e` reads, so closures equal up to unused captures share one value.
    pub(crate) fn trim(&mut self, env: Env<'t>, e: ExprPtr<'t>) -> R<Env<'t>> {
        stat!(self, trims);
        // Runs are capped at `RUN`, so a read set too wide to keep exactly keeps the environment.
        let Some(sup) = self.slots(e) else {
            return Ok(env);
        };
        let Some((max, len)) = sup.bounds() else {
            return Ok(Env::EMPTY);
        };
        let n = usize::from(max) + 1;
        if len == n && env.size() == n && env.depth() <= SHALLOW {
            return Ok(env);
        }
        let mask = match sup {
            Slots::Mask(m) => m,
            Slots::Wide(_) if n >= WIDE_FLOOR && n > SPARSE * len => return Ok(env),
            Slots::Wide(_) => 0,
        };
        let mut h = 0;
        if mask != 0 {
            match self.t.prunes.probe(&(env.key(), mask)) {
                Ok(&r) => return Ok(r),
                Err(g) => h = g,
            }
        }
        let mut buf = SmallVec::<[V<'t>; 32]>::from_elem(self.dummy, n);
        let mut open = false;
        let mut it = sup.peekable();
        let mut e = env;
        let mut at = 0u16;
        while let Some(&j) = it.peek() {
            match e.view() {
                View::Nil => break,
                View::Node(node) => {
                    if u32::from(j - at) >= node.depth {
                        e = node.base;
                        at += node.depth as u16;
                        continue;
                    }
                    if j == at {
                        buf[usize::from(j)] = node.head;
                        open |= node.head.open;
                        it.next();
                    }
                    e = node.tail;
                    at += 1;
                }
                View::Frame(f) => {
                    for j in it.by_ref() {
                        match f.vals.get(usize::from(j - at)) {
                            Some(&v) => {
                                buf[usize::from(j)] = v;
                                open |= v.open;
                            }
                            None => reject!(self, "unexpected bound variable"),
                        }
                    }
                }
            }
        }
        ensure!(self, it.peek().is_none(), "unexpected bound variable");
        let r = self.frame_in(&buf, open);
        if mask != 0 {
            self.t.prunes.insert_new(h, (env.key(), mask), r);
        }
        Ok(r)
    }

    fn frame(&mut self, vals: &[V<'t>]) -> Env<'t> {
        self.frame_in(vals, vals.iter().any(|v| v.open))
    }

    fn frame_in(&mut self, vals: &[V<'t>], open: bool) -> Env<'t> {
        stat!(self, frame_req);
        let o = usize::from(open);
        let h = match self.t.frames[o].probe_by(Ptrs::new(vals)) {
            Ok(&f) => return f,
            Err(h) => h,
        };
        stat!(self, frame_new);
        stat!(self, b_frame, size_of::<EnvObj>() + size_of_val(vals));
        let vals: &'t [V<'t>] = self.ctx.arena.alloc_slice_copy(vals);
        let f = Env::new(self.ctx.arena.alloc(EnvObj::Frame(Frame { vals, open })));
        self.t.frames[o].insert_new(h, Ptrs::new(vals), f);
        f
    }

    pub(crate) fn proj(&mut self, name: NamePtr<'t>, idx: u16, s: V<'t>) -> V<'t> {
        if let K::Neu(Head::Const(c, _), args) = s.k
            && let Some(Declar::Ctor(k)) = self.declar(c)
            && let Some(&f) = args.get(usize::from(k.num_params) + usize::from(idx))
        {
            return f;
        }
        self.mk(K::Neu(Head::Proj(name, idx, s), &[]), s.open)
    }

    pub(crate) fn force(&mut self, l: &'t Lazy<'t>) -> R<V<'t>> {
        if let Some(v) = l.val.get() {
            return Ok(v);
        }
        let v = self.eval(l.env, l.sub, l.e)?;
        l.val.set(Some(v));
        Ok(v)
    }

    pub(crate) fn inst(&mut self, c: Clo<'t>, x: V<'t>) -> R<V<'t>> {
        stat!(self, applies);
        let env = if c.body().closed() {
            Env::EMPTY
        } else if !c.typed()
            && let Expr::Var { idx, .. } = *c.body()
        {
            return self.bound(c.env, &[x], idx);
        } else {
            self.push(c.env, x)
        };
        if c.typed() {
            self.infer(env, c.sub, c.body(), Mode::Only)
        } else {
            self.eval(env, c.sub, c.body())
        }
    }

    /// Resolve a variable before building the environment for a run of lambdas.
    fn bound(&mut self, env: Env<'t>, args: &[V<'t>], idx: u32) -> R<V<'t>> {
        let i = idx as usize;
        if i < args.len() {
            return Ok(args[args.len() - 1 - i]);
        }
        match env.get((i - args.len()) as u32) {
            Some(v) => Ok(v),
            None => reject!(self, "unexpected bound variable"),
        }
    }

    /// A body that only reads the new binders can use one frame in de Bruijn order.
    fn beta_env(&mut self, mut env: Env<'t>, args: &[V<'t>], needed: usize) -> Env<'t> {
        if needed <= args.len() {
            if needed == 0 {
                return Env::EMPTY;
            }
            env = Env::EMPTY;
            if (3..=SPINE).contains(&needed) {
                let mut buf = [self.dummy; SPINE];
                let vals = &mut buf[..needed];
                vals.copy_from_slice(&args[args.len() - needed..]);
                vals.reverse();
                return self.frame(vals);
            }
        }
        for &v in &args[args.len().saturating_sub(needed)..] {
            env = self.push(env, v);
        }
        env
    }

    /// May answer true for a wide body, where exact support is quadratic down a ladder.
    pub(crate) fn uses_arg(&self, c: Clo<'t>) -> bool {
        !c.body().closed() && c.body().sup() & 1 != 0
    }

    pub(crate) fn reads_arg(&mut self, c: Clo<'t>) -> bool {
        match self.slots(c.body()) {
            Some(mut s) => s.next() == Some(0),
            None => mentions(c.body(), 0, &mut FxHashSet::default()),
        }
    }

    pub(crate) fn apply(&mut self, mut f: V<'t>, args: &[V<'t>]) -> R<V<'t>> {
        let mut i = 0;
        while i < args.len() {
            match f.k {
                K::Lam(_, c) if !c.typed() => {
                    // Bind nested lambdas at once and evaluate only the innermost body.
                    stat!(self, applies);
                    stat!(self, beta_runs);
                    let start = i;
                    let mut body = c.body();
                    i += 1;
                    while i < args.len()
                        && let Expr::Lam { body: b, .. } = *body
                    {
                        stat!(self, beta_chain);
                        body = b;
                        i += 1;
                    }
                    let bound = &args[start..i];
                    f = if let Expr::Var { idx, .. } = *body {
                        self.bound(c.env, bound, idx)?
                    } else {
                        let env = self.beta_env(c.env, bound, body.loose() as usize);
                        self.eval(env, c.sub, body)?
                    };
                }
                K::Lam(_, c) => {
                    f = self.inst(c, args[i])?;
                    i += 1;
                }
                K::Neu(h, sp) => {
                    stat!(self, beta_neu);
                    let rest = &args[i..];
                    stat!(self, spine_old, sp.len());
                    stat!(self, spine_new_args, rest.len());
                    stat!(self, spine_empty_prefix, sp.is_empty());
                    return Ok(self.neu(h, sp, rest));
                }
                _ => reject!(self, "expected a function"),
            }
        }
        Ok(f)
    }

    /// None once a support passes `EXACT` slots. A mask answers inline, and only a wide support
    /// pays for a call.
    #[inline(always)]
    pub(crate) fn slots(&mut self, e: ExprPtr<'t>) -> Option<Slots<'t>> {
        #[cfg(debug_assertions)]
        if e.sup() != WIDE
            && let Some(naive) = naive_support(e, &mut 4096)
        {
            assert!(Slots::Mask(e.sup()).eq(naive));
        }
        match e.sup() {
            WIDE => {
                stat!(self, sup_wide);
                Some(Slots::Wide(self.support_of(e)?.iter()))
            }
            m => {
                stat!(self, sup_mask);
                Some(Slots::Mask(m))
            }
        }
    }

    #[inline(never)]
    fn support_of(&mut self, e: ExprPtr<'t>) -> Option<&'t [u16]> {
        // Slots are 16 bits, which every index under an exact pointer count fits.
        if e.nlb() == NLB_MASK {
            return None;
        }
        if let Some(&s) = self.t.support.get(&e) {
            return s;
        }
        if stack_exhausted(self.floor) {
            return None;
        }
        let s = self.support_in(e);
        self.t.support.insert(e, s);
        s
    }

    fn support_in(&mut self, e: ExprPtr<'t>) -> Option<&'t [u16]> {
        stat!(self, sup_wide_new);
        let mut slots = SmallVec::<[u16; 64]>::new();
        let under = |s: Slots<'t>| s.filter_map(|i| i.checked_sub(1));
        match *e {
            Expr::Var { idx, .. } => slots.push(idx as u16),
            Expr::App { fun, arg, .. } => {
                let (f, a) = (self.slots(fun)?, self.slots(arg)?);
                union(&mut slots, f, a);
            }
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => {
                let (t, b) = (self.slots(ty)?, self.slots(body)?);
                union(&mut slots, t, under(b));
            }
            Expr::Let { data, .. } => {
                let (t, v, b) = (
                    self.slots(data.ty)?,
                    self.slots(data.val)?,
                    self.slots(data.body)?,
                );
                let mut outer = SmallVec::<[u16; 64]>::new();
                union(&mut outer, t, v);
                union(&mut slots, outer.into_iter(), under(b));
            }
            Expr::Proj { e, .. } => slots.extend(self.slots(e)?),
            _ => {}
        }
        stat!(self, b_sup, size_of_val(&slots[..]));
        (slots.len() <= EXACT).then(|| &*self.ctx.arena.alloc_slice_copy(&slots))
    }

    pub(crate) fn const_type(&mut self, n: NamePtr<'t>, ls: LevelsPtr<'t>) -> R<V<'t>> {
        if let Some(&v) = self.t.const_ty.get(&(n, ls)) {
            return Ok(v);
        }
        let Some(d) = self.declar(n) else {
            reject!(self, "unknown constant {}", n.as_ref())
        };
        // Values evaluated from a rejected declaration may name a constant at the wrong number
        // of levels, which inference would have refused.
        ensure!(
            self,
            ls.len() == d.uparams().len(),
            "wrong number of universe levels for {}",
            n.as_ref()
        );
        let v = self.eval_at(d.uparams(), ls, d.ty())?;
        self.t.const_ty.insert((n, ls), v);
        Ok(v)
    }
}

/// Whether `a` and `b` hold one value at every slot of `sl`, walking each once. Past a suffix
/// they share, every later slot agrees once the last is in range.
#[inline]
pub(crate) fn agree(mut a: Env<'_>, mut b: Env<'_>, sl: Slots<'_>) -> bool {
    // For one or two reads, direct lookups avoid setting up a pair of cursors.
    if let Slots::Mask(m) = sl
        && m.count_ones() <= 2
    {
        let same = |i| matches!((a.get(i), b.get(i)), (Some(x), Some(y)) if key(x) == key(y));
        return m == 0
            || (same(m.trailing_zeros()) && (m.is_power_of_two() || same(31 - m.leading_zeros())));
    }
    let Some((max, _)) = sl.bounds() else {
        return true;
    };
    let (mut i, mut k) = (0u16, 0u16);
    for j in sl {
        if i == k && a.key() == b.key() {
            return usize::from(max - i) < a.size();
        }
        match (seek(&mut a, &mut i, j), seek(&mut b, &mut k, j)) {
            (Some(x), Some(y)) if key(x) == key(y) => {}
            _ => return false,
        }
    }
    true
}

#[inline(always)]
fn seek<'t>(e: &mut Env<'t>, at: &mut u16, j: u16) -> Option<V<'t>> {
    loop {
        match e.view() {
            View::Nil => return None,
            View::Node(n) if u32::from(j - *at) < n.depth => {
                // SAFETY: the guard puts `j - at` below this node's depth.
                let (f, v) = unsafe { e.down(j - *at) };
                (*e, *at) = (f, j);
                return Some(v);
            }
            View::Node(n) => {
                *e = n.base;
                *at += n.depth as u16;
            }
            View::Frame(f) => return f.vals.get(usize::from(j - *at)).copied(),
        }
    }
}

#[derive(Clone)]
pub(crate) enum Slots<'t> {
    Mask(u32),
    Wide(Iter<'t, u16>),
}

impl Slots<'_> {
    fn bounds(&self) -> Option<(u16, usize)> {
        match self {
            Slots::Mask(0) => None,
            Slots::Mask(m) => Some((31 - m.leading_zeros() as u16, m.count_ones() as usize)),
            Slots::Wide(it) => it.as_slice().last().map(|&m| (m, it.len())),
        }
    }
}

impl Iterator for Slots<'_> {
    type Item = u16;
    #[inline]
    fn next(&mut self) -> Option<u16> {
        match self {
            Slots::Mask(m) => (*m != 0).then(|| {
                let i = m.trailing_zeros() as u16;
                *m &= *m - 1;
                i
            }),
            Slots::Wide(it) => it.next().copied(),
        }
    }
}

/// Merges two strictly increasing runs into `out`, keeping one of each slot.
fn union(
    out: &mut SmallVec<[u16; 64]>,
    a: impl Iterator<Item = u16>,
    b: impl Iterator<Item = u16>,
) {
    let (mut a, mut b) = (a.peekable(), b.peekable());
    loop {
        let x = match (a.peek(), b.peek()) {
            (Some(&x), Some(&y)) => {
                if x <= y {
                    a.next();
                }
                if y <= x {
                    b.next();
                }
                x.min(y)
            }
            (Some(&x), None) => {
                a.next();
                x
            }
            (None, Some(&y)) => {
                b.next();
                y
            }
            (None, None) => return,
        };
        out.push(x);
    }
}

fn mentions<'t>(e: ExprPtr<'t>, i: u32, seen: &mut FxHashSet<(ExprPtr<'t>, u32)>) -> bool {
    let mut todo = vec![(e, i)];
    while let Some((e, i)) = todo.pop() {
        if e.within(i) || !seen.insert((e, i)) {
            continue;
        }
        match *e {
            Expr::Var { idx, .. } if idx == i => return true,
            Expr::App { fun, arg, .. } => todo.extend([(arg, i), (fun, i)]),
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => {
                todo.extend([(body, i + 1), (ty, i)]);
            }
            Expr::Let { data, .. } => {
                todo.extend([(data.body, i + 1), (data.val, i), (data.ty, i)]);
            }
            Expr::Proj { e, .. } => todo.push((e, i)),
            _ => {}
        }
    }
    false
}

/// Gives up after `fuel` nodes since shared DAGs expand exponentially.
#[cfg(debug_assertions)]
fn naive_support(e: ExprPtr<'_>, fuel: &mut u32) -> Option<Vec<u16>> {
    *fuel = fuel.checked_sub(1)?;
    let mut out: Vec<u16> = match *e {
        _ if e.closed() => vec![],
        Expr::Var { idx, .. } => vec![idx as u16],
        Expr::App { fun, arg, .. } => {
            [naive_support(fun, fuel)?, naive_support(arg, fuel)?].concat()
        }
        Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => {
            let mut v = naive_support(ty, fuel)?;
            v.extend(
                naive_support(body, fuel)?
                    .into_iter()
                    .filter_map(|i| i.checked_sub(1)),
            );
            v
        }
        Expr::Let { data, .. } => {
            let mut v = [
                naive_support(data.ty, fuel)?,
                naive_support(data.val, fuel)?,
            ]
            .concat();
            v.extend(
                naive_support(data.body, fuel)?
                    .into_iter()
                    .filter_map(|i| i.checked_sub(1)),
            );
            v
        }
        Expr::Proj { e, .. } => naive_support(e, fuel)?,
        _ => vec![],
    };
    out.sort_unstable();
    out.dedup();
    Some(out)
}

impl<'t> Vc<'t, '_> {
    #[inline]
    pub(super) fn eval_at(
        &mut self,
        ks: LevelsPtr<'t>,
        ls: LevelsPtr<'t>,
        e: ExprPtr<'t>,
    ) -> R<V<'t>> {
        let sub = self.sub(ks, ls);
        self.eval(Env::EMPTY, sub, e)
    }

    #[inline]
    pub(super) fn subst_level(&mut self, sub: Sub<'t>, l: LevelPtr<'t>) -> LevelPtr<'t> {
        match sub.0 {
            Some(&(ks, vs)) => self.ctx.subst_level(l, ks, vs),
            None => l,
        }
    }
}
