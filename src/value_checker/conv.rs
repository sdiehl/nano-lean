use super::value::{Clo, Env, Head, K, Lit, V, View, key};
use super::{R, Stop, Vc, stat};
use crate::checker::env::{Decls, positive, strip_pis, unfold_order};
use crate::term::decl::{Declar, Hint};
use crate::term::expr::Expr;
use crate::term::level::Level;
use crate::term::name::NatRed;
use crate::term::ptr::{ExprPtr, LevelPtr};
use smallvec::SmallVec;
use std::cmp::Ordering;
use std::ptr;
use std::rc::Rc;

/// Steps a same-head argument probe takes before both sides unfold instead.
const PROBE_BUDGET: u64 = 16384;
/// Under a head that unfolds cheaply, such as a projection, a probe gives up sooner: unfolding
/// usually settles it, and the probes that do succeed nearly all finish well within this.
const CHEAP_PROBE_BUDGET: u64 = 1024;
/// Forms lazy delta keeps from the side it unfolds, to meet the other side on a shared head.
const PAST: usize = 4;

const SAME_FUEL: u32 = 512;

/// A decision, or the two sides lazy delta stopped at.
type Delta<'t> = Result<bool, (V<'t>, V<'t>)>;

fn probe_budget(h: Hint) -> u64 {
    match h {
        Hint::Regular(_) => PROBE_BUDGET,
        _ => CHEAP_PROBE_BUDGET,
    }
}

fn zero(l: LevelPtr<'_>) -> bool {
    match *l {
        Level::Zero => true,
        Level::Max(a, b, _) => zero(a) && zero(b),
        Level::IMax(_, b, _) => zero(b),
        _ => false,
    }
}

#[inline]
fn same_code(a: Clo<'_>, b: Clo<'_>) -> bool {
    a.code == b.code && a.sub == b.sub
}

/// The primitive a closed Nat operation would evaluate with. Evaluating forces both arguments,
/// so lazy delta lets the other side unfold toward the same operation first.
fn nat_op(v: V<'_>) -> Option<NatRed> {
    match v.k {
        K::Neu(Head::Const(n, _), args) if matches!(args.len(), 1 | 2) => n.red(),
        _ => None,
    }
}

#[inline]
fn remember<'t>(past: &mut SmallVec<[(bool, V<'t>); PAST]>, right: bool, v: V<'t>, h: Hint) {
    if past.len() < PAST
        && matches!(h, Hint::Regular(_))
        && matches!(v.k, K::Neu(Head::Const(..), args) if !args.is_empty())
    {
        past.push((right, v));
    }
}

#[inline]
fn identical_clo(a: Clo<'_>, b: Clo<'_>) -> bool {
    same_code(a, b) && a.env.key() == b.env.key()
}

impl<'t, 'a: 't> Vc<'t, 'a> {
    #[inline(always)]
    pub(crate) fn def_eq(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        stat!(self, deq_calls);
        if ptr::eq(t, s) {
            stat!(self, deq_ptr_eq);
            return Ok(true);
        }
        let known = self.t.verdicts.get(key(t), key(s));
        if known == Some(true) {
            stat!(self, deq_ptr_eq);
            #[cfg(feature = "memocheck")]
            self.audit("equality", |c| c.def_eq_core(t, s));
            return Ok(true);
        }
        self.def_eq_slow(t, s, known.is_some())
    }

    #[inline(never)]
    fn def_eq_slow(&mut self, t: V<'t>, s: V<'t>, unequal: bool) -> R<bool> {
        self.tick()?;
        if unequal {
            stat!(self, neq_hit);
            #[cfg(feature = "memocheck")]
            self.audit("inequality", |c| Ok(!c.def_eq_core(t, s)?));
            return Ok(false);
        }
        let mut fuel = SAME_FUEL;
        let same = self.same(t, s, &mut fuel);
        if same {
            stat!(self, deq_same);
        }
        self.guard()?;
        let r = same || self.def_eq_core(t, s)?;
        if r || (!self.deriving && !matches!(t.k, K::Lam(..)) && !matches!(s.k, K::Lam(..))) {
            self.t.verdicts.insert(key(t), key(s), r);
        }
        Ok(r)
    }

    /// Bounded congruence check on hash-consed values. False means unknown.
    #[inline(always)]
    fn same(&self, a: V<'t>, b: V<'t>, fuel: &mut u32) -> bool {
        ptr::eq(a, b) || self.same_apart(a, b, fuel)
    }

    #[inline(never)]
    fn same_apart(&self, a: V<'t>, b: V<'t>, fuel: &mut u32) -> bool {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        match (a.k, b.k) {
            (K::Sort(x), K::Sort(y)) => x == y,
            (K::Nat(x), K::Nat(y)) => x == y,
            (K::Lit(x), K::Lit(y)) => x == y,
            (K::Neu(h, xs), K::Neu(g, ys)) => {
                xs.len() == ys.len()
                    && match (h, g) {
                        (Head::Local(i, ..), Head::Local(j, ..)) => i == j,
                        (Head::Const(m, ls), Head::Const(n, ks)) => m == n && ls == ks,
                        (Head::Proj(m, i, x), Head::Proj(n, j, y)) => {
                            m == n && i == j && self.same(x, y, fuel)
                        }
                        _ => false,
                    }
                    && xs.iter().zip(ys).all(|(&x, &y)| {
                        if ptr::eq(x, y) {
                            return true;
                        }
                        // Reuse proven argument equalities before walking nested spines.
                        // A miss or a negative verdict leaves the normal comparison intact.
                        if *fuel > 0
                            && matches!(x.k, K::Neu(_, [_, ..]))
                            && matches!(y.k, K::Neu(_, [_, ..]))
                            && self.t.verdicts.get(key(x), key(y)) == Some(true)
                        {
                            *fuel -= 1;
                            return true;
                        }
                        self.same_apart(x, y, fuel)
                    })
            }
            (K::Pi(d, c), K::Pi(e, k)) => self.same(d, e, fuel) && self.same_clo(c, k, fuel),
            (K::Lam(d, c), K::Lam(e, k)) => {
                (ptr::eq(d, e)
                    || (d.e == e.e && d.sub == e.sub && self.same_env(d.env, e.env, fuel)))
                    && self.same_clo(c, k, fuel)
            }
            _ => false,
        }
    }

    fn same_clo(&self, c: Clo<'t>, k: Clo<'t>, fuel: &mut u32) -> bool {
        same_code(c, k) && self.same_env(c.env, k.env, fuel)
    }

    fn same_env(&self, mut a: Env<'t>, mut b: Env<'t>, fuel: &mut u32) -> bool {
        loop {
            if a.key() == b.key() {
                return true;
            }
            match (a.view(), b.view()) {
                (View::Node(x), View::Node(y)) => {
                    if !self.same(x.head, y.head, fuel) {
                        return false;
                    }
                    a = x.tail;
                    b = y.tail;
                }
                _ => {
                    let (mut i, mut j) = (a.iter(), b.iter());
                    loop {
                        match (i.next(), j.next()) {
                            (None, None) => return true,
                            (Some(x), Some(y)) if self.same(x, y, fuel) => {}
                            _ => return false,
                        }
                    }
                }
            }
        }
    }

    /// Matching cached reducts prove equality. Different ones are inconclusive.
    #[inline]
    fn cached_whnf_eq(&self, t: V<'t>, s: V<'t>) -> bool {
        let reduced = |v| self.memo(v).and_then(|m| m.whnf.get()).unwrap_or(v);
        !self.bypassed() && ptr::eq(reduced(t), reduced(s))
    }

    fn quick(&mut self, t: V<'t>, s: V<'t>) -> R<Option<bool>> {
        if ptr::eq(t, s) || self.t.verdicts.get(key(t), key(s)) == Some(true) {
            return Ok(Some(true));
        }
        Ok(match (t.k, s.k) {
            (K::Lam(..), K::Lam(..)) | (K::Pi(..), K::Pi(..)) => Some(self.def_eq_binding(t, s)?),
            (K::Sort(a), K::Sort(b)) => Some(self.level_eq(a, b)?),
            (K::Nat(a), K::Nat(b)) => Some(a == b),
            (K::Lit(a), K::Lit(b)) => Some(a == b),
            _ => None,
        })
    }

    pub(crate) fn binder_local(&mut self, d: V<'t>) -> V<'t> {
        let x = self.conv_local(d);
        self.depth += 1;
        x
    }

    #[inline(always)]
    pub(crate) fn restoring_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.depth;
        let r = f(self);
        self.depth = saved;
        r
    }

    /// Sibling scopes share a local per depth and domain, nested scopes never do.
    fn conv_local(&mut self, d: V<'t>) -> V<'t> {
        let k = (self.depth, key(d));
        if let Some(&x) = self.t.conv_locals.get(&k) {
            return x;
        }
        let x = self.fresh_local(d);
        self.t.conv_locals.insert(k, x);
        x
    }

    fn def_eq_binding(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        self.restoring_depth(|vc| vc.def_eq_binding_in(t, s))
    }

    fn def_eq_binding_in(&mut self, mut t: V<'t>, mut s: V<'t>) -> R<bool> {
        stat!(self, deq_binding);
        loop {
            let (td, tc, sd, sc) = match (t.k, s.k) {
                (K::Pi(td, tc), K::Pi(sd, sc)) => (td, tc, sd, sc),
                (K::Lam(td, tc), K::Lam(sd, sc)) => {
                    if ptr::eq(td, sd) && identical_clo(tc, sc) {
                        return Ok(true);
                    }
                    let td = self.force(td)?;
                    let sd = self.force(sd)?;
                    (td, tc, sd, sc)
                }
                _ => return self.def_eq(t, s),
            };
            if !ptr::eq(td, sd) && !self.def_eq(td, sd)? {
                return Ok(false);
            }
            if identical_clo(tc, sc) {
                return Ok(true);
            }
            let x = if self.uses_arg(tc) || self.uses_arg(sc) {
                self.conv_local(sd)
            } else {
                self.dummy
            };
            self.depth += 1;
            t = self.inst(tc, x)?;
            s = self.inst(sc, x)?;
        }
    }

    fn def_eq_core(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        if let Some(r) = self.quick(t, s)? {
            return Ok(r);
        }
        // Reduction and lazy delta re-enter here directly, past `def_eq`'s guard.
        self.guard()?;
        if self.cached_whnf_eq(t, s) {
            return Ok(true);
        }
        if let Some(bt) = self.names.bool_true
            && !t.open
            && matches!(s.k, K::Neu(Head::Const(n, _), []) if n == bt)
            && matches!(self.whnf(t)?.k, K::Neu(Head::Const(n, _), []) if n == bt)
        {
            return Ok(true);
        }
        if let (K::Neu(Head::Const(a, la), ta), K::Neu(Head::Const(b, lb), sa)) = (t.k, s.k)
            && ta.len() == sa.len()
            && !ta.is_empty()
            && let Some(h) = self.delta_hint(t)
            && a == b
            && self.levels_eq(la, lb)?
            && self.probe_args(t, s, probe_budget(h))?
        {
            return Ok(true);
        }
        if !self.statically_not_proof(t)
            && let Some(r) = self.proof_irrel(t, s)?
        {
            return Ok(r);
        }
        let tn = self.whnf_core(t)?;
        let sn = self.whnf_core(s)?;
        if (!ptr::eq(tn, t) || !ptr::eq(sn, s))
            && let Some(r) = self.quick(tn, sn)?
        {
            return Ok(r);
        }
        let (tn, sn) = match self.lazy_delta(tn, sn)? {
            Ok(r) => return Ok(r),
            Err(p) => p,
        };
        match (tn.k, sn.k) {
            (K::Neu(Head::Const(a, la), []), K::Neu(Head::Const(b, lb), [])) => {
                if a == b && self.levels_eq(la, lb)? {
                    return Ok(true);
                }
            }
            (K::Neu(Head::Proj(m, i, x), []), K::Neu(Head::Proj(n, j, y), []))
                if m == n && i == j && self.def_eq(x, y)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
        let tnn = self.whnf_core(tn)?;
        let snn = self.whnf_core(sn)?;
        if !ptr::eq(tnn, tn) || !ptr::eq(snn, sn) {
            return self.def_eq_core(tnn, snn);
        }
        if self.def_eq_app(tn, sn)?
            || self.eta(tn, sn)?
            || self.eta(sn, tn)?
            || self.eta_struct(tn, sn)?
            || self.eta_struct(sn, tn)?
            || self.eta_partial(tn, sn)?
        {
            return Ok(true);
        }
        if let Some(r) = self.string_expand(tn, sn)? {
            return Ok(r);
        }
        self.unit_like(tn, sn)
    }

    fn statically_not_proof(&self, v: V<'t>) -> bool {
        match v.k {
            K::Sort(_) | K::Pi(..) | K::Nat(_) | K::Lit(_) => true,
            K::Neu(Head::Const(n, _), args) => {
                let Some(d) = self.declar(n) else {
                    return false;
                };
                let Some(ty) = strip_pis(d.ty(), args.len()) else {
                    return false;
                };
                if matches!(*ty, Expr::Sort { .. }) {
                    return true;
                }
                let h = match *ty.head() {
                    Expr::Const { name, .. } => match self.declar(name) {
                        Some(d) => d.ty(),
                        None => return false,
                    },
                    _ => return false,
                };
                strip_pis(h, ty.num_args())
                    .is_some_and(|s| matches!(*s, Expr::Sort { level, .. } if positive(level)))
            }
            K::Neu(Head::Local(_, ty, _), []) => match ty.k {
                K::Sort(_) => true,
                K::Neu(Head::Const(n, _), args) => self
                    .declar(n)
                    .and_then(|d| strip_pis(d.ty(), args.len()))
                    .is_some_and(|s| matches!(*s, Expr::Sort { level, .. } if positive(level))),
                _ => false,
            },
            _ => false,
        }
    }

    fn proof_irrel(&mut self, t: V<'t>, s: V<'t>) -> R<Option<bool>> {
        let tt = self.type_of(t)?;
        if !self.is_prop(tt)? {
            return Ok(None);
        }
        let st = self.type_of(s)?;
        Ok(Some(self.def_eq(tt, st)?))
    }

    fn probe_args(&mut self, t: V<'t>, s: V<'t>, budget: u64) -> R<bool> {
        if self.t.fail_cache.contains(&(key(t), key(s))) {
            return Ok(false);
        }
        if self.probe_outer.is_some() {
            let before = self.steps_left;
            let r = self.args_eq(t, s);
            // A pair that spent half its own budget inside an exhausted probe would exhaust
            // alone, and a deep chain otherwise repeats the descent at every level.
            if r.is_err() && self.fail.is_none() && before - self.steps_left >= budget / 2 {
                self.t.fail_cache.insert_both(key(t), key(s));
            }
            return r;
        }
        stat!(self, probes);
        let outer = self.steps_left;
        let budget = outer.min(budget);
        self.steps_left = budget;
        self.probe_outer = Some(outer);
        let r = self.args_eq(t, s);
        let used = budget - self.steps_left;
        stat!(self, probe_ticks, used);
        self.steps_left = outer - used;
        self.probe_outer = None;
        if r.is_err() {
            if self.fail.is_some() {
                return Err(Stop);
            }
            stat!(self, exhausted);
        }
        let equal = r.unwrap_or(false);
        if !equal {
            self.t.fail_cache.insert_both(key(t), key(s));
        }
        Ok(equal)
    }

    fn relevant(&mut self, v: V<'t>, count: usize) -> Rc<[bool]> {
        let K::Neu(Head::Const(n, _), _) = v.k else {
            return vec![true; count].into();
        };
        if let Some(m) = self.t.arg_support.get(&(n, count)) {
            return m.clone();
        }
        let mut mask = vec![true; count];
        // A Nat primitive reduces natively from all its arguments, not through its body.
        if n.nat_red().is_none()
            && let Some((mut body, _)) = self.declar(n).and_then(|d| d.unfoldable())
        {
            let mut consumed = 0;
            while consumed < count
                && let Expr::Lam { body: next, .. } = *body
            {
                body = next;
                consumed += 1;
            }
            if let Some(slots) = self.slots(body) {
                mask[..consumed].fill(false);
                for j in slots {
                    if let Some(i) = consumed.checked_sub(usize::from(j) + 1) {
                        mask[i] = true;
                    }
                }
            }
        }
        if let Some(d) = self.declar(n) {
            let mut ty = d.ty();
            let mut doms = Vec::new();
            for m in &mut mask {
                let Expr::Pi { ty: dom, body, .. } = *ty else {
                    break;
                };
                if *m && self.prop_type(dom, &mut doms) {
                    *m = false;
                }
                doms.push(dom);
                ty = body;
            }
        }
        let m: Rc<[bool]> = mask.into();
        self.t.arg_support.insert((n, count), m.clone());
        m
    }

    fn prop_type(&self, e: ExprPtr<'t>, doms: &mut Vec<ExprPtr<'t>>) -> bool {
        if let Expr::Pi { ty, body, .. } = *e {
            doms.push(ty);
            let r = self.prop_type(body, doms);
            doms.pop();
            return r;
        }
        let ty = match *e.head() {
            Expr::Const { name, .. } => match self.declar(name) {
                Some(d) => d.ty(),
                None => return false,
            },
            Expr::Var { idx, .. } => match doms.len().checked_sub(usize::from(idx) + 1) {
                Some(i) => doms[i],
                None => return false,
            },
            _ => return false,
        };
        strip_pis(ty, e.num_args())
            .is_some_and(|s| matches!(*s, Expr::Sort { level, .. } if zero(level)))
    }

    fn args_eq(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        stat!(self, deq_args);
        let (K::Neu(_, ta), K::Neu(_, sa)) = (t.k, s.k) else {
            return Ok(false);
        };
        if ta.len() != sa.len() {
            return Ok(false);
        }
        let rel = self.relevant(t, ta.len());
        for ((&a, &b), &r) in ta.iter().zip(sa).zip(rel.iter()) {
            if r && !self.def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_nat_zero(&self, v: V<'t>) -> bool {
        match v.k {
            K::Nat(n) => n.bits() == 0,
            K::Neu(Head::Const(n, _), []) => Some(n) == self.names.nat_zero,
            _ => false,
        }
    }

    fn nat_pred(&mut self, v: V<'t>) -> Option<V<'t>> {
        match v.k {
            K::Nat(n) if n.bits() > 0 => Some(self.nat(n - 1u32)),
            K::Neu(Head::Const(n, _), [a]) if Some(n) == self.names.nat_succ => Some(a),
            _ => None,
        }
    }

    fn offset(&mut self, t: V<'t>, s: V<'t>) -> R<Option<bool>> {
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(Some(true));
        }
        let (Some(a), Some(b)) = (self.nat_pred(t), self.nat_pred(s)) else {
            return Ok(None);
        };
        Ok(Some(self.def_eq(a, b)?))
    }

    fn unfold_core(&mut self, v: V<'t>) -> R<V<'t>> {
        match self.unfold(v, false)? {
            Some(u) => self.whnf_core(u),
            None => Err(self.internal("delta hint without unfolding")),
        }
    }

    fn lazy_delta(&mut self, mut t: V<'t>, mut s: V<'t>) -> R<Delta<'t>> {
        let mut past: SmallVec<[(bool, V<'t>); PAST]> = SmallVec::new();
        loop {
            if let Some(r) = self.offset(t, s)? {
                return Ok(Ok(r));
            }
            if !t.open && !s.open {
                let (nt, ns) = (nat_op(t), nat_op(s));
                if nt.is_some() && nt == ns && self.probe_args(t, s, PROBE_BUDGET)? {
                    return Ok(Ok(true));
                }
                let other = if nt.is_some() { s } else { t };
                if nt.is_some() != ns.is_some() && self.delta_hint(other).is_some() {
                    let other = self.unfold_core(other)?;
                    (t, s) = if nt.is_some() { (t, other) } else { (other, s) };
                    if let Some(r) = self.quick(t, s)? {
                        return Ok(Ok(r));
                    }
                    continue;
                }
                if let Some(tv) = self.reduce_nat(t)? {
                    return Ok(Ok(self.def_eq_core(tv, s)?));
                }
                if let Some(sv) = self.reduce_nat(s)? {
                    return Ok(Ok(self.def_eq_core(t, sv)?));
                }
            }
            let (ht, hs) = (self.delta_hint(t), self.delta_hint(s));
            if !past.is_empty() && self.met_past(t, s, &past)? {
                return Ok(Ok(true));
            }
            match (ht, hs) {
                (None, None) => return Ok(Err((t, s))),
                (Some(_), None) => t = self.unfold_core(t)?,
                (None, Some(_)) => s = self.unfold_core(s)?,
                (Some(ht), Some(hs)) => match unfold_order(ht, hs) {
                    Ordering::Less => {
                        remember(&mut past, false, t, ht);
                        t = self.unfold_core(t)?;
                    }
                    Ordering::Greater => {
                        remember(&mut past, true, s, hs);
                        s = self.unfold_core(s)?;
                    }
                    Ordering::Equal => {
                        if let (K::Neu(Head::Const(a, la), ta), K::Neu(Head::Const(b, lb), sa)) =
                            (t.k, s.k)
                            && !ta.is_empty()
                            && !sa.is_empty()
                            && matches!(ht, Hint::Regular(_))
                            && a == b
                            && self.levels_eq(la, lb)?
                            && self.probe_args(t, s, PROBE_BUDGET)?
                        {
                            return Ok(Ok(true));
                        }
                        t = self.unfold_core(t)?;
                        s = self.unfold_core(s)?;
                    }
                },
            }
            if let Some(r) = self.quick(t, s)? {
                return Ok(Ok(r));
            }
        }
    }

    /// A side that lands on a head the other side unfolded through meets that earlier form,
    /// which reduces to the other side, so equal arguments there settle the comparison.
    #[cold]
    #[inline(never)]
    fn met_past(&mut self, t: V<'t>, s: V<'t>, past: &[(bool, V<'t>)]) -> R<bool> {
        for &(right, p) in past {
            let cur = if right { t } else { s };
            if let (K::Neu(Head::Const(a, la), ca), K::Neu(Head::Const(b, lb), pa)) = (cur.k, p.k)
                && a == b
                && ca.len() == pa.len()
                && self.levels_eq(la, lb)?
                && self.probe_args(cur, p, PROBE_BUDGET)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn heads_eq(&mut self, a: Head<'t>, b: Head<'t>) -> R<bool> {
        Ok(match (a, b) {
            (Head::Local(x, ..), Head::Local(y, ..)) => x == y,
            (Head::Const(x, lx), Head::Const(y, ly)) => x == y && self.levels_eq(lx, ly)?,
            (Head::Proj(m, i, x), Head::Proj(n, j, y)) => m == n && i == j && self.def_eq(x, y)?,
            _ => false,
        })
    }

    fn def_eq_app(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        let (K::Neu(th, ta), K::Neu(sh, sa)) = (t.k, s.k) else {
            return Ok(false);
        };
        if ta.is_empty() || ta.len() != sa.len() || !self.heads_eq(th, sh)? {
            return Ok(false);
        }
        if matches!(th, Head::Const(..)) {
            return self.args_eq(t, s);
        }
        for (&a, &b) in ta.iter().zip(sa) {
            if !self.def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eta(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        let K::Lam(td, tc) = t.k else {
            return Ok(false);
        };
        if matches!(s.k, K::Lam(..)) {
            return Ok(false);
        }
        let st = self.type_of(s)?;
        let K::Pi(d, _) = self.whnf(st)?.k else {
            return Ok(false);
        };
        let td = self.force(td)?;
        if !ptr::eq(td, d) && !self.def_eq(td, d)? {
            return Ok(false);
        }
        self.restoring_depth(|vc| {
            let x = vc.binder_local(d);
            let a = vc.inst(tc, x)?;
            let b = vc.apply(s, &[x])?;
            vc.def_eq(a, b)
        })
    }

    fn eta_struct(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        let K::Neu(Head::Const(n, _), args) = s.k else {
            return Ok(false);
        };
        let Some(Declar::Ctor(c)) = self.declar(n) else {
            return Ok(false);
        };
        if args.len() != usize::from(c.num_params) + usize::from(c.num_fields)
            || self.structure_like(c.induct).is_none()
        {
            return Ok(false);
        }
        let tt = self.type_of(t)?;
        let st = self.type_of(s)?;
        if !self.def_eq(tt, st)? {
            return Ok(false);
        }
        for i in 0..c.num_fields {
            let p = self.proj(c.induct, i, t);
            if !self.def_eq(p, args[usize::from(c.num_params + i)])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn string_expand(&mut self, t: V<'t>, s: V<'t>) -> R<Option<bool>> {
        let Some(of_list) = self
            .names
            .string_of_list
            .filter(|_| !self.string_over_bytes())
        else {
            return Ok(None);
        };
        let is_of_list = |v: V<'t>| matches!(v.k, K::Neu(Head::Const(n, _), _) if n == of_list);
        if let K::Lit(Lit::Str(x)) = t.k
            && is_of_list(s)
        {
            let e = self.str_to_ctor(x)?;
            return Ok(Some(self.def_eq_core(e, s)?));
        }
        if let K::Lit(Lit::Str(x)) = s.k
            && is_of_list(t)
        {
            let e = self.str_to_ctor(x)?;
            return Ok(Some(self.def_eq_core(t, e)?));
        }
        Ok(None)
    }

    /// A constructor of an eta structure, or a recursor with eta or K, that lacks arguments.
    fn partial(&self, v: V<'t>) -> bool {
        let K::Neu(Head::Const(n, _), args) = v.k else {
            return false;
        };
        match self.declar(n) {
            Some(Declar::Ctor(c)) => {
                args.len() < usize::from(c.num_params) + usize::from(c.num_fields)
                    && self.structure_like(c.induct).is_some()
            }
            Some(Declar::Rec(r)) => {
                args.len() <= r.major_idx()
                    && (r.is_k
                        || self
                            .rec_induct(&r)
                            .and_then(|i| self.structure_like(i))
                            .is_some())
            }
            _ => false,
        }
    }

    fn eta_partial(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        if !self.partial(t) && !self.partial(s) {
            return Ok(false);
        }
        let tt = self.type_of(t)?;
        let K::Pi(d, _) = self.whnf(tt)?.k else {
            return Ok(false);
        };
        let st = self.type_of(s)?;
        let K::Pi(e, _) = self.whnf(st)?.k else {
            return Ok(false);
        };
        if !ptr::eq(d, e) && !self.def_eq(d, e)? {
            return Ok(false);
        }
        self.restoring_depth(|vc| {
            let x = vc.binder_local(d);
            let a = vc.apply(t, &[x])?;
            let b = vc.apply(s, &[x])?;
            vc.def_eq(a, b)
        })
    }

    /// Values of a Pi into a unit-like type, or of an eta structure whose fields are all proofs
    /// or unit-like, are all equal. The fields that decide it are themselves equal across values,
    /// so the answer belongs to the type.
    fn unit_valued(&mut self, v: V<'t>) -> R<bool> {
        let ty = self.type_of(v)?;
        let ty = self.whnf(ty)?;
        if let Some(&known) = self.t.unit_like.get(&key(ty)) {
            return Ok(known);
        }
        let unit = self.unit_valued_at(v, ty)?;
        self.t.unit_like.insert(key(ty), unit);
        Ok(unit)
    }

    fn unit_valued_at(&mut self, v: V<'t>, ty: V<'t>) -> R<bool> {
        match ty.k {
            K::Pi(d, _) => self.restoring_depth(|vc| {
                let x = vc.binder_local(d);
                let b = vc.apply(v, &[x])?;
                vc.unit_valued(b)
            }),
            K::Neu(Head::Const(n, _), _) => {
                let Some((_, c)) = self.structure_like(n) else {
                    return Ok(false);
                };
                for i in 0..c.num_fields {
                    let p = self.proj(n, i, v);
                    let pt = self.type_of(p)?;
                    if !self.is_prop(pt)? && !self.unit_valued(p)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn unit_like(&mut self, t: V<'t>, s: V<'t>) -> R<bool> {
        if !self.unit_valued(t)? {
            return Ok(false);
        }
        let tt = self.type_of(t)?;
        let st = self.type_of(s)?;
        self.def_eq_core(tt, st)
    }
}
