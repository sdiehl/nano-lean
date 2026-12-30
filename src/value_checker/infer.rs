use super::eval::{ExprHash, SPINE, WIDE_SPINE, agree};
use super::tables::{Inferred, Mode, Scoped, fx};
use super::value::{Clo, Env, Head, K, Lit, Sub, V, key};
use super::{R, Vc, stat};
use crate::checker::env::Decls;
use crate::term::expr::Expr;
use crate::term::ptr::{ExprPtr, LevelPtr, LevelsPtr, NamePtr};
use crate::{ensure, reject};
use smallvec::SmallVec;
use std::mem::MaybeUninit;
use std::ptr;

/// What inference already resolved if the codomain needs the argument's value.
#[derive(Clone, Copy)]
enum EvalInput<'t> {
    Bound(V<'t>),
    Compound(ExprHash),
}

impl<'t, 'a: 't> Vc<'t, 'a> {
    pub(crate) fn ensure_sort(&mut self, t: V<'t>) -> R<LevelPtr<'t>> {
        if let K::Sort(l) = t.k {
            return Ok(l);
        }
        match self.whnf(t)?.k {
            K::Sort(l) => Ok(l),
            _ => reject!(self, "expected a sort"),
        }
    }

    pub(crate) fn is_prop(&mut self, t: V<'t>) -> R<bool> {
        let s = self.type_of(t)?;
        let s = self.whnf(s)?;
        Ok(match s.k {
            K::Sort(l) => {
                let z = self.ctx.zero();
                self.level_eq(l, z)?
            }
            _ => false,
        })
    }

    fn literal_type(&mut self, n: Option<NamePtr<'t>>) -> R<V<'t>> {
        let ty = self.konst0(n)?;
        let s = self.type_of(ty)?;
        let z = self.ctx.zero();
        let one = self.ctx.succ(z);
        let expected = self.mk(K::Sort(one), false);
        ensure!(self, self.def_eq(s, expected)?, "invalid literal type");
        Ok(ty)
    }

    pub(crate) fn type_of(&mut self, v: V<'t>) -> R<V<'t>> {
        if let Some(t) = self.memo(v).and_then(|m| m.ty.get()) {
            return Ok(t);
        }
        self.tick()?;
        self.guard()?;
        let t = match v.k {
            K::Sort(l) => {
                let l = self.ctx.succ(l);
                self.mk(K::Sort(l), false)
            }
            K::Nat(_) => self.literal_type(self.names.nat)?,
            K::Lit(Lit::Str(_)) => self.literal_type(self.names.string)?,
            K::Lit(Lit::Bytes(_)) => self.literal_type(self.names.byte_array)?,
            K::Pi(d, c) => {
                let s1 = self.type_of(d)?;
                let s1 = self.ensure_sort(s1)?;
                let s2 = self.restoring_depth(|vc| {
                    let x = vc.binder_local(d);
                    let b = vc.inst(c, x)?;
                    let s = vc.type_of(b)?;
                    vc.ensure_sort(s)
                })?;
                let l = self.ctx.imax(s1, s2);
                self.mk(K::Sort(l), false)
            }
            K::Lam(d, c) => {
                let d = self.force(d)?;
                self.mk(K::Pi(d, Clo::new(c.env, c.sub, c.body(), true)), v.open)
            }
            K::Neu(h, args) => {
                let t = match h {
                    Head::Local(_, ty, _) => ty,
                    Head::Const(n, ls) => self.const_type(n, ls)?,
                    Head::Proj(n, i, s) => self.proj_type(n, i, s)?,
                };
                self.apply_type(t, args.iter().copied(), |_, x, _, _| Ok(x))?
            }
        };
        self.memo_of(v).ty.set(Some(t));
        Ok(t)
    }

    fn proj_type(&mut self, name: NamePtr<'t>, idx: u16, s: V<'t>) -> R<V<'t>> {
        let st = self.type_of(s)?;
        let is_prop = self.is_prop(st)?;
        let st = self.whnf(st)?;
        let K::Neu(Head::Const(iname, ls), args) = st.k else {
            reject!(self, "projection of a non-structure")
        };
        ensure!(self, iname == name, "projection type mismatch");
        let Some((ind, ctor)) = self.projectable(name) else {
            reject!(self, "projection of a non-structure")
        };
        ensure!(
            self,
            args.len() == usize::from(ind.num_params),
            "projection of a non-structure"
        );
        let mut r = self.const_type(ctor.info.name, ls)?;
        for &a in args {
            let K::Pi(_, c) = r.k else {
                reject!(self, "expected a function type")
            };
            r = self.inst(c, a)?;
        }
        for i in 0..idx {
            let K::Pi(d, c) = self.whnf(r)?.k else {
                reject!(self, "invalid projection")
            };
            if self.reads_arg(c) {
                ensure!(self, !is_prop || self.is_prop(d)?, "invalid projection");
                let p = self.proj(name, i, s);
                r = self.inst(c, p)?;
            } else {
                let dummy = self.dummy;
                r = self.inst(c, dummy)?;
            }
        }
        let K::Pi(d, _) = self.whnf(r)?.k else {
            reject!(self, "invalid projection")
        };
        ensure!(self, !is_prop || self.is_prop(d)?, "invalid projection");
        Ok(d)
    }

    /// The body's type mentions the binder's local, so `then` consumes it before the depth that
    /// reserves the local is given back.
    #[inline(always)]
    fn infer_binder<T>(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        dom: V<'t>,
        body: ExprPtr<'t>,
        mode: Mode,
        then: impl FnOnce(&mut Self, V<'t>) -> R<T>,
    ) -> R<T> {
        self.restoring_depth(|vc| {
            let x = vc.binder_local(dom);
            let env1 = vc.push(env, x);
            let t = vc.infer(env1, sub, body, mode)?;
            then(vc, t)
        })
    }

    /// Types `(fun x => body) a` by checking `body` once under a local and substituting `a`
    /// into its type, so a ladder of redexes never re-infers the bodies below it.
    fn infer_redex(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        ty: ExprPtr<'t>,
        body: ExprPtr<'t>,
        a: ExprPtr<'t>,
    ) -> R<V<'t>> {
        let (_, dom) = self.infer_domain(env, sub, ty, Mode::Check)?;
        let used = !body.closed() && body.sup() & 1 != 0;
        let v = self.checked_arg(env, sub, a, dom, used)?;
        self.restoring_depth(|vc| {
            let x = vc.binder_local(dom);
            let env1 = vc.push(env, x);
            let t = vc.infer(env1, sub, body, Mode::Check)?;
            match v {
                Some(v) => vc.zeta(x, v, t),
                None => Ok(t),
            }
        })
    }

    /// Only evaluate after checking the domain, and only for a dependent result.
    /// Across conversion we retain a value or hash, never a borrowed table entry.
    #[inline(always)]
    fn checked_arg(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        a: ExprPtr<'t>,
        dom: V<'t>,
        used: bool,
    ) -> R<Option<V<'t>>> {
        let (at, input) = self.infer_input(env, sub, a, Mode::Check)?;
        ensure!(self, self.def_eq(at, dom)?, "application type mismatch");
        if !used {
            return Ok(None);
        }
        self.eval_input(env, sub, a, input).map(Some)
    }

    #[inline(always)]
    fn eval_input(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        input: EvalInput<'t>,
    ) -> R<V<'t>> {
        match input {
            EvalInput::Bound(v) => Ok(v),
            EvalInput::Compound(h) => self.eval_hashed(env, sub, e, h),
        }
    }

    /// Check the sort before evaluating a binder's domain. A variable lookup
    /// or a compound expression hash serves both operations.
    #[inline]
    pub(super) fn infer_domain(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        ty: ExprPtr<'t>,
        mode: Mode,
    ) -> R<(LevelPtr<'t>, V<'t>)> {
        let (s, input) = self.infer_input(env, sub, ty, mode)?;
        let level = self.ensure_sort(s)?;
        Ok((level, self.eval_input(env, sub, ty, input)?))
    }

    fn check_let(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        ty: ExprPtr<'t>,
        val: ExprPtr<'t>,
    ) -> R<(V<'t>, V<'t>)> {
        let (_, tv) = self.infer_domain(env, sub, ty, Mode::Check)?;
        let (at, input) = self.infer_input(env, sub, val, Mode::Check)?;
        ensure!(self, self.def_eq(at, tv)?, "let value type mismatch");
        Ok((tv, self.eval_input(env, sub, val, input)?))
    }

    pub(crate) fn infer(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        mode: Mode,
    ) -> R<V<'t>> {
        Ok(self.infer_input(env, sub, e, mode)?.0)
    }

    #[inline(always)]
    fn infer_input(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        mode: Mode,
    ) -> R<(V<'t>, EvalInput<'t>)> {
        self.guard()?;
        let (t, input) = if let Expr::Var { idx, .. } = *e {
            let Some(v) = env.get(idx) else {
                reject!(self, "unexpected bound variable")
            };
            let ty = match v.k {
                K::Neu(Head::Local(_, ty, _), []) => ty,
                _ => self.type_of(v)?,
            };
            (ty, EvalInput::Bound(v))
        } else {
            let h = self.expr_hash(env, sub, e);
            (
                self.infer_hashed(env, sub, e, mode, h)?,
                EvalInput::Compound(h),
            )
        };
        #[cfg(feature = "memocheck")]
        self.audit_value("type", t, |c| {
            c.audit_bypass();
            c.infer_slow(env, sub, e, mode, c.expr_hash(env, sub, e))
        });
        Ok((t, input))
    }

    /// Hits return from a frameless probe. Whatever calls out happens in `infer_slow`.
    #[inline(always)]
    fn infer_hashed(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        mode: Mode,
        hash: ExprHash,
    ) -> R<V<'t>> {
        let h = hash.exact;
        let closed = e.closed();
        let raw = (e, sub, env.key());
        let checked = if closed {
            self.t.infer_closed[Mode::Check].probe_hashed(h, &(e, sub))
        } else {
            self.t.infer_open[Mode::Check].probe_hashed(h, &raw)
        };
        if let Ok(&Scoped { ty, uparams }) = checked
            && (uparams.is_empty() || uparams == self.uparams)
        {
            stat!(self, closed_hit, closed);
            self.scoped += u64::from(!uparams.is_empty());
            return Ok(ty);
        }
        if !closed
            && mode == Mode::Only
            && let Ok(hit) = self.t.infer_open[Mode::Only].probe_hashed(h, &raw)
        {
            return Ok(hit.ty);
        }
        self.infer_slow(env, sub, e, mode, hash)
    }

    #[cold]
    #[inline(never)]
    fn infer_app_wide(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        mode: Mode,
    ) -> R<V<'t>> {
        let mut args = SmallVec::<[ExprPtr<'t>; WIDE_SPINE]>::new();
        let mut f = e;
        while let Expr::App { fun, arg, .. } = *f {
            args.push(arg);
            f = fun;
        }
        self.infer_spine(env, sub, f, &args, mode)
    }

    /// `args` runs from the outermost argument in.
    #[inline(always)]
    fn infer_spine(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        f: ExprPtr<'t>,
        args: &[ExprPtr<'t>],
        mode: Mode,
    ) -> R<V<'t>> {
        let (ft, rest) = match *f {
            Expr::Lam { ty, body, .. } if mode == Mode::Check => {
                let (&a, rest) = args.split_last().expect("an application has an argument");
                (self.infer_redex(env, sub, ty, body, a)?, rest)
            }
            _ => (self.infer(env, sub, f, mode)?, args),
        };
        self.apply_type(ft, rest.iter().rev().copied(), |vc, a, d, c| {
            let used = vc.uses_arg(c);
            if mode == Mode::Check {
                if !matches!(*a, Expr::Lam { .. }) || !matches!(d.k, K::Pi(..)) {
                    return Ok(vc.checked_arg(env, sub, a, d, used)?.unwrap_or(vc.dummy));
                }
                ensure!(
                    vc,
                    vc.check_lam(env, sub, a, d)?,
                    "application type mismatch"
                );
            }
            if used {
                vc.eval(env, sub, a)
            } else {
                Ok(vc.dummy)
            }
        })
    }

    /// Consume either syntax arguments (checking each domain) or already evaluated values.
    #[inline(always)]
    fn apply_type<A>(
        &mut self,
        mut ft: V<'t>,
        mut args: impl ExactSizeIterator<Item = A>,
        mut argument: impl FnMut(&mut Self, A, V<'t>, Clo<'t>) -> R<V<'t>>,
    ) -> R<V<'t>> {
        while let Some(a) = args.next() {
            let p = match ft.k {
                K::Pi(..) => ft,
                _ => self.whnf(ft)?,
            };
            let K::Pi(d, c) = p.k else {
                reject!(self, "expected a function type")
            };
            let mut x = argument(self, a, d, c)?;
            if c.typed() {
                ft = self.inst(c, x)?;
                continue;
            }
            let k = (key(p), key(x));
            let h = fx(&k);
            let cached = self.t.insts.find(h, &k).copied();
            if let Some(Some(v)) = cached {
                stat!(self, inst_hit);
                #[cfg(feature = "memocheck")]
                self.audit_value("instantiation", v, |vc| {
                    vc.audit_bypass();
                    vc.inst(c, x)
                });
                ft = v;
                continue;
            }
            stat!(self, inst_miss);
            // Fuse only a new prefix with at least two more arguments. A repeat
            // earns a cached Pi, and bounded probes keep their original step costs.
            if cached.is_none()
                && args.len() >= 2
                && self.probe_outer.is_none()
                && matches!(*c.body(), Expr::Pi { .. })
            {
                self.t.insts.insert_new(h, k, None);
                let mut next = c;
                while let Expr::Pi { ty, body, .. } = *next.body() {
                    let Some(a) = args.next() else { break };
                    self.tick()?;
                    // The next domain lives in the function's closure, whereas
                    // the argument still lives in the caller's environment.
                    let env = if next.body().closed() {
                        Env::EMPTY
                    } else {
                        self.push(next.env, x)
                    };
                    let dom = self.eval(env, next.sub, ty)?;
                    next = Clo::new(env, next.sub, body, false);
                    x = argument(self, a, dom, next)?;
                }
                ft = self.inst(next, x)?;
            } else {
                ft = self.inst(c, x)?;
                self.t.insts.insert_new(h, k, Some(ft));
            }
        }
        Ok(ft)
    }

    /// Whether the lambda `e` inhabits the Pi value `want`. Each binder's domain is compared
    /// with the one expected and the body is checked against the instantiated codomain, so the
    /// lambda's own Pi type is never built and compared.
    #[inline(never)]
    fn check_lam(&mut self, env: Env<'t>, sub: Sub<'t>, e: ExprPtr<'t>, want: V<'t>) -> R<bool> {
        let k = (e, sub, if e.closed() { 0 } else { env.key() }, key(want));
        let h = fx(&k);
        if let Some(&uparams) = self.t.checked.find(h, &k)
            && !self.bypassed()
            && self.within(uparams)
        {
            self.scoped += u64::from(!uparams.is_empty());
            return Ok(true);
        }
        let mark = self.scoped;
        let ok = self.restoring_depth(|vc| {
            let (mut env, mut e, mut want) = (env, e, want);
            while let Expr::Lam { ty, body, .. } = *e
                && let K::Pi(d, c) = want.k
            {
                vc.tick()?;
                let (_, dom) = vc.infer_domain(env, sub, ty, Mode::Check)?;
                if !ptr::eq(dom, d) && !vc.def_eq(dom, d)? {
                    return Ok(false);
                }
                let x = vc.binder_local(dom);
                env = vc.push(env, x);
                want = vc.inst(c, x)?;
                e = body;
            }
            let at = vc.infer(env, sub, e, Mode::Check)?;
            vc.def_eq(at, want)
        })?;
        if ok {
            let uparams = if self.scoped == mark {
                LevelsPtr::new(&[])
            } else {
                self.uparams
            };
            self.t.checked.insert_new(h, k, uparams);
        }
        Ok(ok)
    }

    #[inline(never)]
    fn infer_slow(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        mode: Mode,
        hash: ExprHash,
    ) -> R<V<'t>> {
        self.tick()?;
        let closed = e.closed();
        let raw = (e, sub, env.key());
        let mark = self.scoped;
        if closed {
            if !self.bypassed()
                && let Ok(&h) = self.t.infer_closed[Mode::Check].probe_hashed(hash.exact, &(e, sub))
                && self.admit(h)
            {
                stat!(self, closed_hit);
                return Ok(h.ty);
            }
            stat!(self, closed_miss);
            if mode == Mode::Only
                && !self.bypassed()
                && let Ok(h) = self.t.infer_closed[Mode::Only].probe_hashed(hash.exact, &(e, sub))
            {
                return Ok(h.ty);
            }
        }
        let env = if closed {
            Env::EMPTY
        } else if matches!(*e, Expr::Lam { .. } | Expr::Pi { .. } | Expr::Let { .. }) {
            self.trim(env, e)?
        } else {
            env
        };
        if !closed && env.key() != raw.2 && !self.bypassed() {
            let k = (e, sub, env.key());
            let hit = match self.t.infer_open[Mode::Check].get(&k).copied() {
                Some(h) if self.admit(h) => Some(h),
                _ if mode == Mode::Only => self.t.infer_open[Mode::Only].get(&k).copied(),
                _ => None,
            };
            if let Some(h) = hit {
                self.t.infer_open[mode].insert_hashed(hash.exact, raw, h);
                return Ok(h.ty);
            }
        }
        let proj = !closed && matches!(*e, Expr::App { .. }) && !self.bypassed();
        if proj && let Some(h) = self.infer_projected(env, sub, e, mode, hash.projected) {
            self.t.infer_open[mode].insert_hashed(hash.exact, raw, h);
            return Ok(h.ty);
        }
        #[cfg(feature = "memocheck")]
        self.audit_entered();
        let t = match *e {
            Expr::Var { idx, .. } => {
                let Some(v) = env.get(idx) else {
                    reject!(self, "unexpected bound variable")
                };
                self.type_of(v)?
            }
            Expr::Local { .. } => reject!(self, "unexpected local in syntax"),
            Expr::Sort { level, .. } => {
                if mode == Mode::Check {
                    self.check_level(level)?;
                }
                let l = self.subst_level(sub, level);
                let l = self.ctx.succ(l);
                self.mk(K::Sort(l), false)
            }
            Expr::Const { name, levels, .. } => {
                let Some(d) = self.declar(name) else {
                    reject!(self, "unknown constant {}", name.as_ref())
                };
                ensure!(
                    self,
                    levels.len() == d.uparams().len(),
                    "wrong number of universe levels for {}",
                    name.as_ref()
                );
                if mode == Mode::Check {
                    for &l in levels.as_ref() {
                        self.check_level(l)?;
                    }
                }
                let ls = self.subst_levels(sub, levels);
                self.const_type(name, ls)?
            }
            Expr::App { .. } => 'app: {
                let mut args = [MaybeUninit::<ExprPtr<'t>>::uninit(); SPINE];
                // Infer the longest closed prefix through the usual checked cache.
                // Its own spine is closed, so this splits at most once per application.
                let split = cfg!(feature = "closed-prefix")
                    && !closed
                    && mode == Mode::Check
                    && self.probe_outer.is_none();
                let mut n = 0;
                let mut f = e;
                while let Expr::App { fun, arg, .. } = *f {
                    if n == SPINE {
                        break 'app self.infer_app_wide(env, sub, e, mode)?;
                    }
                    args[n].write(arg);
                    n += 1;
                    f = fun;
                    if split && f.closed() {
                        break;
                    }
                }
                // SAFETY: the walk above wrote the first `n` arguments.
                let args = unsafe { &*(ptr::from_ref(&args[..n]) as *const [ExprPtr<'t>]) };
                self.infer_spine(env, sub, f, args, mode)?
            }
            Expr::Lam { ty, body, .. } => {
                let dom = self.eval(env, sub, ty)?;
                if mode == Mode::Check {
                    let s = self.infer(env, sub, ty, Mode::Check)?;
                    self.ensure_sort(s)?;
                    self.infer_binder(env, sub, dom, body, Mode::Check, |_, _| Ok(()))?;
                }
                self.mk(
                    K::Pi(dom, Clo::new(env, sub, body, true)),
                    dom.open || env.open(),
                )
            }
            Expr::Pi { ty, body, .. } => {
                let (s1, dom) = self.infer_domain(env, sub, ty, mode)?;
                let s2 = self.infer_binder(env, sub, dom, body, mode, Self::ensure_sort)?;
                let l = self.ctx.imax(s1, s2);
                self.mk(K::Sort(l), false)
            }
            Expr::Let { data, .. } if mode == Mode::Only || !self.nat_typed(data.ty) => {
                let v = if mode == Mode::Check {
                    self.check_let(env, sub, data.ty, data.val)?.1
                } else {
                    self.eval(env, sub, data.val)?
                };
                let env1 = self.push(env, v);
                self.infer(env1, sub, data.body, mode)?
            }
            // A Nat let body sees a local, so closed literal folding never forces the value.
            Expr::Let { data, .. } => {
                let (tv, v) = self.check_let(env, sub, data.ty, data.val)?;
                let x = self.local(tv, Some(v));
                let env1 = self.push(env, x);
                let t = self.infer(env1, sub, data.body, Mode::Check)?;
                self.zeta(x, v, t)?
            }
            Expr::Proj {
                name, idx, e: s, ..
            } => {
                let sv = if mode == Mode::Check {
                    let (_, input) = self.infer_input(env, sub, s, mode)?;
                    self.eval_input(env, sub, s, input)?
                } else {
                    self.eval(env, sub, s)?
                };
                let p = self.mk(K::Neu(Head::Proj(name, idx, sv), &[]), sv.open);
                self.type_of(p)?
            }
            Expr::NatLit { .. } => self.literal_type(self.names.nat)?,
            Expr::StrLit { s, .. } => {
                let s = s.as_ref().s;
                ensure!(
                    self,
                    self.literal_built(true, s.is_empty()),
                    "string literal before its builtins"
                );
                self.literal_type(self.names.string)?
            }
            Expr::BytesLit { s, .. } => {
                let s = s.as_ref().s;
                ensure!(
                    self,
                    self.literal_built(false, s.is_empty()),
                    "byte array literal before its builtins"
                );
                self.literal_type(self.names.byte_array)?
            }
        };
        let s = Scoped {
            ty: t,
            uparams: if mode == Mode::Only || self.scoped == mark {
                LevelsPtr::new(&[])
            } else {
                self.uparams
            },
        };
        if closed {
            self.t.infer_closed[mode].insert_hashed(hash.exact, (e, sub), s);
        } else {
            // The original environment shares its key with evaluation.
            // Trimming a binder's environment creates a separate key.
            if env.key() != raw.2 {
                self.t.infer_open[mode].insert((e, sub, env.key()), s);
            }
            self.t.infer_open[mode].insert_hashed(hash.exact, raw, s);
            if proj {
                stat!(self, proj_put);
                self.t.infer_proj.insert_new(
                    hash.projected,
                    (e, sub),
                    Inferred { env, ty: s, mode },
                );
            }
        }
        Ok(t)
    }
}

impl<'t, 'a: 't> Vc<'t, 'a> {
    /// An earlier result whose environment agrees with this one on every slot `e` reads.
    #[inline(never)]
    fn infer_projected(
        &mut self,
        env: Env<'t>,
        sub: Sub<'t>,
        e: ExprPtr<'t>,
        mode: Mode,
        h: u64,
    ) -> Option<Scoped<'t>> {
        stat!(self, proj_probe);
        let &Inferred {
            env: o,
            ty,
            mode: m,
        } = self.t.infer_proj.find(h, &(e, sub))?;
        if m == Mode::Only && mode == Mode::Check {
            return None;
        }
        let sl = self.slots(e)?;
        if !agree(o, env, sl) {
            return None;
        }
        if !self.admit(ty) {
            return None;
        }
        stat!(self, proj_hit);
        Some(ty)
    }

    /// Whether a cached type's parameters are in scope, recording the dependence if it has one.
    /// The frameless probes in `infer_hashed` inline the two cheap cases of this.
    #[inline(always)]
    fn admit(&mut self, s: Scoped<'t>) -> bool {
        if !self.within(s.uparams) {
            return false;
        }
        if !s.uparams.is_empty() {
            self.scoped += 1;
        }
        true
    }
}

impl<'t, 'a: 't> Vc<'t, 'a> {
    fn nat_typed(&self, ty: ExprPtr<'t>) -> bool {
        matches!(*ty, Expr::Const { name, .. } if Some(name) == self.names.nat)
    }
}
