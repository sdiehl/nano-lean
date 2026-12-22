use super::session::{arena_exhausted, bridged};
use super::*;
use crate::checker::{self, Adapter, CheckPath};
use crate::import::import_bytes;
use crate::resource::Budget;
use crate::term::outcome::{Decline, Failure};
use std::fmt::Write;

/// The one-shot path the session must agree with.
fn check<'a>(
    store: &'a Store<'a>,
    arena: &mut Arena,
    idx: u32,
    limits: Limits,
    adapter: Option<&mut Adapter<'a>>,
    native_only: bool,
) -> Result<CheckPath, Failure> {
    if bridged(store.declars[idx as usize]) {
        return checker::check_with_adapter(store, arena, idx, limits, adapter, native_only);
    }
    let mut vc = Vc::new(store, arena, limits);
    let result = vc.check(idx);
    let rest = Limits {
        steps: vc.steps_left,
        ..limits
    };
    drop(vc);
    if arena_exhausted(&result, native_only) {
        arena.reset();
        return checker::check_existing_only(store, arena, idx, rest, adapter)
            .map(|()| CheckPath::Fallback);
    }
    result.map(|()| CheckPath::Primary)
}

macro_rules! fixtures {
    ($($f:literal),*) => { [$((concat!($f), include_bytes!(concat!("../../tests/fixtures/", $f)).as_slice())),*] };
}

#[test]
fn fixture_outcomes_match_the_term_checker() {
    let all = fixtures!(
        "frame-missing-binder-63.ndjson",
        "frame-missing-binder-64.ndjson",
        "frame-missing-binder-65.ndjson",
        "frame-missing-binder-70.ndjson",
        "frame-valid-63.ndjson",
        "frame-valid-64.ndjson",
        "frame-valid-65.ndjson",
        "frame-valid-70.ndjson",
        "frame-wrong-value-63.ndjson",
        "frame-wrong-value-64.ndjson",
        "frame-wrong-value-65.ndjson",
        "frame-wrong-value-70.ndjson",
        "foundations.ndjson",
        "inductive-boundaries.ndjson",
        "invalid-loose-bvar.ndjson",
        "invalid-loose-bvar-under-binder.ndjson",
        "invalid-nested-parameter.ndjson",
        "mutual.ndjson",
        "nested-minimal.ndjson",
        "nested.ndjson",
        "neutral.ndjson",
        "ordinary.ndjson",
        "primitives.ndjson",
        "projection-prop.ndjson",
        "reduction.ndjson",
        "session-universe-scope.ndjson",
        "session-universe-subset.ndjson",
        "smoke.ndjson",
        "theorem-reduction.ndjson",
        "valid-deep-sparse-scope.ndjson"
    );
    for (file, bytes) in all {
        let arena = Arena::new();
        let store = import_bytes(&arena, bytes).unwrap();
        let mut a = Adapter::new(&store);
        let mut b = Adapter::new(&store);
        let mut c = Adapter::new(&store);
        let mut session = Session::new(&store);
        for i in 0..store.declars.len() as u32 {
            let mut local = Arena::new();
            let old = checker::check_with_adapter(
                &store,
                &mut local,
                i,
                Limits::default(),
                Some(&mut a),
                true,
            );
            local.reset();
            let new = check(&store, &mut local, i, Limits::default(), Some(&mut b), true);
            let name = store.declars[i as usize].name();
            assert!(
                !matches!(new, Err(Failure::Internal(_))),
                "{file}: {name}: {}",
                new.as_ref().err().map_or("", |f| f.reason())
            );
            let kind = |r: &Result<CheckPath, Failure>| {
                r.as_ref()
                    .map_err(super::super::term::outcome::Failure::status)
                    .copied()
            };
            assert_eq!(kind(&old), kind(&new), "{file}: {name}");
            let shared = session.check(i, Limits::default(), Some(&mut c), true);
            assert_eq!(kind(&old), kind(&shared), "{file}: {name} in a session");
        }
    }
}

#[test]
fn nat_let_value_is_not_folded_in_its_body() {
    let bytes = include_bytes!("../../tests/fixtures/let/nat-let-fold.ndjson");
    let arena = Arena::new();
    let store = import_bytes(&arena, bytes).unwrap();
    let mut a = Adapter::new(&store);
    let mut b = Adapter::new(&store);
    for i in 0..store.declars.len() as u32 {
        let mut local = Arena::new();
        let name = store.declars[i as usize].name();
        let term = checker::check_with_adapter(
            &store,
            &mut local,
            i,
            Limits::default(),
            Some(&mut a),
            true,
        );
        assert!(term.is_ok(), "term core: {name}");
        local.reset();
        let value = check(&store, &mut local, i, Limits::default(), Some(&mut b), true);
        assert!(value.is_ok(), "value core: {name}");
    }
}

#[test]
fn deep_term_declines_instead_of_overflowing() {
    const DEPTH: usize = 200_000;
    let mut s = String::from(concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"f\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"d\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
        "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
        "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":1},\"ie\":2}\n",
        "{\"axiom\":{\"name\":3,\"levelParams\":[],\"type\":2,\"isUnsafe\":false}}\n",
        "{\"const\":{\"name\":2,\"us\":[]},\"ie\":3}\n",
        "{\"const\":{\"name\":3,\"us\":[]},\"ie\":4}\n",
    ));
    for i in 0..DEPTH {
        writeln!(
            s,
            "{{\"app\":{{\"arg\":{},\"fn\":4}},\"ie\":{}}}",
            3 + i,
            5 + i
        )
        .unwrap();
    }
    writeln!(
        s,
        "{{\"def\":{{\"all\":[4],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":4,\"safety\":\"safe\",\"type\":1,\"value\":{}}}}}",
        4 + DEPTH
    )
    .unwrap();
    std::thread::Builder::new()
        .stack_size(4 << 20)
        .spawn(move || {
            let arena = Arena::new();
            let store = import_bytes(&arena, s.as_bytes()).unwrap();
            let mut local = Arena::new();
            let r = check(&store, &mut local, 3, Limits::default(), None, true);
            let reason = r.as_ref().err().map_or("accepted", Failure::reason);
            assert!(
                matches!(r, Err(Failure::Declined(Decline::Exhausted(Budget::Stack)))),
                "{reason}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn fused_pi_spine_checks_dependent_domains() {
    use tables::Mode;
    use value::{Env, key};

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    // f : (A : Sort 2) -> A -> A -> A. The last argument must still
    // be checked against A even though the result ignores it.
    for (probe, bad) in [(false, false), (true, false), (false, true)] {
        let local = Arena::new();
        let mut vc = Vc::new(&store, &local, Limits::default());
        let id = Sub::ID;
        let z = vc.ctx.zero();
        let one = vc.ctx.succ(z);
        let two = vc.ctx.succ(one);
        let prop = vc.ctx.sort(z);
        let ty = vc.ctx.sort(one);
        let universe = vc.ctx.sort(two);
        let v0 = vc.ctx.var(0);
        let v1 = vc.ctx.var(1);
        let v2 = vc.ctx.var(2);
        let tail = vc.ctx.pi(v1, v2);
        let body = vc.ctx.pi(v0, tail);
        let pi = vc.ctx.pi(universe, body);
        let ft = vc.eval(Env::EMPTY, id, pi).unwrap();
        let f = vc.fresh_local(ft);
        let env = vc.push(Env::EMPTY, f);
        let expected = vc.eval(Env::EMPTY, id, ty).unwrap();
        let app = vc.ctx.apps(v0, &[ty, prop, if bad { ty } else { prop }]);
        vc.probe_outer = probe.then_some(vc.steps_left);
        let result = vc.infer(env, id, app, Mode::Check);
        if bad {
            assert!(result.is_err());
            assert_eq!(vc.failure().reason(), "application type mismatch");
            continue;
        }
        assert!(std::ptr::eq(result.unwrap(), expected));
        let k = (key(ft), key(expected));
        // Audits recompute the application. Later probe entries can evict
        // the first prefix from the direct-mapped table.
        if !cfg!(feature = "memocheck") {
            let fused = matches!(vc.t.insts.probe(&k), Ok(None));
            assert_eq!(fused, !probe);
        }
        // A partial application needs an actual Pi, even after fusion.
        let prefix = vc.apply(f, &[expected]).unwrap();
        let actual = vc.type_of(prefix).unwrap();
        assert!(matches!(actual.k, K::Pi(d, _) if std::ptr::eq(d, expected)));
        assert!(vc.t.insts.probe(&k).unwrap().is_some());
        let value = vc.eval(env, id, app).unwrap();
        assert!(std::ptr::eq(vc.type_of(value).unwrap(), expected));
    }
}

#[test]
fn closed_prefix_checks_the_dependent_suffix_in_order() {
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    vc.limit = store.declars.len() as u32;
    let id = Sub::ID;
    let z = vc.ctx.zero();
    let one = vc.ctx.succ(z);
    let levels = vc.ctx.levels(&[one, one]);
    let name = vc.ctx.str1("chooseLeft");
    let f = vc.ctx.konst(name, levels);
    let prop = vc.ctx.sort(z);
    let prefix = vc.ctx.app(f, prop);
    // chooseLeft Prop : (B : Type) -> Prop -> B -> Prop
    let ty = vc.ctx.sort(one);
    let domain = vc.eval(Env::EMPTY, id, ty).unwrap();
    let expected = vc.eval(Env::EMPTY, id, prop).unwrap();
    let b_ty = vc.fresh_local(domain);
    let p = vc.fresh_local(expected);
    let b = vc.fresh_local(b_ty);
    let env = vc.push(Env::EMPTY, b_ty);
    let env = vc.push(env, p);
    let env = vc.push(env, b);
    let v2 = vc.ctx.var(2);
    let v1 = vc.ctx.var(1);
    let v0 = vc.ctx.var(0);
    let app = vc.ctx.apps(prefix, &[v2, v1, v0]);
    let result = vc.infer(env, id, app, Mode::Check).unwrap();
    assert!(std::ptr::eq(result, expected));
    assert_eq!(
        vc.t.infer_closed[Mode::Check].get(&(prefix, id)).is_some(),
        cfg!(feature = "closed-prefix")
    );

    // The result ignores the last argument, but it must still inhabit B.
    let bad = vc.ctx.apps(prefix, &[v2, v1, v1]);
    vc.infer(env, id, bad, Mode::Only).unwrap();
    assert!(vc.infer(env, id, bad, Mode::Check).is_err());
    assert_eq!(vc.failure().reason(), "application type mismatch");
}

#[test]
fn closed_prefix_respects_universe_scope_and_probes() {
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    vc.limit = store.declars.len() as u32;
    let id = Sub::ID;
    let name = vc.ctx.str1("u");
    let u = vc.ctx.param(name);
    vc.uparams = vc.ctx.levels(&[u]);
    let succ = vc.ctx.succ(u);
    let levels = vc.ctx.levels(&[succ]);
    let name = vc.ctx.str1("identity");
    let f = vc.ctx.konst(name, levels);
    let sort = vc.ctx.sort(u);
    let prefix = vc.ctx.app(f, sort);
    let ty = vc.eval(Env::EMPTY, id, sort).unwrap();
    let x = vc.ctx.var(0);
    let app = vc.ctx.app(prefix, x);
    for probe in [true, false] {
        let v = vc.fresh_local(ty);
        let env = vc.push(Env::EMPTY, v);
        vc.probe_outer = probe.then_some(vc.steps_left);
        vc.infer(env, id, app, Mode::Check).unwrap();
        // Audits recompute the application outside the probe.
        if !cfg!(feature = "memocheck") {
            assert_eq!(
                vc.t.infer_closed[Mode::Check].get(&(prefix, id)).is_some(),
                cfg!(feature = "closed-prefix") && !probe
            );
        }
    }
    vc.uparams = vc.empty_levels;
    vc.included.clear();
    let v = vc.fresh_local(ty);
    let env = vc.push(Env::EMPTY, v);
    assert!(vc.infer(env, id, app, Mode::Check).is_err());
    assert_eq!(vc.failure().reason(), "undeclared universe parameter");
}

#[test]
fn closed_lambda_prefix_handles_short_and_wide_suffixes() {
    use eval::SPINE;
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let z = vc.ctx.zero();
    let one = vc.ctx.succ(z);
    let ty = vc.ctx.sort(one);
    let prop = vc.ctx.sort(z);
    let expected = vc.eval(Env::EMPTY, id, ty).unwrap();
    let v = vc.fresh_local(expected);
    let env = vc.push(Env::EMPTY, v);
    let x = vc.ctx.var(0);
    for n in [1, SPINE, SPINE + 1] {
        let mut f = x;
        for _ in 0..=n {
            f = vc.ctx.lam(ty, f);
        }
        let prefix = vc.ctx.app(f, prop);
        let app = vc.ctx.apps(prefix, &vec![x; n]);
        let result = vc.infer(env, id, app, Mode::Check).unwrap();
        assert!(std::ptr::eq(result, expected));
    }
}

#[test]
fn fx_at_matches_fx() {
    use tables::{FX_K, fx, fx_at};
    for k in [
        (0u64, 0u64, 0u64, 0usize),
        (1, 2, 3, 4),
        (u64::MAX, 1 << 48, 7, usize::MAX),
    ] {
        assert_eq!(fx_at(FX_K, &k), fx(&k));
        assert_eq!(fx_at(FX_K, &(k.0, k.1)), fx(&(k.0, k.1)));
    }
}

#[test]
fn conversion_reuses_current_reducts_and_nested_equalities() {
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let z = vc.ctx.zero();
    let one = vc.ctx.succ(z);
    let ty = vc.mk(K::Sort(one), false);
    let prop = vc.mk(K::Sort(z), false);
    let a = vc.local(ty, Some(prop));
    let b = vc.local(ty, Some(prop));
    vc.whnf(a).unwrap();
    vc.whnf(b).unwrap();

    // One step buys the initial conversion tick, but no further reductions.
    let budget = vc.steps_left;
    vc.steps_left = 1;
    assert!(vc.def_eq(a, b).unwrap());
    assert_eq!(vc.steps_left, 0);
    vc.steps_left = budget;

    // A stale reduct would incorrectly identify a fresh variable with Prop.
    let other = vc.fresh_local(ty);
    let stale = vc.memo_of(other);
    stale.whnf.set(Some(prop));
    stale.epoch.set(0);
    assert!(!vc.def_eq(a, other).unwrap());

    let t = vc.ctx.sort(one);
    let pi = vc.ctx.pi(t, t);
    let ft = vc.eval(Env::EMPTY, Sub::ID, pi).unwrap();
    let f = vc.fresh_local(ft);
    let fa = vc.apply(f, &[a]).unwrap();
    let fb = vc.apply(f, &[b]).unwrap();
    assert!(vc.def_eq(fa, fb).unwrap());
    let left = vc.apply(f, &[fa]).unwrap();
    let right = vc.apply(f, &[fb]).unwrap();
    vc.steps_left = 1;
    assert!(vc.def_eq(left, right).unwrap());
    assert_eq!(vc.steps_left, 0);
}

#[test]
fn checked_arguments_use_the_callers_environment() {
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let one = vc.ctx.succ(vc.ctx.zero());
    let ty = vc.ctx.sort(one);
    let domain = vc.eval(Env::EMPTY, id, ty).unwrap();
    let x = vc.ctx.var(0);
    let g = vc.ctx.var(1);
    let f = vc.ctx.var(2);
    // f : (A : Type) -> A, g : Type -> Type. Check f x and f (g x)
    // twice with different x, reusing the same open syntax.
    let fty = vc.ctx.pi(ty, x);
    let gty = vc.ctx.pi(ty, ty);
    let ft = vc.eval(Env::EMPTY, id, fty).unwrap();
    let gt = vc.eval(Env::EMPTY, id, gty).unwrap();
    let fv = vc.fresh_local(ft);
    let gv = vc.fresh_local(gt);
    let env = vc.push(Env::EMPTY, fv);
    let env = vc.push(env, gv);
    let gx = vc.ctx.app(g, x);
    let fx = vc.ctx.app(f, x);
    let fgx = vc.ctx.app(f, gx);
    for _ in 0..2 {
        let xv = vc.fresh_local(domain);
        let caller = vc.push(env, xv);
        let expected = vc.apply(gv, &[xv]).unwrap();
        let direct = vc.infer(caller, id, fx, Mode::Check).unwrap();
        let compound = vc.infer(caller, id, fgx, Mode::Check).unwrap();
        assert!(std::ptr::eq(direct, xv));
        assert!(std::ptr::eq(compound, expected));
    }
}

#[test]
fn evaluated_spines_share_values_with_split_applications() {
    use eval::SPINE;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let name = vc.ctx.str1("f");
    let constant = vc.ctx.konst(name, vc.empty_levels);
    let var = vc.ctx.var(0);
    let prop = vc.ctx.sort(vc.ctx.zero());
    let family = vc.fresh_local(vc.dummy);
    let env = vc.push(Env::EMPTY, family);
    let mut args = Vec::new();
    let mut vals = Vec::new();
    for n in 1..=SPINE + 1 {
        let arg = if n % 2 == 0 { var } else { prop };
        args.push(arg);
        vals.push(vc.eval(env, id, arg).unwrap());
        for head in [constant, var] {
            let app = vc.ctx.apps(head, &args);
            let direct = vc.eval(env, id, app).unwrap();
            let f = vc.eval(env, id, head).unwrap();
            let prefix = vc.apply(f, &vals[..n / 2]).unwrap();
            let split = vc.apply(prefix, &vals[n / 2..]).unwrap();
            assert!(std::ptr::eq(direct, split), "arity {n}");
            assert_eq!(direct.open, head == var || n > 1);
            let K::Neu(_, actual) = direct.k else {
                unreachable!()
            };
            assert_eq!(actual.len(), n);
            assert!(actual.iter().zip(&vals).all(|(&a, &b)| std::ptr::eq(a, b)));
        }
    }
}

#[test]
fn evaluating_a_lambda_spine_applies_the_remaining_arguments() {
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let var = vc.ctx.var(0);
    let prop = vc.ctx.sort(vc.ctx.zero());
    let f = vc.fresh_local(vc.dummy);
    let env = vc.push(Env::EMPTY, f);
    let identity = vc.ctx.lam(prop, var);
    let app = vc.ctx.apps(identity, &[var, prop, var]);
    let actual = vc.eval(env, id, app).unwrap();
    let p = vc.eval(env, id, prop).unwrap();
    let expected = vc.apply(f, &[p, f]).unwrap();
    assert!(std::ptr::eq(actual, expected));
}

#[test]
fn substitution_handles_are_canonical_until_recycle() {
    use tables::{fx, fx_at};

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let u = vc.ctx.str1("u");
    let v = vc.ctx.str1("v");
    let u = vc.ctx.param(u);
    let v = vc.ctx.param(v);
    let us = vc.ctx.levels(&[u]);
    let vs = vc.ctx.levels(&[v]);
    let z = vc.ctx.zero();
    let zs = vc.ctx.levels(&[z]);
    assert!(vc.sub(vc.empty_levels, vc.empty_levels) == Sub::ID);
    assert!(vc.sub(us, us) == Sub::ID);
    let first = vc.sub(us, zs);
    assert!(first != Sub::ID);
    assert!(first != vc.sub(vs, zs));
    assert!(first != vc.sub(us, vs));
    let mut l = z;
    for _ in 0..128 {
        l = vc.ctx.succ(l);
        let ls = vc.ctx.levels(&[l]);
        vc.sub(us, ls);
    }
    assert!(first == vc.sub(us, zs));
    // A later declaration in this session still uses the original handle.
    let saved = vc.t.durable();
    vc.t.absorb(saved);
    assert!(first == vc.sub(us, zs));
    assert_eq!(fx_at(vc.fxk, &first), fx(&first));
    assert_eq!(vc.subst_level(first, u), z);
    assert_eq!(vc.subst_level(first, v), v);
    assert_eq!(vc.subst_levels(first, us), zs);
    let pair = (us, zs);
    let spare = std::mem::take(&mut vc.t).recycle().revive();
    assert!(spare.subs.find(fx(&pair), |p| *p == pair).is_none());
}

#[test]
fn neutral_spines_distinguish_universe_substitutions() {
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let z = vc.ctx.zero();
    let u = vc.ctx.str1("u");
    let param = vc.ctx.param(u);
    let params = vc.ctx.levels(&[param]);
    let levels = vc.ctx.levels(&[z]);
    let sub = vc.sub(params, levels);
    let name = vc.ctx.str1("f");
    let poly = vc.ctx.konst(name, params);
    let mono = vc.ctx.konst(name, levels);
    let p = vc.ctx.sort(z);
    let generic = vc.ctx.app(poly, p);
    let concrete = vc.ctx.app(mono, p);
    let x = vc.eval(Env::EMPTY, sub, generic).unwrap();
    let y = vc.eval(Env::EMPTY, Sub::ID, concrete).unwrap();
    let other = vc.eval(Env::EMPTY, Sub::ID, generic).unwrap();
    assert!(std::ptr::eq(x, y));
    assert!(!std::ptr::eq(x, other));
}

#[test]
fn beta_frames_keep_binder_order_and_captures() {
    use eval::SPINE;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let prop = vc.ctx.sort(vc.ctx.zero());
    let outer = vc.fresh_local(vc.dummy);
    let env = vc.push(Env::EMPTY, outer);
    let x = vc.ctx.var(0);
    let args: Vec<_> = (0..=SPINE).map(|_| vc.fresh_local(vc.dummy)).collect();
    for n in [1, 2, 3, 5, SPINE, SPINE + 1] {
        let args = &args[..n];
        let last = args[n - 1];
        let first = vc.ctx.var((n - 1) as u32);
        let captured = vc.ctx.var(n as u32);
        let short = vc.ctx.var(n.min(3) as u32 - 1);
        let cases = [
            (prop, vc.eval(Env::EMPTY, id, prop).unwrap()),
            (x, last),
            (first, args[0]),
            (captured, outer),
            (vc.ctx.app(first, x), vc.apply(args[0], &[last]).unwrap()),
            (
                vc.ctx.app(short, x),
                vc.apply(args[n.saturating_sub(3)], &[last]).unwrap(),
            ),
            (vc.ctx.app(captured, x), vc.apply(outer, &[last]).unwrap()),
        ];
        for (mut body, expected) in cases {
            for _ in 0..n {
                body = vc.ctx.lam(prop, body);
            }
            let f = vc.eval(env, id, body).unwrap();
            let actual = vc.apply(f, args).unwrap();
            assert!(std::ptr::eq(actual, expected), "arity {n}");
            let mut split = f;
            for &a in args {
                split = vc.apply(split, &[a]).unwrap();
            }
            assert!(std::ptr::eq(split, expected), "split arity {n}");
        }
    }
}

#[test]
fn instantiation_distinguishes_a_variable_from_its_type() {
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let prop = vc.ctx.sort(vc.ctx.zero());
    let ty = vc.eval(Env::EMPTY, id, prop).unwrap();
    let x = vc.fresh_local(ty);
    let y = vc.fresh_local(ty);
    let env = vc.push(Env::EMPTY, y);
    for (idx, expected) in [(0, x), (1, y)] {
        let body = vc.ctx.var(idx);
        let lam = vc.ctx.lam(prop, body);
        let f = vc.eval(env, id, lam).unwrap();
        let K::Lam(_, c) = f.k else { unreachable!() };
        assert!(std::ptr::eq(vc.inst(c, x).unwrap(), expected));
        let K::Pi(_, typed) = vc.type_of(f).unwrap().k else {
            unreachable!()
        };
        assert!(std::ptr::eq(vc.inst(typed, x).unwrap(), ty));
    }
}

#[test]
fn projected_environments_agree_only_on_present_slots() {
    use eval::{Slots, agree};
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let mut a = Env::EMPTY;
    let mut b = Env::EMPTY;
    for i in (0..66).rev() {
        let x = vc.fresh_local(vc.dummy);
        let y = if i == 1 || i == 30 {
            vc.fresh_local(vc.dummy)
        } else {
            x
        };
        a = vc.push(a, x);
        b = vc.push(b, y);
    }
    for i in 0..32 {
        for j in i..32 {
            let mask = (1 << i) | (1 << j);
            assert_eq!(
                agree(a, b, Slots::Mask(mask)),
                mask & ((1 << 1) | (1 << 30)) == 0
            );
            assert!(!agree(Env::EMPTY, Env::EMPTY, Slots::Mask(mask)));
        }
    }
}

#[test]
fn dependent_argument_reuses_only_computed_values() {
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    // g : (A : Sort 2) -> A -> A -> A. The type of g Type x Prop needs
    // only Type, but its value must retain x and Prop in the original order.
    for (probe, wrong_domain, wrong_arg) in [
        (false, false, false),
        (true, false, false),
        (false, true, false),
        (false, false, true),
    ] {
        let local = Arena::new();
        let mut vc = Vc::new(&store, &local, Limits::default());
        let id = Sub::ID;
        let z = vc.ctx.zero();
        let one = vc.ctx.succ(z);
        let two = vc.ctx.succ(one);
        let prop = vc.ctx.sort(z);
        let ty = vc.ctx.sort(one);
        let universe = vc.ctx.sort(two);
        let x = vc.ctx.var(0);
        let g = vc.ctx.var(1);
        let f = vc.ctx.var(2);
        let tail = vc.ctx.pi(g, f);
        let body = vc.ctx.pi(x, tail);
        let gty = vc.ctx.pi(universe, body);
        let fty = vc.ctx.pi(if wrong_domain { prop } else { ty }, x);
        let ft = vc.eval(Env::EMPTY, id, fty).unwrap();
        let gt = vc.eval(Env::EMPTY, id, gty).unwrap();
        let tv = vc.eval(Env::EMPTY, id, ty).unwrap();
        let fv = vc.fresh_local(ft);
        let gv = vc.fresh_local(gt);
        let xv = vc.fresh_local(tv);
        let env = vc.push(Env::EMPTY, fv);
        let env = vc.push(env, gv);
        let env = vc.push(env, xv);
        let inner = vc.ctx.apps(g, &[ty, x, if wrong_arg { ty } else { prop }]);
        let outer = vc.ctx.app(f, inner);
        vc.probe_outer = probe.then_some(vc.steps_left);
        let result = vc.infer(env, id, outer, Mode::Check);
        if wrong_domain || wrong_arg {
            assert!(result.is_err());
            assert_eq!(vc.failure().reason(), "application type mismatch");
            assert!(vc.t.eval_memo.probe(&(inner, id, env.key())).is_err());
            continue;
        }
        let pv = vc.eval(Env::EMPTY, id, prop).unwrap();
        let expected = vc.apply(gv, &[tv, xv, pv]).unwrap();
        assert!(std::ptr::eq(result.unwrap(), expected));
        assert!(std::ptr::eq(vc.eval(env, id, inner).unwrap(), expected));
    }
}

#[test]
fn repeated_arguments_recheck_the_domain_and_universe_scope() {
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    for change_scope in [false, true] {
        let local = Arena::new();
        let mut vc = Vc::new(&store, &local, Limits::default());
        let id = Sub::ID;
        let name = vc.ctx.str1("u");
        let u = vc.ctx.param(name);
        vc.uparams = vc.ctx.levels(&[u]);
        let one = vc.ctx.succ(vc.ctx.zero());
        let ty = vc.ctx.sort(one);
        let prop = vc.ctx.sort(vc.ctx.zero());
        let succ = vc.ctx.succ(u);
        let domain = vc.ctx.sort(succ);
        let arg = vc.ctx.sort(u);
        let g = vc.ctx.var(0);
        let f = vc.ctx.var(1);
        let other = vc.ctx.var(2);
        let gty = vc.ctx.pi(domain, ty);
        let fty = vc.ctx.pi(ty, g);
        let other_ty = if change_scope {
            fty
        } else {
            vc.ctx.pi(prop, g)
        };
        let mut env = Env::EMPTY;
        for expr in [other_ty, fty, gty] {
            let t = vc.eval(Env::EMPTY, id, expr).unwrap();
            let v = vc.fresh_local(t);
            env = vc.push(env, v);
        }
        let inner = vc.ctx.app(g, arg);
        let first = vc.ctx.app(f, inner);
        let second = vc.ctx.app(other, inner);
        vc.infer(env, id, first, Mode::Check).unwrap();
        if change_scope {
            vc.uparams = vc.empty_levels;
            vc.included.clear();
        }
        assert!(vc.infer(env, id, second, Mode::Check).is_err());
        let reason = if change_scope {
            "undeclared universe parameter"
        } else {
            "application type mismatch"
        };
        assert_eq!(vc.failure().reason(), reason);
    }
}

#[test]
fn binder_domains_share_inputs_only_in_the_callers_environment() {
    use tables::Mode;
    use value::Env;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let id = Sub::ID;
    let one = vc.ctx.succ(vc.ctx.zero());
    let ty = vc.ctx.sort(one);
    let tv = vc.eval(Env::EMPTY, id, ty).unwrap();
    let x = vc.ctx.var(0);
    let y = vc.ctx.var(1);
    let let_x = vc.ctx.let_(ty, x, x, false);
    let let_y = vc.ctx.let_(ty, y, x, false);
    let outer = vc.fresh_local(tv);
    let env = vc.push(Env::EMPTY, outer);
    for mode in [Mode::Only, Mode::Check] {
        let inner = vc.fresh_local(tv);
        let caller = vc.push(env, inner);
        for (expr, expected) in [(x, inner), (y, outer), (let_x, inner), (let_y, outer)] {
            let (level, v) = vc.infer_domain(caller, id, expr, mode).unwrap();
            assert_eq!(level, one);
            assert!(std::ptr::eq(v, expected));
        }
    }
    let bad = vc.ctx.let_(ty, ty, x, false);
    assert!(vc.infer_domain(env, id, bad, Mode::Check).is_err());
    assert_eq!(vc.failure().reason(), "let value type mismatch");
}

#[cfg(feature = "neutral-cache")]
#[test]
fn neutral_cache_collisions_preserve_canonical_values() {
    use intern::SpineHash;

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let f = Head::Const(vc.ctx.str1("f"), vc.empty_levels);
    let g = Head::Const(vc.ctx.str1("g"), vc.empty_levels);
    let x = vc.fresh_local(vc.dummy);
    let y = vc.fresh_local(vc.dummy);

    // Force both the front slot and the full hash to collide.
    let a = vc.neu_hashed(f, &[x], &[y], SpineHash::default());
    let hit = vc.neu_hashed(f, &[], &[x, y], SpineHash::default());
    assert!(std::ptr::eq(a, hit));
    #[cfg(feature = "vstats")]
    assert_eq!(vc.stats.neu_front_hit, 1);
    let b = vc.neu_hashed(g, &[x], &[y], SpineHash::default());
    let c = vc.neu_hashed(g, &[y], &[x], SpineHash::default());
    assert!(!std::ptr::eq(a, b));
    assert!(!std::ptr::eq(b, c));
    let again = vc.neu_hashed(f, &[x, y], &[], SpineHash::default());
    assert!(std::ptr::eq(a, again));
    assert_eq!(vc.t.neus.len(), 3);

    let spare = std::mem::take(&mut vc.t).recycle().revive();
    assert!(spare.neu_front.is_empty());
    assert!(spare.neus.is_empty());
}

#[test]
fn neutral_spines_own_both_slices_and_survive_arena_growth() {
    use value::{K, Val, key};

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let name = vc.ctx.str1("f");
    let head = Head::Const(name, vc.empty_levels);
    let x = vc.fresh_local(vc.dummy);
    let y = vc.fresh_local(vc.dummy);
    let mut saved = Vec::new();
    // Use a fresh arity for each split so each first call must allocate.
    for (n, split) in [
        (0, 0),
        (1, 0),
        (2, 2),
        (3, 1),
        (4, 0),
        (5, 2),
        (16, 15),
        (17, 4),
        (4097, 2048),
    ] {
        let mut args = vec![vc.dummy; n];
        if split > 0 {
            args[split - 1] = x;
        }
        if split < n && n != 4 {
            args[split] = y;
        }
        let v = vc.neu(head, &args[..split], &args[split..]);
        vc.memo_of(v).ty.set(Some(x));
        saved.push((v, args.clone()));
        args.fill(vc.dummy);
    }
    for (v, expected) in saved {
        let n = expected.len();
        let K::Neu(_, spine) = v.k else {
            unreachable!()
        };
        assert_eq!(spine.as_ptr().addr(), key(v) + size_of::<Val>());
        assert_eq!(spine.len(), n);
        assert_eq!(v.open, expected.iter().any(|arg| arg.open));
        assert!(
            spine
                .iter()
                .zip(&expected)
                .all(|(a, b)| std::ptr::eq(*a, *b))
        );
        let again = vc.neu(head, &[], &expected);
        assert!(std::ptr::eq(v, again));
        assert!(std::ptr::eq(vc.memo(again).unwrap().ty.get().unwrap(), x));
    }
}

#[test]
fn closure_tag_preserves_expression_metadata() {
    use crate::term::expr::NLB_MASK;
    use value::{Clo, Env};

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let prop = vc.ctx.sort(vc.ctx.zero());
    let deep = vc.ctx.var(u32::from(NLB_MASK) - 1);
    let free = vc.ctx.local(1, prop);
    let both = vc.ctx.app(free, deep);
    assert_eq!(both.meta(), u16::MAX);
    for body in [prop, deep, free, both] {
        for typed in [false, true] {
            let c = Clo::new(Env::EMPTY, Sub::ID, body, typed);
            assert_eq!(c.typed(), typed);
            assert_eq!(c.body(), body);
            assert!(std::ptr::eq(c.body().as_ref(), body.as_ref()));
        }
    }
}

#[test]
fn closure_tag_distinguishes_interned_pi_values() {
    use value::{Clo, Env};

    let arena = Arena::new();
    let store = import_bytes(&arena, include_bytes!("../../tests/fixtures/smoke.ndjson")).unwrap();
    let local = Arena::new();
    let mut vc = Vc::new(&store, &local, Limits::default());
    let one = vc.ctx.succ(vc.ctx.zero());
    let ty = vc.ctx.sort(one);
    let d = vc.eval(Env::EMPTY, Sub::ID, ty).unwrap();
    let body = vc.ctx.var(0);
    // On a local A : Type, one codomain returns A and the other returns Type.
    let direct = Clo::new(Env::EMPTY, Sub::ID, body, false);
    let typed = Clo::new(Env::EMPTY, Sub::ID, body, true);
    let p = vc.mk_pi(d, direct, false);
    let q = vc.mk_pi(d, typed, false);
    assert!(std::ptr::eq(p, vc.mk_pi(d, direct, false)));
    assert!(std::ptr::eq(q, vc.mk_pi(d, typed, false)));
    assert!(!std::ptr::eq(p, q));
    assert!(!vc.def_eq(p, q).unwrap());
}
