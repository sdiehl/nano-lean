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
        let id = vc.id;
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
    let ft = vc.eval(Env::EMPTY, vc.id, pi).unwrap();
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
    let id = vc.id;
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
