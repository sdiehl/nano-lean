//! Stores layered on a base: repeats are shared, new declarations follow, and dropping a layer
//! forgets what it declared.

#![allow(clippy::unwrap_used, clippy::panic)]

use nano_lean::term::{arena::Arena, intern::Store};
use nano_lean::{checker, import};

const BASE: &[u8] = include_bytes!("fixtures/bytes-literal.ndjson");
const BLEAN: &[u8] = include_bytes!("fixtures/blean/bytes-literal.blean");

/// `x : Box := b`, or with `value` the constructor itself, which does not have type `Box`. The
/// base interned `x` as a binder name, so the layer declares it in a node the base owns.
fn child(value: u32) -> Vec<u8> {
    let mut v = BASE.to_vec();
    v.extend_from_slice(
        format!(
            r#"{{"const":{{"name":9,"us":[]}},"ie":25}}
{{"def":{{"all":[5],"hints":"abbrev","levelParams":[],"name":5,"safety":"safe","type":21,"value":{value}}}}}
"#
        )
        .as_bytes(),
    );
    v
}

fn own(store: &Store<'_>) -> Vec<(String, bool)> {
    (store.own..store.declars.len() as u32)
        .map(|i| {
            let ok = checker::check_declaration(store, &mut Arena::new(), i, Default::default());
            (store.declars[i as usize].name().to_string(), ok.is_ok())
        })
        .collect()
}

#[test]
fn layers_share_the_base_and_forget_on_drop() {
    let arena = Arena::new();
    let mut base = import::import_bytes(&arena, BASE).unwrap();
    let n = base.declars.len();
    {
        let layer = Arena::new();
        let s = import::extend(&layer, &mut base, &child(25)).unwrap();
        assert_eq!((s.own as usize, s.declars.len()), (n, n + 1));
        assert_eq!(own(&s), [("x".into(), true)]);
    }
    let layer = Arena::new();
    let s = import::extend(&layer, &mut base, &child(22)).unwrap();
    assert_eq!(own(&s), [("x".into(), false)]);
}

#[test]
fn a_repeated_base_in_either_format_adds_nothing() {
    let arena = Arena::new();
    let mut base = import::import_bytes(&arena, BASE).unwrap();
    for bytes in [BASE, BLEAN] {
        let layer = Arena::new();
        let s = import::extend(&layer, &mut base, bytes).unwrap();
        assert_eq!(s.own as usize, s.declars.len());
    }
}

#[test]
fn a_changed_base_declaration_is_rejected() {
    let arena = Arena::new();
    let mut base = import::import_bytes(&arena, BASE).unwrap();
    let changed = String::from_utf8(BASE.to_vec())
        .unwrap()
        .replace(r#""type":21,"value":24"#, r#""type":21,"value":22"#);
    let layer = Arena::new();
    let e = import::extend(&layer, &mut base, changed.as_bytes())
        .err()
        .unwrap();
    assert!(e.to_string().contains("duplicate declaration b"), "{e}");
}
