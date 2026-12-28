use rustc_hash::FxHashMap;

use crate::term::decl::Declar;
use crate::term::expr::Expr;
use crate::term::intern::Store;
use crate::term::ptr::ExprPtr;

/// Makes every definition or theorem whose value names itself or something later opaque. Its own
/// check still rejects it, and declarations after it cannot unfold it forever.
pub fn seal(store: &mut Store<'_>) {
    let mut last = FxHashMap::default();
    for i in 0..store.declars.len() {
        let d = store.declars[i];
        if let Some((v, _)) = d.unfoldable()
            && reach(v, &mut last) > i as u32
        {
            store.declars[i] = Declar::Opaque(*d.info(), v);
        }
    }
}

/// One past the last declaration `e` names, or `u32::MAX` if one is missing.
fn reach<'a>(e: ExprPtr<'a>, last: &mut FxHashMap<ExprPtr<'a>, u32>) -> u32 {
    let mut todo = vec![(e, false)];
    while let Some((e, ready)) = todo.pop() {
        if !ready && last.contains_key(&e) {
            continue;
        }
        let (own, kids) = match *e {
            Expr::Const { name, .. } => (name.decl_idx().map_or(u32::MAX, |i| i + 1), [None; 3]),
            Expr::App { fun, arg, .. } => (0, [Some(fun), Some(arg), None]),
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => {
                (0, [Some(ty), Some(body), None])
            }
            Expr::Let { data, .. } => (0, [Some(data.ty), Some(data.val), Some(data.body)]),
            Expr::Proj { e, .. } => (0, [Some(e), None, None]),
            _ => (0, [None; 3]),
        };
        let kids = kids.into_iter().flatten();
        if ready {
            let r = kids.map(|k| last[&k]).fold(own, u32::max);
            last.insert(e, r);
        } else {
            todo.push((e, true));
            todo.extend(kids.map(|k| (k, false)));
        }
    }
    last[&e]
}
