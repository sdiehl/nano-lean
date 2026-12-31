//! The checkers reduce `Nat`, `String` and `ByteArray` primitives by name, as Lean's kernel does, so the
//! declarations behind those names must have the types the reductions assume, and the literal types
//! must be the inductives a literal stands for. The bodies of the `Nat` operations and `ByteArray`
//! readers, and how `String.ofList` encodes, are verified before checking starts.

use crate::error::{Result, invalid};
use crate::term::decl::Declar;
use crate::term::expr::Expr;
use crate::term::intern::{Names, Store};
use crate::term::level::Level;
use crate::term::ptr::{ExprPtr, LevelPtr, NamePtr};

#[derive(Clone, Copy)]
enum L {
    Zero,
    U,
}

enum P {
    Sort(L),
    Var(u32),
    Nat,
    Bool,
    Char,
    Str,
    Bytes,
    U8,
    List(L, Box<P>),
    Array(L, Box<P>),
    Pi(Box<P>, Box<P>),
}

fn arrow(a: P, b: P) -> P {
    P::Pi(Box::new(a), Box::new(b))
}

fn array(l: L, a: P) -> P {
    P::Array(l, Box::new(a))
}

fn list(l: L, a: P) -> P {
    P::List(l, Box::new(a))
}

struct Cx<'a> {
    names: &'a Names<'a>,
    zero: LevelPtr<'a>,
    u: Option<LevelPtr<'a>>,
}

impl<'a> Cx<'a> {
    fn level(&self, l: L) -> Option<LevelPtr<'a>> {
        match l {
            L::Zero => Some(self.zero),
            L::U => self.u,
        }
    }

    fn konst(&self, e: ExprPtr<'a>, n: Option<NamePtr<'a>>, l: Option<L>) -> bool {
        match *e {
            Expr::Const { name, levels, .. } if Some(name) == n => match l {
                None => levels.is_empty(),
                Some(l) => levels.len() == 1 && Some(levels[0]) == self.level(l),
            },
            _ => false,
        }
    }

    fn fits(&self, e: ExprPtr<'a>, p: &P) -> bool {
        match p {
            P::Sort(l) => matches!(*e, Expr::Sort { level, .. }
                if matches!(*level, Level::Succ(x, _) if Some(x) == self.level(*l))),
            P::Var(i) => matches!(*e, Expr::Var { idx, .. } if idx == *i),
            P::Nat => self.konst(e, self.names.nat, None),
            P::Bool => self.konst(e, self.names.bool, None),
            P::Char => self.konst(e, self.names.char, None),
            P::Str => self.konst(e, self.names.string, None),
            P::Bytes => self.konst(e, self.names.byte_array, None),
            P::U8 => self.konst(e, self.names.uint8, None),
            P::List(l, a) => matches!(*e, Expr::App { fun, arg, .. }
                if self.konst(fun, self.names.list, Some(*l)) && self.fits(arg, a)),
            P::Array(l, a) => matches!(*e, Expr::App { fun, arg, .. }
                if self.konst(fun, self.names.array, Some(*l)) && self.fits(arg, a)),
            P::Pi(a, b) => matches!(*e, Expr::Pi { ty, body, .. }
                if self.fits(ty, a) && self.fits(body, b)),
        }
    }
}

type Ctors<'a> = (NamePtr<'a>, &'a [NamePtr<'a>]);

fn constructors<'a>(
    store: &Store<'a>,
    name: Option<NamePtr<'a>>,
    params: u16,
) -> Option<Ctors<'a>> {
    let name = name?;
    let ctors: &[_] = match &store.declars[name.decl_idx()? as usize] {
        Declar::Ind(ind) if ind.num_params == params && ind.num_indices == 0 => ind.ctors,
        _ => &[],
    };
    Some((name, ctors))
}

fn is_axiom(store: &Store<'_>, name: NamePtr<'_>) -> bool {
    let decl = name.decl_idx().map(|i| &store.declars[i as usize]);
    matches!(decl, Some(Declar::Axiom(_)))
}

/// `List Char -> String`, or `ByteArray` and then a proof that `String.ofList` must supply.
fn makes_string(store: &Store<'_>, ctor: NamePtr<'_>) -> bool {
    let Some(Declar::Ctor(c)) = ctor.decl_idx().map(|i| &store.declars[i as usize]) else {
        return false;
    };
    let cx = Cx {
        names: &store.names,
        zero: store.zero,
        u: None,
    };
    let over_bytes = matches!(*c.info.ty, Expr::Pi { ty, .. } if cx.fits(ty, &P::Bytes));
    over_bytes || cx.fits(c.info.ty, &arrow(list(L::Zero, P::Char), P::Str))
}

/// A literal is typed by name alone, so its type must be the inductive whose constructors the
/// literal reductions produce. An axiom in place of a container is the export's own assumption.
fn inductives(store: &Store<'_>) -> Result<()> {
    let n = &store.names;
    let reserved = |name: NamePtr<'_>| invalid(format!("reserved primitive name {name}"));
    let enumerated: [(_, _, _, &[_]); 5] = [
        (n.nat, 0, false, &[n.nat_zero, n.nat_succ]),
        (n.bool, 0, false, &[n.bool_false, n.bool_true]),
        (n.list, 1, true, &[n.list_nil, n.list_cons]),
        (n.array, 1, true, &[n.array_mk]),
        (n.byte_array, 0, true, &[n.byte_array_mk]),
    ];
    for (name, params, assumable, expected) in enumerated {
        let Some((name, ctors)) = constructors(store, name, params) else {
            continue;
        };
        if assumable && is_axiom(store, name) {
            continue;
        }
        if !ctors.iter().copied().map(Some).eq(expected.iter().copied()) {
            return Err(reserved(name));
        }
    }
    match constructors(store, n.string, 0) {
        Some((_, [ctor])) if makes_string(store, *ctor) => Ok(()),
        Some((name, _)) => Err(reserved(name)),
        None => Ok(()),
    }
}

pub(super) fn check(store: &Store<'_>) -> Result<()> {
    inductives(store)?;
    use L::{U, Zero};
    use P::{Bool, Bytes, Char, Nat, Sort, Str, U8, Var};
    let n = &store.names;
    let binary = || arrow(Nat, arrow(Nat, Nat));
    let table = [
        (n.nat, 0, Sort(Zero)),
        (n.nat_zero, 0, Nat),
        (n.nat_succ, 0, arrow(Nat, Nat)),
        (n.nat_add, 0, binary()),
        (n.nat_sub, 0, binary()),
        (n.nat_mul, 0, binary()),
        (n.nat_pow, 0, binary()),
        (n.nat_mod, 0, binary()),
        (n.nat_div, 0, binary()),
        (n.nat_gcd, 0, binary()),
        (n.nat_land, 0, binary()),
        (n.nat_lor, 0, binary()),
        (n.nat_xor, 0, binary()),
        (n.nat_shl, 0, binary()),
        (n.nat_shr, 0, binary()),
        (n.nat_beq, 0, arrow(Nat, arrow(Nat, Bool))),
        (n.nat_ble, 0, arrow(Nat, arrow(Nat, Bool))),
        (n.bool, 0, Sort(Zero)),
        (n.bool_true, 0, Bool),
        (n.bool_false, 0, Bool),
        (n.char, 0, Sort(Zero)),
        (n.char_of_nat, 0, arrow(Nat, Char)),
        (n.string, 0, Sort(Zero)),
        (n.string_of_list, 0, arrow(list(Zero, Char), Str)),
        (n.list, 1, arrow(Sort(U), Sort(U))),
        (n.list_nil, 1, arrow(Sort(U), list(U, Var(0)))),
        (
            n.list_cons,
            1,
            arrow(
                Sort(U),
                arrow(Var(0), arrow(list(U, Var(1)), list(U, Var(2)))),
            ),
        ),
        (n.uint8, 0, Sort(Zero)),
        (n.uint8_of_nat, 0, arrow(Nat, U8)),
        (n.array, 1, arrow(Sort(U), Sort(U))),
        (
            n.array_mk,
            1,
            arrow(Sort(U), arrow(list(U, Var(0)), array(U, Var(1)))),
        ),
        (n.byte_array, 0, Sort(Zero)),
        (n.byte_array_mk, 0, arrow(array(Zero, U8), Bytes)),
        (n.byte_array_size, 0, arrow(Bytes, Nat)),
        (n.byte_array_get, 0, arrow(Bytes, arrow(Nat, Nat))),
    ];
    for (name, params, shape) in table {
        let Some(i) = name.and_then(|n| n.decl_idx()) else {
            continue;
        };
        let d = &store.declars[i as usize];
        let uparams = d.uparams();
        let cx = Cx {
            names: n,
            zero: store.zero,
            u: uparams.first().copied(),
        };
        if uparams.len() != params || !cx.fits(d.ty(), &shape) {
            return Err(invalid(format!("reserved primitive name {}", d.name())));
        }
    }
    Ok(())
}
