//! Native arithmetic is sound only when the definition behind each name is the function
//! computed. A structurally recursive primitive must satisfy its defining equations on
//! variables to keep its tag. The others recurse on fuel or well-foundedness and do not reduce
//! on variables, so they are only sampled on literals and must compute every answer. The
//! `ByteArray` readers must satisfy their equations on lists, and on every byte.

use super::Vc;
use super::value::{Head, K, V};
use crate::checker::{Limits, env::Decls};
use crate::term::arena::Arena;
use crate::term::intern::Store;
use crate::term::name::NatRed;
use crate::term::outcome::{R, reject};
use crate::term::ptr::NamePtr;
use num_bigint::BigUint;

const STEPS: u64 = 1 << 16;

#[derive(Clone, Copy)]
enum G {
    Me,
    Succ,
    Pred,
    Add,
    Mul,
    Div,
}

#[derive(Clone, Copy)]
enum T {
    A,
    B,
    Zero,
    Two,
    Bool(bool),
    Ap(G, &'static [T]),
}

type Law = (T, T);
type Sample = (u64, u64, u64);

const fn me(x: &'static [T]) -> T {
    T::Ap(G::Me, x)
}

const SA: T = T::Ap(G::Succ, &[T::A]);
const SB: T = T::Ap(G::Succ, &[T::B]);
const AB: T = me(&[T::A, T::B]);
const BASE: Law = (me(&[T::A, T::Zero]), T::A);

const ADD: &[Law] = &[BASE, (me(&[T::A, SB]), T::Ap(G::Succ, &[AB]))];
const SUB: &[Law] = &[
    (T::Ap(G::Pred, &[T::Zero]), T::Zero),
    (T::Ap(G::Pred, &[SA]), T::A),
    BASE,
    (me(&[T::A, SB]), T::Ap(G::Pred, &[AB])),
];
const MUL: &[Law] = &[
    (me(&[T::A, T::Zero]), T::Zero),
    (me(&[T::A, SB]), T::Ap(G::Add, &[AB, T::A])),
];
const POW: &[Law] = &[
    (me(&[T::A, T::Zero]), T::Ap(G::Succ, &[T::Zero])),
    (me(&[T::A, SB]), T::Ap(G::Mul, &[AB, T::A])),
];
const BEQ: &[Law] = &[
    (me(&[T::Zero, T::Zero]), T::Bool(true)),
    (me(&[T::Zero, SB]), T::Bool(false)),
    (me(&[SA, T::Zero]), T::Bool(false)),
    (me(&[SA, SB]), AB),
];
const BLE: &[Law] = &[
    (me(&[T::Zero, T::Zero]), T::Bool(true)),
    (me(&[T::Zero, SB]), T::Bool(true)),
    (me(&[SA, T::Zero]), T::Bool(false)),
    (me(&[SA, SB]), AB),
];
const SHL: &[Law] = &[
    BASE,
    (me(&[T::A, SB]), me(&[T::Ap(G::Mul, &[T::Two, T::A]), T::B])),
];
const SHR: &[Law] = &[BASE, (me(&[T::A, SB]), T::Ap(G::Div, &[AB, T::Two]))];

fn rules(op: NatRed) -> (&'static [Law], &'static [Sample]) {
    match op {
        NatRed::Add => (ADD, &[]),
        NatRed::Sub => (SUB, &[]),
        NatRed::Mul => (MUL, &[]),
        NatRed::Pow => (POW, &[]),
        NatRed::Beq => (BEQ, &[]),
        NatRed::Ble => (BLE, &[]),
        NatRed::Shl => (SHL, &[]),
        NatRed::Shr => (SHR, &[]),
        NatRed::Div => (&[], &[(7, 2, 3), (7, 0, 0), (0, 3, 0)]),
        NatRed::Mod => (&[], &[(7, 2, 1), (7, 0, 7), (6, 3, 0)]),
        NatRed::Gcd => (&[], &[(12, 8, 4), (0, 5, 5), (7, 5, 1)]),
        NatRed::Land => (&[], &[(6, 3, 2), (5, 3, 1)]),
        NatRed::Lor => (&[], &[(6, 3, 7), (4, 1, 5)]),
        NatRed::Xor => (&[], &[(6, 3, 5), (5, 5, 0)]),
        NatRed::Succ | NatRed::Size | NatRed::Get => (&[], &[]),
    }
}

struct Laws<'v, 't, 'a: 't> {
    vc: &'v mut Vc<'t, 'a>,
    me: NamePtr<'t>,
    vars: [V<'t>; 2],
}

struct Bytes<'t> {
    u8: V<'t>,
    of_nat: V<'t>,
    pack: V<'t>,
    array: V<'t>,
    nil: V<'t>,
    cons: V<'t>,
}

impl<'t> Bytes<'t> {
    fn new(vc: &mut Vc<'t, '_>) -> R<Self> {
        let n = vc.names;
        let u8 = vc.konst0(n.uint8)?;
        Ok(Self {
            u8,
            of_nat: vc.konst0(n.uint8_of_nat)?,
            pack: vc.konst0(n.byte_array_mk)?,
            array: at_bytes(vc, n.array_mk, u8)?,
            nil: at_bytes(vc, n.list_nil, u8)?,
            cons: at_bytes(vc, n.list_cons, u8)?,
        })
    }
}

/// `n.{0} UInt8`
fn at_bytes<'t>(vc: &mut Vc<'t, '_>, n: Option<NamePtr<'t>>, u8: V<'t>) -> R<V<'t>> {
    let Some(n) = n else {
        reject!(vc, "missing builtin constant")
    };
    let z = vc.ctx.zero();
    let l0 = vc.ctx.levels(&[z]);
    let f = vc.mk(K::Neu(Head::Const(n, l0), &[]), false);
    vc.apply(f, &[u8])
}

impl<'t> Laws<'_, 't, '_> {
    /// `me ⟨⟨list⟩⟩ index`
    fn read(&mut self, b: &Bytes<'t>, list: V<'t>, index: Option<V<'t>>) -> R<V<'t>> {
        let data = self.vc.apply(b.array, &[list])?;
        let bytes = self.vc.apply(b.pack, &[data])?;
        let f = self.vc.konst0(Some(self.me))?;
        let args: Vec<_> = [Some(bytes), index].into_iter().flatten().collect();
        self.vc.apply(f, &args)
    }

    /// Induction on the list a literal stands for: empty, then one more byte.
    fn reads_bytes(&mut self, op: NatRed) -> R<bool> {
        let b = Bytes::new(self.vc)?;
        let list = at_bytes(self.vc, self.vc.names.list, b.u8)?;
        let (x, xs) = (self.vc.fresh_local(b.u8), self.vc.fresh_local(list));
        let more = self.vc.apply(b.cons, &[x, xs])?;
        let i = (op == NatRed::Get).then_some(self.vars[0]);
        let next = i.map(|_| self.term(SA)).transpose()?;

        let zero = self.term(T::Zero)?;
        let empty = self.read(&b, b.nil, i)?;
        if !self.vc.def_eq(empty, zero)? {
            return Ok(false);
        }
        let l = self.read(&b, more, next)?;
        let mut r = self.read(&b, xs, i)?;
        if op == NatRed::Size {
            let succ = self.vc.konst0(self.vc.names.nat_succ)?;
            r = self.vc.apply(succ, &[r])?;
        }
        if !self.vc.def_eq(l, r)? {
            return Ok(false);
        }
        if op == NatRed::Size {
            return Ok(true);
        }
        for k in 0..=u8::MAX {
            let k = self.vc.nat(BigUint::from(k));
            let x = self.vc.apply(b.of_nat, &[k])?;
            let list = self.vc.apply(b.cons, &[x, xs])?;
            let l = self.read(&b, list, Some(zero))?;
            if !self.vc.def_eq(l, k)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A law that mentions another primitive holds only once that one kept its tag.
    fn head(&self, g: G) -> Option<NamePtr<'t>> {
        let n = &self.vc.names;
        let kept = |p: Option<NamePtr<'t>>| p.filter(|p| p.nat_red().is_some());
        match g {
            G::Me => Some(self.me),
            G::Succ => n.nat_succ,
            G::Pred => n.nat_pred,
            G::Add => kept(n.nat_add),
            G::Mul => kept(n.nat_mul),
            G::Div => kept(n.nat_div),
        }
    }

    fn term(&mut self, t: T) -> R<V<'t>> {
        let n = self.vc.names;
        match t {
            T::A => Ok(self.vars[0]),
            T::B => Ok(self.vars[1]),
            T::Zero => self.vc.konst0(n.nat_zero),
            T::Two => Ok(self.vc.nat(BigUint::from(2u8))),
            T::Bool(true) => self.vc.konst0(n.bool_true),
            T::Bool(false) => self.vc.konst0(n.bool_false),
            T::Ap(g, args) => {
                let f = self.vc.konst0(self.head(g))?;
                let args = args.iter().map(|&a| self.term(a)).collect::<R<Vec<_>>>()?;
                self.vc.apply(f, &args)
            }
        }
    }

    fn law(&mut self, (l, r): Law) -> R<bool> {
        let (l, r) = (self.term(l)?, self.term(r)?);
        self.vc.def_eq(l, r)
    }

    fn computes(&mut self, (x, y, expect): Sample) -> R<bool> {
        let f = self.vc.konst0(Some(self.me))?;
        let args = [x, y].map(|k| self.vc.nat(BigUint::from(k)));
        let got = self.vc.apply(f, &args)?;
        let got = self.vc.nat_val(got)?;
        Ok(got.is_some_and(|g| *g == BigUint::from(expect)))
    }
}

fn holds<'a>(store: &'a Store<'a>, me: NamePtr<'a>, op: NatRed) -> R<bool> {
    let arena = Arena::new();
    let limits = Limits {
        steps: STEPS,
        ..Limits::default()
    };
    let mut vc = Vc::new(store, &arena, limits);
    let bytes = matches!(op, NatRed::Size | NatRed::Get);
    // A literal's bytes are built with `UInt8.ofNat`, which may be declared after its reader.
    let of_nat = vc.names.uint8_of_nat.filter(|_| bytes);
    let last = me.decl_idx().max(of_nat.and_then(|n| n.decl_idx()));
    vc.limit = last.map_or(0, |i| i + 1);
    let nat = vc.konst0(vc.names.nat)?;
    let vars = [vc.fresh_local(nat), vc.fresh_local(nat)];
    let mut laws = Laws {
        vc: &mut vc,
        me,
        vars,
    };
    if bytes {
        return laws.reads_bytes(op);
    }
    let (eqs, samples) = rules(op);
    for &eq in eqs {
        if !laws.law(eq)? {
            return Ok(false);
        }
    }
    for &s in samples {
        if !laws.computes(s)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// One character of every UTF-8 length.
const UTF8: &str = "a\u{e9}\u{20ac}\u{1f600}";

/// A literal of a `String` over bytes claims that its bytes are valid UTF-8, which only
/// `String.ofList` shows, so that must encode characters as the literal does.
pub fn encodes_strings<'a>(store: &'a Store<'a>) -> bool {
    let arena = Arena::new();
    let limits = Limits {
        steps: STEPS,
        ..Limits::default()
    };
    let mut vc = Vc::new(store, &arena, limits);
    vc.limit = store.declars.len() as u32;
    let n = vc.names;
    let declared = n.string_of_list.is_some_and(|f| f.decl_idx().is_some());
    let Some(string) = n.string.filter(|_| declared && vc.string_over_bytes()) else {
        return true;
    };
    let mut same = |s| {
        let made = vc.str_to_ctor(s)?;
        let made = vc.proj(string, 0, made);
        let bytes = vc.utf8_lit(s);
        vc.def_eq(made, bytes)
    };
    ["", UTF8].into_iter().all(|s| same(s).unwrap_or(false))
}

/// Clears the native reduction tag of every declared primitive whose definition is not the
/// function computed, and returns those. A later primitive's laws rely on the earlier ones.
pub fn distrust<'a>(store: &'a Store<'a>) -> Vec<NamePtr<'a>> {
    let n = &store.names;
    let prims = [
        (n.nat_add, NatRed::Add),
        (n.nat_sub, NatRed::Sub),
        (n.nat_mul, NatRed::Mul),
        (n.nat_pow, NatRed::Pow),
        (n.nat_beq, NatRed::Beq),
        (n.nat_ble, NatRed::Ble),
        (n.nat_div, NatRed::Div),
        (n.nat_mod, NatRed::Mod),
        (n.nat_gcd, NatRed::Gcd),
        (n.nat_land, NatRed::Land),
        (n.nat_lor, NatRed::Lor),
        (n.nat_xor, NatRed::Xor),
        (n.nat_shl, NatRed::Shl),
        (n.nat_shr, NatRed::Shr),
        (n.byte_array_size, NatRed::Size),
        (n.byte_array_get, NatRed::Get),
    ];
    let declared = |&(p, op): &(Option<NamePtr<'a>>, NatRed)| {
        p.filter(|p| p.decl_idx().is_some()).map(|p| (p, op))
    };
    let mut prims: Vec<_> = prims.iter().filter_map(declared).collect();
    for (p, _) in &prims {
        p.clear_nat_red();
    }
    prims.retain(|&(p, op)| {
        let ok = holds(store, p, op).unwrap_or(false);
        if ok {
            p.set_nat_red(op);
        }
        !ok
    });
    prims.into_iter().map(|(p, _)| p).collect()
}
