use super::FxHashSet;
use super::ptr::{BigUintPtr, ExprPtr, LevelPtr, LevelsPtr, NamePtr, StringPtr};

pub const VAR_HASH: u64 = 281;
pub const SORT_HASH: u64 = 563;
pub const CONST_HASH: u64 = 1129;
pub const PROJ_HASH: u64 = 17;
pub const LAM_HASH: u64 = 431;
pub const LET_HASH: u64 = 241;
pub const PI_HASH: u64 = 719;
pub const APP_HASH: u64 = 233;
pub const STR_HASH: u64 = 1493;
pub const BYTES_HASH: u64 = 1637;
pub const NAT_HASH: u64 = 1583;
pub const LOCAL_HASH: u64 = 1201;

/// Nodes `ExprPtr::same` compares before it starts remembering equal pairs.
const SAME_PLAIN: u32 = 4096;

/// Hash-consed, so structural equality is pointer equality of children.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Expr<'a> {
    Var {
        idx: u32,
        hash: u64,
    },
    Sort {
        level: LevelPtr<'a>,
        hash: u64,
    },
    Const {
        name: NamePtr<'a>,
        levels: LevelsPtr<'a>,
        hash: u64,
    },
    App {
        fun: ExprPtr<'a>,
        arg: ExprPtr<'a>,
        hash: u64,
        sup: u32,
    },
    Lam {
        ty: ExprPtr<'a>,
        body: ExprPtr<'a>,
        hash: u64,
        sup: u32,
    },
    Pi {
        ty: ExprPtr<'a>,
        body: ExprPtr<'a>,
        hash: u64,
        sup: u32,
    },
    Let {
        data: &'a LetData<'a>,
        hash: u64,
        sup: u32,
    },
    Proj {
        name: NamePtr<'a>,
        idx: u16,
        e: ExprPtr<'a>,
        hash: u64,
        sup: u32,
    },
    NatLit {
        n: BigUintPtr<'a>,
        hash: u64,
    },
    StrLit {
        s: StringPtr<'a>,
        hash: u64,
    },
    /// The bytes as lowercase hexadecimal text, the form exports carry.
    BytesLit {
        s: StringPtr<'a>,
        hash: u64,
    },
    Local {
        id: u32,
        ty: ExprPtr<'a>,
        hash: u64,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LetData<'a> {
    pub ty: ExprPtr<'a>,
    pub val: ExprPtr<'a>,
    pub body: ExprPtr<'a>,
    pub nondep: bool,
}

impl Expr<'_> {
    #[inline]
    pub fn get_hash(&self) -> u64 {
        match self {
            Expr::Var { hash, .. }
            | Expr::Sort { hash, .. }
            | Expr::Const { hash, .. }
            | Expr::App { hash, .. }
            | Expr::Lam { hash, .. }
            | Expr::Pi { hash, .. }
            | Expr::Let { hash, .. }
            | Expr::Proj { hash, .. }
            | Expr::NatLit { hash, .. }
            | Expr::StrLit { hash, .. }
            | Expr::BytesLit { hash, .. }
            | Expr::Local { hash, .. } => *hash,
        }
    }
}

impl<'a> ExprPtr<'a> {
    pub fn is_lambda(self) -> bool {
        matches!(*self, Expr::Lam { .. })
    }

    pub fn is_pi(self) -> bool {
        matches!(*self, Expr::Pi { .. })
    }

    pub fn const_name(self) -> Option<NamePtr<'a>> {
        match *self {
            Expr::Const { name, .. } => Some(name),
            _ => None,
        }
    }

    pub fn head(mut self) -> ExprPtr<'a> {
        while let Expr::App { fun, .. } = *self {
            self = fun;
        }
        self
    }

    pub fn num_args(mut self) -> usize {
        let mut n = 0;
        while let Expr::App { fun, .. } = *self {
            self = fun;
            n += 1;
        }
        n
    }

    /// Structural equality across interning tables, for terms a checker built against imported ones.
    pub fn same(self, o: ExprPtr<'a>) -> bool {
        let mut plain = SAME_PLAIN;
        self.same_in(o, &mut plain, &mut FxHashSet::default())
    }

    /// Two copies of a shared term are a tree to this walk, so past `SAME_PLAIN` nodes it
    /// remembers the pairs it found equal.
    fn same_in(
        self,
        o: ExprPtr<'a>,
        plain: &mut u32,
        seen: &mut FxHashSet<(ExprPtr<'a>, ExprPtr<'a>)>,
    ) -> bool {
        if self == o {
            return true;
        }
        if *plain > 0 {
            *plain -= 1;
        } else if seen.contains(&(self, o)) {
            return true;
        }
        let r = match (*self, *o) {
            (Expr::Var { idx: i, .. }, Expr::Var { idx: j, .. }) => return i == j,
            (Expr::Sort { level: l, .. }, Expr::Sort { level: m, .. }) => return l == m,
            (
                Expr::Const {
                    name: n, levels: l, ..
                },
                Expr::Const {
                    name: m, levels: k, ..
                },
            ) => return n == m && l == k,
            (Expr::App { fun: f, arg: a, .. }, Expr::App { fun: g, arg: b, .. }) => {
                f.same_in(g, plain, seen) && a.same_in(b, plain, seen)
            }
            (Expr::Lam { ty: a, body: b, .. }, Expr::Lam { ty: c, body: d, .. })
            | (Expr::Pi { ty: a, body: b, .. }, Expr::Pi { ty: c, body: d, .. }) => {
                a.same_in(c, plain, seen) && b.same_in(d, plain, seen)
            }
            (Expr::Let { data: a, .. }, Expr::Let { data: b, .. }) => {
                a.nondep == b.nondep
                    && a.ty.same_in(b.ty, plain, seen)
                    && a.val.same_in(b.val, plain, seen)
                    && a.body.same_in(b.body, plain, seen)
            }
            (
                Expr::Proj {
                    name: n,
                    idx: i,
                    e: a,
                    ..
                },
                Expr::Proj {
                    name: m,
                    idx: j,
                    e: b,
                    ..
                },
            ) => n == m && i == j && a.same_in(b, plain, seen),
            (Expr::NatLit { n: a, .. }, Expr::NatLit { n: b, .. }) => return a == b || *a == *b,
            (Expr::StrLit { s: a, .. }, Expr::StrLit { s: b, .. })
            | (Expr::BytesLit { s: a, .. }, Expr::BytesLit { s: b, .. }) => return a == b,
            _ => return false,
        };
        if r && *plain == 0 {
            seen.insert((self, o));
        }
        r
    }
}

const _: () = assert!(std::mem::size_of::<Expr<'_>>() == 32);

/// Loose bound variables below 32 as a bitmask, or `WIDE` when unknown.
pub const WIDE: u32 = u32::MAX;
const SUP_BITS: u16 = u32::BITS as u16;

/// Variable indices stay below this, so counts and binder offsets never wrap a `u32`.
pub const VAR_LIMIT: u32 = 1 << 31;

impl ExprPtr<'_> {
    #[inline]
    pub fn sup(self) -> u32 {
        let n = self.nlb();
        if n == 0 {
            return 0;
        }
        if n > SUP_BITS {
            return WIDE;
        }
        match *self {
            Expr::Var { idx, .. } => 1 << idx,
            Expr::App { sup, .. }
            | Expr::Lam { sup, .. }
            | Expr::Pi { sup, .. }
            | Expr::Let { sup, .. }
            | Expr::Proj { sup, .. } => sup,
            _ => WIDE,
        }
    }

    /// The loose bound variable count, which the pointer holds only below `NLB_MASK`.
    #[inline]
    pub fn loose(self) -> u32 {
        match self.nlb() {
            NLB_MASK => self.deep(),
            n => u32::from(n),
        }
    }

    /// Whether every loose bound variable is below `k`.
    #[inline]
    pub fn within(self, k: u32) -> bool {
        let n = self.nlb();
        u32::from(n) <= k && (n != NLB_MASK || self.deep() <= k)
    }

    /// A node whose pointer count is `NLB_MASK` has a `WIDE` mask, so its `sup` field holds the
    /// count instead.
    #[cold]
    #[inline(never)]
    fn deep(self) -> u32 {
        match *self {
            Expr::Var { idx, .. } => idx + 1,
            Expr::App { sup, .. }
            | Expr::Lam { sup, .. }
            | Expr::Pi { sup, .. }
            | Expr::Let { sup, .. }
            | Expr::Proj { sup, .. } => sup,
            _ => 0,
        }
    }
}

#[inline]
fn sup_join(parts: &[u32], nlb: u16, loose: impl FnOnce() -> u32) -> u32 {
    if nlb > SUP_BITS {
        if nlb == NLB_MASK { loose() } else { WIDE }
    } else if parts.contains(&WIDE) {
        WIDE
    } else {
        parts.iter().fold(0, |a, &b| a | b)
    }
}

#[inline]
fn sup_under(body: ExprPtr<'_>) -> u32 {
    match body.sup() {
        WIDE => WIDE,
        s => s >> 1,
    }
}

/// Pointer metadata: loose bound variable count in the low 15 bits, where `NLB_MASK` stands for
/// itself and everything past it, has-locals on top.
pub type Meta = u16;
pub const HAS_LOCAL: Meta = 1 << 15;
pub const NLB_MASK: Meta = HAS_LOCAL - 1;

#[inline]
fn pack(n: u32) -> Meta {
    n.min(u32::from(NLB_MASK)) as Meta
}

#[inline]
fn join(a: ExprPtr<'_>, b: ExprPtr<'_>) -> Meta {
    a.nlb().max(b.nlb()) | ((a.meta() | b.meta()) & HAS_LOCAL)
}

/// What a binder's body counts for outside the binder.
#[inline]
fn outer(body: ExprPtr<'_>) -> Meta {
    match body.nlb() {
        NLB_MASK => pack(body.deep() - 1),
        n => n.saturating_sub(1),
    }
}

#[inline]
fn under(ty: ExprPtr<'_>, body: ExprPtr<'_>) -> Meta {
    ty.nlb().max(outer(body)) | ((ty.meta() | body.meta()) & HAS_LOCAL)
}

pub mod mk {
    use super::{
        APP_HASH, BYTES_HASH, BigUintPtr, CONST_HASH, Expr, ExprPtr, HAS_LOCAL, LAM_HASH, LET_HASH,
        LOCAL_HASH, LetData, LevelPtr, LevelsPtr, Meta, NAT_HASH, NLB_MASK, NamePtr, PI_HASH,
        PROJ_HASH, SORT_HASH, STR_HASH, StringPtr, VAR_HASH, VAR_LIMIT, join, outer, pack,
        sup_join, sup_under, under,
    };
    use crate::hash64;

    pub fn var<'a>(idx: u32) -> (Expr<'a>, Meta) {
        debug_assert!(idx < VAR_LIMIT);
        (
            Expr::Var {
                idx,
                hash: hash64!(VAR_HASH, idx),
            },
            pack(idx + 1),
        )
    }

    pub fn sort(level: LevelPtr<'_>) -> (Expr<'_>, Meta) {
        (
            Expr::Sort {
                level,
                hash: hash64!(SORT_HASH, level),
            },
            0,
        )
    }

    pub fn konst<'a>(name: NamePtr<'a>, levels: LevelsPtr<'a>) -> (Expr<'a>, Meta) {
        (
            Expr::Const {
                name,
                levels,
                hash: hash64!(CONST_HASH, name, levels),
            },
            0,
        )
    }

    #[inline(always)]
    pub fn app<'a>(fun: ExprPtr<'a>, arg: ExprPtr<'a>) -> (Expr<'a>, Meta) {
        (
            Expr::App {
                fun,
                arg,
                hash: hash64!(APP_HASH, fun, arg),
                sup: sup_join(&[fun.sup(), arg.sup()], join(fun, arg) & NLB_MASK, || {
                    fun.loose().max(arg.loose())
                }),
            },
            join(fun, arg),
        )
    }

    pub fn lam<'a>(ty: ExprPtr<'a>, body: ExprPtr<'a>) -> (Expr<'a>, Meta) {
        (
            Expr::Lam {
                ty,
                body,
                hash: hash64!(LAM_HASH, ty, body),
                sup: sup_join(
                    &[ty.sup(), sup_under(body)],
                    under(ty, body) & NLB_MASK,
                    || ty.loose().max(body.loose().saturating_sub(1)),
                ),
            },
            under(ty, body),
        )
    }

    pub fn pi<'a>(ty: ExprPtr<'a>, body: ExprPtr<'a>) -> (Expr<'a>, Meta) {
        (
            Expr::Pi {
                ty,
                body,
                hash: hash64!(PI_HASH, ty, body),
                sup: sup_join(
                    &[ty.sup(), sup_under(body)],
                    under(ty, body) & NLB_MASK,
                    || ty.loose().max(body.loose().saturating_sub(1)),
                ),
            },
            under(ty, body),
        )
    }

    pub fn let_(d: LetData<'_>) -> (u64, u32, Meta) {
        let hash = hash64!(LET_HASH, d.ty, d.val, d.body, d.nondep);
        let nlb = d.ty.nlb().max(d.val.nlb()).max(outer(d.body));
        (
            hash,
            sup_join(&[d.ty.sup(), d.val.sup(), sup_under(d.body)], nlb, || {
                d.ty.loose()
                    .max(d.val.loose())
                    .max(d.body.loose().saturating_sub(1))
            }),
            nlb | ((d.ty.meta() | d.val.meta() | d.body.meta()) & HAS_LOCAL),
        )
    }

    pub fn proj<'a>(name: NamePtr<'a>, idx: u16, e: ExprPtr<'a>) -> (Expr<'a>, Meta) {
        (
            Expr::Proj {
                name,
                idx,
                e,
                hash: hash64!(PROJ_HASH, name, idx, e),
                sup: if e.nlb() == NLB_MASK {
                    e.loose()
                } else {
                    e.sup()
                },
            },
            e.meta(),
        )
    }

    pub fn nat(n: BigUintPtr<'_>) -> (Expr<'_>, Meta) {
        (
            Expr::NatLit {
                n,
                hash: hash64!(NAT_HASH, n),
            },
            0,
        )
    }

    pub fn str(s: StringPtr<'_>) -> (Expr<'_>, Meta) {
        (
            Expr::StrLit {
                s,
                hash: hash64!(STR_HASH, s),
            },
            0,
        )
    }

    pub fn bytes(s: StringPtr<'_>) -> (Expr<'_>, Meta) {
        (
            Expr::BytesLit {
                s,
                hash: hash64!(BYTES_HASH, s),
            },
            0,
        )
    }

    pub fn local(id: u32, ty: ExprPtr<'_>) -> (Expr<'_>, Meta) {
        (
            Expr::Local {
                id,
                ty,
                hash: hash64!(LOCAL_HASH, id),
            },
            HAS_LOCAL,
        )
    }
}
