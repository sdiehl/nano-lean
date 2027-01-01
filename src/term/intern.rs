use super::FxHashMap;
use super::arena::Arena;
use super::decl::Declar;
use super::expr::{Expr, HAS_LOCAL, Meta, mk};
use super::level::Level;
use super::name::{NUM_HASH, Name, NameNode, NatRed, STR_HASH, StrNode};
use super::names::{
    ARRAY, ARRAY_MK, AUTO_PARAM, BOOL, BOOL_FALSE, BOOL_TRUE, BYTE_ARRAY, BYTE_ARRAY_GET,
    BYTE_ARRAY_MK, BYTE_ARRAY_SIZE, CHAR, CHAR_OF_NAT, EQ, LIST, LIST_CONS, LIST_NIL, NAT, NAT_ADD,
    NAT_BEQ, NAT_BLE, NAT_DIV, NAT_GCD, NAT_LAND, NAT_LOR, NAT_MOD, NAT_MUL, NAT_POW, NAT_PRED,
    NAT_SHL, NAT_SHR, NAT_SUB, NAT_SUCC, NAT_XOR, NAT_ZERO, OPT_PARAM, OUT_PARAM, QUOT, QUOT_IND,
    QUOT_LIFT, QUOT_MK, SEMI_OUT_PARAM, STRING, STRING_OF_LIST, UINT8, UINT8_OF_NAT,
};
use super::ptr::{BigUintPtr, ExprPtr, LevelPtr, LevelsPtr, NamePtr, StringPtr};
use crate::hash64;
use hashbrown::HashTable;
use num_bigint::BigUint;

pub trait Keyed {
    fn key_hash(&self) -> u64;
}

impl Keyed for NameNode<'_> {
    fn key_hash(&self) -> u64 {
        self.kind.get_hash()
    }
}

impl Keyed for Level<'_> {
    fn key_hash(&self) -> u64 {
        self.get_hash()
    }
}

impl Keyed for Expr<'_> {
    fn key_hash(&self) -> u64 {
        self.get_hash()
    }
}

impl Keyed for StrNode<'_> {
    fn key_hash(&self) -> u64 {
        self.hash
    }
}

impl Keyed for [LevelPtr<'_>] {
    fn key_hash(&self) -> u64 {
        hash64!(self)
    }
}

impl Keyed for BigUint {
    fn key_hash(&self) -> u64 {
        hash64!(self)
    }
}

/// A hash-consing table, over an optional base whose entries it finds without copying them.
pub struct Interner<'a, T: ?Sized> {
    own: HashTable<&'a T>,
    base: Option<&'a Interner<'a, T>>,
}

impl<'a, T: ?Sized + Keyed> Interner<'a, T> {
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    pub fn with_capacity(n: usize) -> Self {
        Self {
            own: HashTable::with_capacity(n),
            base: None,
        }
    }

    /// An empty table whose lookups fall back to `self`.
    pub fn layer(&'a self) -> Self {
        Self {
            own: HashTable::new(),
            base: Some(self),
        }
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.own.len()
    }

    pub fn reserve(&mut self, n: usize) {
        self.own.reserve(n, |r| r.key_hash());
    }

    #[inline]
    pub fn find(&self, hash: u64, mut eq: impl FnMut(&T) -> bool) -> Option<&'a T> {
        match self.own.find(hash, |r| eq(r)) {
            Some(r) => Some(r),
            None => self.base?.find(hash, eq),
        }
    }

    #[inline]
    pub fn insert(&mut self, r: &'a T) -> &'a T {
        self.own.insert_unique(r.key_hash(), r, |r| r.key_hash());
        r
    }
}

impl<T: ?Sized> Clone for Interner<'_, T> {
    fn clone(&self) -> Self {
        Self {
            own: self.own.clone(),
            base: self.base,
        }
    }
}

impl<T: ?Sized + Keyed> Default for Interner<'_, T> {
    fn default() -> Self {
        Self::new()
    }
}

const LINES_PER_NAME: usize = 16;

#[derive(Clone, Default)]
pub struct Dag<'a> {
    pub names: Interner<'a, NameNode<'a>>,
    pub strings: Interner<'a, StrNode<'a>>,
    pub levels: Interner<'a, Level<'a>>,
    pub level_lists: Interner<'a, [LevelPtr<'a>]>,
    pub exprs: Interner<'a, Expr<'a>>,
    pub nats: Interner<'a, BigUint>,
}

impl<'a> Dag<'a> {
    /// Presized for `lines` lines so the big tables never rehash.
    pub fn with_capacity(lines: usize) -> Self {
        Self {
            names: Interner::with_capacity(lines / LINES_PER_NAME),
            strings: Interner::with_capacity(lines / LINES_PER_NAME),
            ..Self::default()
        }
    }

    /// An empty dag that finds every node of `self`, so terms equal to its own share them.
    pub fn layer(&'a self) -> Self {
        Self {
            names: self.names.layer(),
            strings: self.strings.layer(),
            levels: self.levels.layer(),
            level_lists: self.level_lists.layer(),
            exprs: self.exprs.layer(),
            nats: self.nats.layer(),
        }
    }

    /// Room for `lines` more lines, as `with_capacity` gives a fresh one.
    pub fn reserve(&mut self, lines: usize) {
        self.names.reserve(lines / LINES_PER_NAME);
        self.strings.reserve(lines / LINES_PER_NAME);
    }

    pub fn find_name<'b>(&self, n: &Name<'b>) -> Option<NamePtr<'a>>
    where
        'a: 'b,
    {
        self.names
            .find(n.get_hash(), |s| {
                let k: Name<'b> = s.kind;
                k == *n
            })
            .map(NamePtr::new)
    }

    pub fn add_name(&mut self, arena: &'a Arena, n: Name<'a>) -> NamePtr<'a> {
        NamePtr::new(self.names.insert(arena.alloc(NameNode::new(n))))
    }

    pub fn find_str(&self, s: &str) -> Option<StringPtr<'a>> {
        self.strings
            .find(hash64!(s), |n| n.s == s)
            .map(StringPtr::new)
    }

    pub fn add_str(&mut self, arena: &'a Arena, s: &str) -> StringPtr<'a> {
        let hash = hash64!(s);
        let s = arena.alloc_str(s);
        StringPtr::new(self.strings.insert(arena.alloc(StrNode { s, hash })))
    }

    pub fn find_level<'b>(&self, l: &Level<'b>) -> Option<LevelPtr<'a>>
    where
        'a: 'b,
    {
        self.levels
            .find(l.get_hash(), |s| {
                let k: Level<'b> = *s;
                k == *l
            })
            .map(LevelPtr::new)
    }

    pub fn add_level(&mut self, arena: &'a Arena, l: Level<'a>) -> LevelPtr<'a> {
        LevelPtr::new(self.levels.insert(arena.alloc(l)))
    }

    pub fn find_levels<'b>(&self, ls: &[LevelPtr<'b>]) -> Option<LevelsPtr<'a>>
    where
        'a: 'b,
    {
        self.level_lists
            .find(hash64!(ls), |s| {
                let k: &[LevelPtr<'b>] = s;
                k == ls
            })
            .map(LevelsPtr::new)
    }

    pub fn add_levels(&mut self, arena: &'a Arena, ls: &[LevelPtr<'a>]) -> LevelsPtr<'a> {
        LevelsPtr::new(self.level_lists.insert(arena.alloc_slice_copy(ls)))
    }

    pub fn find_expr<'b>(&self, e: &Expr<'b>) -> Option<ExprPtr<'a>>
    where
        'a: 'b,
    {
        self.exprs
            .find(e.get_hash(), |s| {
                let k: Expr<'b> = *s;
                k == *e
            })
            .map(|r| ExprPtr::new(r, meta_of(r)))
    }

    pub fn add_expr(&mut self, arena: &'a Arena, e: Expr<'a>, meta: Meta) -> ExprPtr<'a> {
        ExprPtr::new(self.exprs.insert(arena.alloc(e)), meta)
    }

    pub fn find_nat(&self, n: &BigUint) -> Option<BigUintPtr<'a>> {
        self.nats.find(hash64!(n), |s| s == n).map(BigUintPtr::new)
    }

    pub fn add_nat(&mut self, arena: &'a Arena, n: BigUint) -> BigUintPtr<'a> {
        BigUintPtr::new(self.nats.insert(arena.alloc_nat(n)))
    }

    #[inline]
    pub fn intern_name(&mut self, arena: &'a Arena, n: Name<'a>) -> NamePtr<'a> {
        self.find_name(&n)
            .unwrap_or_else(|| self.add_name(arena, n))
    }

    #[inline]
    pub fn intern_str(&mut self, arena: &'a Arena, s: &str) -> StringPtr<'a> {
        self.find_str(s).unwrap_or_else(|| self.add_str(arena, s))
    }

    #[inline]
    pub fn intern_level(&mut self, arena: &'a Arena, l: Level<'a>) -> LevelPtr<'a> {
        self.find_level(&l)
            .unwrap_or_else(|| self.add_level(arena, l))
    }

    #[inline]
    pub fn intern_levels(&mut self, arena: &'a Arena, ls: &[LevelPtr<'a>]) -> LevelsPtr<'a> {
        self.find_levels(ls)
            .unwrap_or_else(|| self.add_levels(arena, ls))
    }

    #[inline]
    pub fn intern_nat(&mut self, arena: &'a Arena, n: BigUint) -> BigUintPtr<'a> {
        self.find_nat(&n).unwrap_or_else(|| self.add_nat(arena, n))
    }

    #[inline]
    pub fn intern_expr(&mut self, arena: &'a Arena, e: Expr<'a>, meta: Meta) -> ExprPtr<'a> {
        self.find_expr(&e)
            .unwrap_or_else(|| self.add_expr(arena, e, meta))
    }

    pub fn intern_dotted(
        &mut self,
        arena: &'a Arena,
        anon: NamePtr<'a>,
        dotted: &str,
    ) -> NamePtr<'a> {
        let mut pfx = anon;
        for s in dotted.split('.') {
            let s = self.intern_str(arena, s);
            pfx = self.intern_name(arena, Name::Str(pfx, s, hash64!(STR_HASH, pfx, s)));
        }
        pfx
    }

    pub fn lookup(&self, anon: NamePtr<'a>, dotted: &str) -> Option<NamePtr<'a>> {
        let mut pfx = anon;
        for s in dotted.split('.') {
            pfx = if let Ok(n) = s.parse::<u64>() {
                self.find_name(&Name::Num(pfx, n, hash64!(NUM_HASH, pfx, n)))?
            } else {
                let s = self.find_str(s)?;
                self.find_name(&Name::Str(pfx, s, hash64!(STR_HASH, pfx, s)))?
            };
        }
        Some(pfx)
    }
}

pub fn meta_of(e: &Expr<'_>) -> Meta {
    match *e {
        Expr::Var { idx, .. } => mk::var(idx).1,
        Expr::App { fun, arg, .. } => mk::app(fun, arg).1,
        Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => mk::lam(ty, body).1,
        Expr::Let { data, .. } => mk::let_(*data).2,
        Expr::Proj { e, .. } => e.meta(),
        Expr::Local { .. } => HAS_LOCAL,
        _ => 0,
    }
}

macro_rules! names {
    ($($field:ident = $path:expr $(=> $red:ident)?,)*) => {
        #[derive(Clone, Copy, Debug, Default)]
        pub struct Names<'a> {
            $(pub $field: Option<NamePtr<'a>>,)*
        }

        impl<'a> Names<'a> {
            /// Interns every builtin, as Lean names them whether or not the export does.
            pub fn build(dag: &mut Dag<'a>, arena: &'a Arena, anon: NamePtr<'a>) -> Self {
                let names = Names { $($field: Some(dag.intern_dotted(arena, anon, $path)),)* };
                $($(if let Some(n) = names.$field { n.set_nat_red(NatRed::$red); })?)*
                names
            }

            /// The builtins `distrust` found not to be the ones computed natively.
            pub(crate) fn distrusted(&self) -> impl Iterator<Item = NamePtr<'a>> {
                let prims = [$($(self.$field.filter(|n| n.red() != Some(NatRed::$red)),)?)*];
                let string = self.string.filter(|s| s.expands_text());
                prims.into_iter().chain([string]).flatten()
            }

            pub fn all(&self) -> Vec<(&'static str, Option<NamePtr<'a>>)> {
                vec![$(($path, self.$field),)*]
            }
        }
    };
}

names! {
    quot = QUOT,
    quot_mk = QUOT_MK,
    quot_lift = QUOT_LIFT,
    quot_ind = QUOT_IND,
    eq = EQ,
    string = STRING,
    string_of_list = STRING_OF_LIST,
    char = CHAR,
    char_of_nat = CHAR_OF_NAT,
    list = LIST,
    list_nil = LIST_NIL,
    list_cons = LIST_CONS,
    nat = NAT,
    nat_zero = NAT_ZERO,
    out_param = OUT_PARAM,
    semi_out_param = SEMI_OUT_PARAM,
    opt_param = OPT_PARAM,
    auto_param = AUTO_PARAM,
    bool = BOOL,
    bool_true = BOOL_TRUE,
    bool_false = BOOL_FALSE,
    nat_succ = NAT_SUCC => Succ,
    nat_add = NAT_ADD => Add,
    nat_sub = NAT_SUB => Sub,
    nat_pred = NAT_PRED,
    nat_mul = NAT_MUL => Mul,
    nat_pow = NAT_POW => Pow,
    nat_mod = NAT_MOD => Mod,
    nat_div = NAT_DIV => Div,
    nat_gcd = NAT_GCD => Gcd,
    nat_beq = NAT_BEQ => Beq,
    nat_ble = NAT_BLE => Ble,
    nat_land = NAT_LAND => Land,
    nat_lor = NAT_LOR => Lor,
    nat_xor = NAT_XOR => Xor,
    nat_shl = NAT_SHL => Shl,
    nat_shr = NAT_SHR => Shr,
    byte_array = BYTE_ARRAY,
    byte_array_mk = BYTE_ARRAY_MK,
    byte_array_size = BYTE_ARRAY_SIZE => Size,
    byte_array_get = BYTE_ARRAY_GET => Get,
    uint8 = UINT8,
    uint8_of_nat = UINT8_OF_NAT,
    array = ARRAY,
    array_mk = ARRAY_MK,
}

/// Per declaration, the earlier declarations its import lines reach and the constants they name
/// before those are declared, as flat lists ending at `ends`.
#[derive(Default)]
pub struct Deps<'a> {
    pub ends: Vec<(u32, u32)>,
    pub decls: Vec<u32>,
    pub names: Vec<NamePtr<'a>>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub declarations: usize,
    pub expressions: usize,
    pub names: usize,
    pub levels: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Block {
    pub start: u32,
    pub types_end: u32,
    pub ctors_end: u32,
    pub end: u32,
}

pub struct Store<'a> {
    pub dag: Dag<'a>,
    pub anon: NamePtr<'a>,
    pub zero: LevelPtr<'a>,
    pub declars: Vec<Declar<'a>>,
    /// Where a module's own declarations start in a view, after those its imports gave it.
    pub own: u32,
    pub blocks: FxHashMap<NamePtr<'a>, Block>,
    pub names: Names<'a>,
    pub stats: Stats,
    pub deps: Option<Deps<'a>>,
    pub layer: Layer<'a>,
}

/// The names a store layered on a base declared, some in nodes the base shares. Dropping the
/// store forgets them, so the base and later layers see only their own declarations.
#[derive(Default)]
pub struct Layer<'a>(pub(crate) Vec<NamePtr<'a>>);

impl Drop for Layer<'_> {
    fn drop(&mut self) {
        for n in &self.0 {
            n.clear_decl_idx();
        }
    }
}
