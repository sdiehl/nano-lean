#[cfg(feature = "vstats")]
use super::stats::Mk;
use super::tables::fx;
use super::value::{Clo, Head, K, Lazy, Lit, Sub, V, Val, key};
use super::{Vc, stat};
use crate::term::arena::Arena;
use crate::term::ptr::{LevelPtr, LevelsPtr, NamePtr, TaggedExprPtr};
use hashbrown::hash_table::Entry;
use rustc_hash::FxHasher;
use std::alloc::Layout;
use std::hash::{Hash, Hasher};
use std::ptr;

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
pub(super) enum HKey<'t> {
    Sort(LevelPtr<'t>),
    Pi(usize, (usize, Sub<'t>, TaggedExprPtr<'t>)),
    Lam(usize, (usize, Sub<'t>, TaggedExprPtr<'t>)),
    Const(NamePtr<'t>, LevelsPtr<'t>),
    Proj(NamePtr<'t>, u16, usize),
    Lit(usize, usize, bool),
}

/// The interning key of a value, recomputed so the table stores only the value.
fn hkey<'t>(k: K<'t>) -> HKey<'t> {
    let ck = |c: Clo<'t>| (c.env.key(), c.sub, c.code);
    match k {
        K::Sort(l) => HKey::Sort(l),
        K::Pi(d, c) => HKey::Pi(key(d), ck(c)),
        K::Lam(d, c) => HKey::Lam(d as *const Lazy as usize, ck(c)),
        K::Neu(h, _) => match h {
            Head::Local(..) => unreachable!("locals are not interned"),
            Head::Const(n, ls) => HKey::Const(n, ls),
            Head::Proj(n, i, x) => HKey::Proj(n, i, key(x)),
        },
        K::Nat(_) => unreachable!("literals are interned by value"),
        K::Lit(Lit::Str(x)) => HKey::Lit(x.as_ptr() as usize, x.len(), false),
        K::Lit(Lit::Bytes(x)) => HKey::Lit(x.as_ptr() as usize, x.len(), true),
    }
}

fn head_eq<'t>(a: Head<'t>, b: Head<'t>) -> bool {
    match (a, b) {
        (Head::Local(i, ..), Head::Local(j, ..)) => i == j,
        (Head::Const(n, l), Head::Const(m, k)) => n == m && l == k,
        (Head::Proj(n, i, x), Head::Proj(m, j, y)) => n == m && i == j && ptr::eq(x, y),
        _ => false,
    }
}

/// Hash the entire spine in application order, regardless of where it was split.
#[derive(Default)]
pub(super) struct SpineHash(FxHasher);

impl SpineHash {
    #[inline(always)]
    pub(super) fn new(h: Head<'_>, n: usize) -> Self {
        let mut s = FxHasher::default();
        match h {
            Head::Local(i, ..) => (0u8, i).hash(&mut s),
            Head::Const(c, l) => (1u8, c, l).hash(&mut s),
            Head::Proj(c, i, x) => (2u8, c, i, key(x)).hash(&mut s),
        }
        s.write_usize(n);
        Self(s)
    }

    #[inline(always)]
    pub(super) fn push(&mut self, v: V<'_>) {
        self.0.write_usize(key(v));
    }

    #[inline(always)]
    fn finish(self) -> u64 {
        self.0.finish()
    }
}

#[repr(transparent)]
pub(super) struct Ptrs<'t>([V<'t>]);

impl<'t> Ptrs<'t> {
    pub(super) fn new<'s>(a: &'s [V<'t>]) -> &'s Self {
        // SAFETY: `Ptrs` is a transparent wrapper over the slice.
        unsafe { &*(a as *const [V<'t>] as *const Self) }
    }
}

impl Hash for Ptrs<'_> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_usize(self.0.len());
        for &v in &self.0 {
            h.write_usize(key(v));
        }
    }
}

impl PartialEq for Ptrs<'_> {
    fn eq(&self, o: &Self) -> bool {
        self.0.len() == o.0.len() && self.0.iter().zip(&o.0).all(|(&a, &b)| ptr::eq(a, b))
    }
}

impl Eq for Ptrs<'_> {}

/// Store an applied neutral and its argument pointers in one arena allocation.
#[inline]
fn alloc_neutral<'t>(
    arena: &'t Arena,
    head: Head<'t>,
    prefix: &[V<'t>],
    rest: &[V<'t>],
    open: bool,
) -> V<'t> {
    let n = prefix.len() + rest.len();
    let args = Layout::array::<V<'t>>(n).expect("spine too large");
    let (layout, offset) = Layout::new::<Val<'t>>()
        .extend(args)
        .expect("neutral too large");
    let block = arena.alloc_layout(layout).as_ptr();
    // SAFETY: extend places the aligned argument array after the value. Both
    // copies target fresh, disjoint slots and initialize the entire array before
    // it is borrowed. The arena keeps both regions alive for 't.
    unsafe {
        let dst = block.add(offset).cast::<V<'t>>();
        if !prefix.is_empty() {
            ptr::copy_nonoverlapping(prefix.as_ptr(), dst, prefix.len());
        }
        ptr::copy_nonoverlapping(rest.as_ptr(), dst.add(prefix.len()), rest.len());
        let spine = std::slice::from_raw_parts(dst, n);
        let v = block.cast::<Val<'t>>();
        v.write(Val::new(K::Neu(head, spine), open));
        &*v
    }
}

impl<'t, 'a: 't> Vc<'t, 'a> {
    pub(crate) fn mk(&mut self, k: K<'t>, open: bool) -> V<'t> {
        // Pi values rarely recur, so probing for them only costs.
        if matches!(k, K::Pi(..)) {
            stat!(self, vals);
            stat!(self, b_val, size_of::<Val>());
            return self.ctx.arena.alloc(Val::new(k, open));
        }
        match k {
            K::Nat(n) => return self.nat(n.clone()),
            K::Neu(_, a) => debug_assert!(a.is_empty()),
            _ => {}
        }
        let hk = hkey(k);
        stat!(self, mk_req);
        #[cfg(feature = "vstats")]
        let kind = match (&hk, open) {
            (HKey::Sort(_), _) => Mk::Sort,
            (HKey::Pi(..), true) => Mk::PiOpen,
            (HKey::Pi(..), false) => Mk::PiClosed,
            (HKey::Lam(..), true) => Mk::LamOpen,
            (HKey::Lam(..), false) => Mk::LamClosed,
            (HKey::Lit(..), _) => Mk::Str,
            (_, true) => Mk::NeuOpen,
            (_, false) => Mk::NeuClosed,
        };
        let hc = &mut self.t.hc[usize::from(open)];
        let h = fx(&hk);
        if let Some(v) = hc.find(h, |v| hkey(v.k) == hk) {
            #[cfg(feature = "vstats")]
            self.stats.mk_kind(kind, true);
            return v;
        }
        #[cfg(feature = "vstats")]
        self.stats.mk_kind(kind, false);
        let v = self.ctx.arena.alloc(Val::new(k, open));
        hc.insert(h, v);
        stat!(self, b_val, size_of::<Val>());
        stat!(self, vals);
        v
    }

    /// Substitution rebuilds the same Pi values on every fire of a rule, and a recursor chain
    /// stays shared across calls only while they keep one pointer, so these are interned.
    pub(crate) fn mk_pi(&mut self, d: V<'t>, c: Clo<'t>, open: bool) -> V<'t> {
        let k = K::Pi(d, c);
        let hk = hkey(k);
        let hc = &mut self.t.hc[usize::from(open)];
        let h = fx(&hk);
        if let Some(v) = hc.find(h, |v| hkey(v.k) == hk) {
            #[cfg(feature = "vstats")]
            self.stats
                .mk_kind(if open { Mk::PiOpen } else { Mk::PiClosed }, true);
            return v;
        }
        #[cfg(feature = "vstats")]
        self.stats
            .mk_kind(if open { Mk::PiOpen } else { Mk::PiClosed }, false);
        let v = self.ctx.arena.alloc(Val::new(k, open));
        hc.insert(h, v);
        stat!(self, b_val, size_of::<Val>());
        stat!(self, vals);
        v
    }

    pub(crate) fn neu(&mut self, h: Head<'t>, sp: &[V<'t>], rest: &[V<'t>]) -> V<'t> {
        let mut hash = SpineHash::new(h, sp.len() + rest.len());
        for &v in sp.iter().chain(rest) {
            hash.push(v);
        }
        self.neu_hashed(h, sp, rest, hash)
    }

    /// The hash selects a bucket. Only an exact head and argument match shares a value.
    #[inline]
    pub(super) fn neu_hashed(
        &mut self,
        h: Head<'t>,
        sp: &[V<'t>],
        rest: &[V<'t>],
        hash: SpineHash,
    ) -> V<'t> {
        stat!(self, spine_req);
        let hash = hash.finish();
        let m = sp.len();
        let n = m + rest.len();
        let same = |&(hv, v): &(u64, V<'t>)| {
            hv == hash
                && matches!(v.k, K::Neu(g, a) if a.len() == n && head_eq(g, h)
                && Ptrs::new(&a[..m]) == Ptrs::new(sp) && Ptrs::new(&a[m..]) == Ptrs::new(rest))
        };
        #[cfg(feature = "neutral-cache")]
        let slot = {
            const SLOTS: usize = 1 << 12;
            // Reuse the spine hash and the same exact comparison on both paths.
            let front = &mut self.t.neu_front;
            if front.is_empty() {
                front.resize(SLOTS, None);
            }
            let slot = &mut front[hash as usize & (SLOTS - 1)];
            if let Some(pair) = slot.as_ref()
                && same(pair)
            {
                let v = pair.1;
                stat!(self, neu_front_hit);
                stat!(self, if v.open => neu_open_hit, neu_closed_hit);
                return v;
            }
            slot
        };
        let vacant = match self.t.neus.entry(hash, same, |&(g, _)| g) {
            Entry::Occupied(entry) => {
                let v = entry.get().1;
                #[cfg(feature = "neutral-cache")]
                {
                    *slot = Some((hash, v));
                }
                stat!(self, if v.open => neu_open_hit, neu_closed_hit);
                return v;
            }
            Entry::Vacant(entry) => entry,
        };
        let open = match h {
            Head::Local(..) => true,
            Head::Const(..) => false,
            Head::Proj(_, _, x) => x.open,
        } || sp.iter().chain(rest).any(|a| a.open);
        stat!(self, if open => neu_open_miss, neu_closed_miss);
        stat!(self, spine_new);
        stat!(self, spine_copied, n);
        stat!(self, vals);
        stat!(self, b_val, size_of::<Val>());
        stat!(self, b_spine, size_of_val(sp) + size_of_val(rest));
        let v = alloc_neutral(self.ctx.arena, h, sp, rest, open);
        vacant.insert((hash, v));
        #[cfg(feature = "neutral-cache")]
        {
            *slot = Some((hash, v));
        }
        v
    }
}
