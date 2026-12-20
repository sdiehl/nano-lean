use super::intern::Ptrs;
use super::value::{Env, Lazy, Sub, SubPair, V, Val};
use crate::term::FxHashMap;
use crate::term::ptr::{ExprPtr, LevelsPtr, NamePtr};
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
#[cfg(target_pointer_width = "64")]
use rustc_hash::FxBuildHasher;
use std::borrow::Borrow;
use std::cell::RefCell;
#[cfg(target_pointer_width = "64")]
use std::hash::BuildHasher;
use std::hash::{Hash, Hasher};
use std::mem::{MaybeUninit, replace, swap, take, transmute};
use std::num::NonZeroUsize;
use std::ops::{Deref, Index, IndexMut};
use std::ptr;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[derive(Clone, Copy)]
pub(super) enum Hot {
    Count(u32),
    Rule(u32),
    Never,
}

#[derive(Clone, Copy)]
pub(super) enum Node<'t> {
    Leaf(Option<V<'t>>),
    Split { slot: u16, start: u32, len: u16 },
}

#[derive(Clone, Copy)]
pub(super) struct Branch<'t> {
    pub(super) ctor: NamePtr<'t>,
    pub(super) ls: LevelsPtr<'t>,
    pub(super) nargs: u16,
    pub(super) id0: u32,
    pub(super) node: u32,
}

#[derive(Clone, Copy)]
pub(super) struct Rule {
    pub(super) arity: u16,
    pub(super) id0: u32,
    pub(super) root: u32,
}

#[derive(Default)]
pub(super) struct Derived<'t> {
    pub(super) rules: Vec<Rule>,
    pub(super) nodes: Vec<Node<'t>>,
    pub(super) branches: Vec<Branch<'t>>,
}

impl Derived<'_> {
    fn clear(&mut self) {
        self.rules.clear();
        self.nodes.clear();
        self.branches.clear();
    }
}

/// Whether an inference also checks the term or only computes its type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Check,
    Only,
}

/// One table per inference mode, since an unchecked type never answers a checked query.
#[derive(Default)]
pub(super) struct ByMode<T>([T; 2]);

impl<T> Index<Mode> for ByMode<T> {
    type Output = T;
    #[inline(always)]
    fn index(&self, m: Mode) -> &T {
        &self.0[m as usize]
    }
}

impl<T> IndexMut<Mode> for ByMode<T> {
    #[inline(always)]
    fn index_mut(&mut self, m: Mode) -> &mut T {
        &mut self.0[m as usize]
    }
}

/// A type with the universe parameters it relied on, empty when it relied on none.
#[derive(Clone, Copy)]
pub(super) struct Scoped<'t> {
    pub(super) ty: V<'t>,
    pub(super) uparams: LevelsPtr<'t>,
}

/// An open application's type with the environment it was inferred in.
#[derive(Clone, Copy)]
pub(super) struct Inferred<'t> {
    pub(super) env: Env<'t>,
    pub(super) ty: Scoped<'t>,
    pub(super) mode: Mode,
}

#[derive(Default)]
pub(super) struct Tables<'t> {
    pub(super) conv_locals: Logged<(usize, usize), V<'t>>,
    pub(super) eval_memo: Lossy<(ExprPtr<'t>, Sub<'t>, usize), V<'t>, 16>,
    pub(super) subs: Set<'t, SubPair<'t>>,
    pub(super) eval_closed: Memo<(ExprPtr<'t>, Sub<'t>), V<'t>>,
    pub(super) delta: FxHashMap<(NamePtr<'t>, LevelsPtr<'t>), (V<'t>, Hot)>,
    pub(super) derived: Derived<'t>,
    pub(super) const_ty: FxHashMap<(NamePtr<'t>, LevelsPtr<'t>), V<'t>>,
    pub(super) rules: FxHashMap<(NamePtr<'t>, usize, LevelsPtr<'t>), V<'t>>,
    pub(super) support: FxHashMap<ExprPtr<'t>, Option<&'t [u16]>>,
    pub(super) arg_support: FxHashMap<(NamePtr<'t>, usize), Rc<[bool]>>,
    /// Valid under any parameter list that includes the one recorded.
    pub(super) infer_closed: ByMode<Memo<(ExprPtr<'t>, Sub<'t>), Scoped<'t>>>,
    /// Keyed by environment identity, so a hit needs no comparison of slots.
    pub(super) infer_open: ByMode<Logged<(ExprPtr<'t>, Sub<'t>, usize), Scoped<'t>>>,
    /// Open applications by the environment they were evaluated in, matched on their support.
    pub(super) eval_proj: Lossy<(ExprPtr<'t>, Sub<'t>), (Env<'t>, V<'t>), 14>,
    /// Open applications by the environment they were inferred in, matched on their support.
    pub(super) infer_proj: Lossy<(ExprPtr<'t>, Sub<'t>), Inferred<'t>, 14>,
    /// Pairs decided equal or established unequal.
    pub(super) verdicts: Verdicts,
    pub(super) fail_cache: LoggedSet<(usize, usize)>,
    /// Whether every value of a weak head normal type is equal, by the type's address.
    pub(super) unit_like: Logged<usize, bool>,
    /// Interned values, closed at index 0 and open at 1. Both persist with the durable caches
    /// that compare them by pointer.
    pub(super) hc: [Set<'t, Val<'t>>; 2],
    /// Neutrals with their hashes, so a rehash never walks a spine.
    pub(super) neus: HashTable<(u64, V<'t>)>,
    /// Recent entries in `neus`. Eviction never removes a canonical value.
    #[cfg(feature = "neutral-cache")]
    pub(super) neu_front: Vec<Option<(u64, V<'t>)>>,
    /// Keyed by a nonzero address so a slot is four words, half a cache line.
    pub(super) envs: [Lossy<(NonZeroUsize, usize), Env<'t>, 16>; 2],
    /// Codomains by the Pi value and argument they instantiate.
    /// None marks a fused first visit, so a second visit materializes the result.
    pub(super) insts: Lossy<(usize, usize), Option<V<'t>>, 16>,
    /// Trimmed environments by source and support mask.
    pub(super) prunes: Lossy<(usize, u32), Env<'t>, 12>,
    /// Lambdas already checked against a Pi value, with the parameters the check relied on.
    pub(super) checked: Lossy<(ExprPtr<'t>, Sub<'t>, usize, usize), LevelsPtr<'t>, 14>,
    pub(super) frames: [Logged<&'t Ptrs<'t>, Env<'t>>; 2],
    pub(super) lazies: [Set<'t, Lazy<'t>>; 2],
    /// Literals with their hashes, keyed by the arena's copy.
    pub(super) nats: HashTable<(u64, V<'t>)>,
}

impl<'t> Tables<'t> {
    /// Everything outlives the declaration except budget-bound failures, the clearing log and
    /// lazies, which were measured not to pay for retention. Sound because the core reads only
    /// the store below its limit, a session moves only to a later declaration, and any failure
    /// or fallback discards it. Checked types carry the parameters they relied on. Negatives
    /// persist only as established inequality, never as an exhausted budget.
    pub(super) fn durable(&mut self) -> Tables<'t> {
        let mut d = take(self);
        self.swap_scoped(&mut d);
        d
    }

    pub(super) fn absorb(&mut self, mut d: Tables<'t>) {
        self.swap_scoped(&mut d);
        *self = d;
    }

    /// Exhaustive, so a new table has to pick a lifetime here.
    fn swap_scoped(&mut self, d: &mut Tables<'t>) {
        let Tables {
            fail_cache,
            unit_like,
            lazies,
            conv_locals: _,
            eval_memo: _,
            subs: _,
            eval_closed: _,
            delta: _,
            derived: _,
            const_ty: _,
            rules: _,
            support: _,
            arg_support: _,
            infer_closed: _,
            infer_open: _,
            eval_proj: _,
            infer_proj: _,
            verdicts: _,
            hc: _,
            neus: _,
            #[cfg(feature = "neutral-cache")]
                neu_front: _,
            envs: _,
            insts: _,
            prunes: _,
            checked: _,
            frames: _,
            nats: _,
        } = self;
        swap(fail_cache, &mut d.fail_cache);
        swap(unit_like, &mut d.unit_like);
        swap(lazies, &mut d.lazies);
    }
}

impl Tables<'_> {
    pub(super) fn recycle(self) -> Spare {
        self.recycle_below(RECYCLE_KEEP)
    }

    pub(super) fn recycle_below(mut self, keep: usize) -> Spare {
        macro_rules! reuse {
            ($($m:expr),*) => {$(
                if $m.len() > keep {
                    $m.clear();
                    $m.shrink_to(keep);
                } else if !$m.is_empty() {
                    $m.clear();
                }
            )*};
        }
        let Tables {
            conv_locals,
            eval_memo,
            subs,
            eval_closed,
            delta,
            derived,
            const_ty,
            rules,
            support,
            arg_support,
            infer_closed,
            infer_open,
            infer_proj,
            eval_proj,
            verdicts,
            fail_cache,
            unit_like,
            hc,
            neus,
            #[cfg(feature = "neutral-cache")]
            neu_front,
            envs,
            insts,
            prunes,
            checked,
            frames,
            lazies,
            nats,
        } = &mut self;
        derived.clear();
        reuse!(
            eval_closed,
            delta,
            const_ty,
            rules,
            support,
            arg_support,
            infer_closed.0[0],
            infer_closed.0[1]
        );
        if nats.len() > keep {
            *nats = HashTable::new();
        } else {
            nats.clear();
        }
        verdicts.empty(keep);
        fail_cache.empty(keep);
        unit_like.empty(keep);
        conv_locals.empty(keep);
        subs.empty(keep);
        eval_memo.empty(keep);
        infer_open.0.iter_mut().for_each(|l| l.empty(keep));
        hc.iter_mut().for_each(|l| l.empty(keep));
        envs.iter_mut().for_each(|l| l.empty(keep));
        prunes.empty(keep);
        checked.empty(keep);
        insts.empty(keep);
        infer_proj.empty(keep);
        eval_proj.empty(keep);
        frames.iter_mut().for_each(|l| l.empty(keep));
        lazies.iter_mut().for_each(|l| l.empty(keep));
        #[cfg(feature = "neutral-cache")]
        neu_front.clear();
        if neus.len() > keep {
            *neus = Default::default();
        } else if !neus.is_empty() {
            neus.clear();
        }
        // SAFETY: the exhaustive destructure above empties every table. A lossy table may keep
        // its slots, which are uninitialized bytes until stamped again, so no `'t` reference
        // survives.
        Spare(unsafe { transmute::<Tables<'_>, Tables<'static>>(self) })
    }
}

/// Emptied tables, which hold no arena reference and so fit any lifetime.
pub(super) struct Spare(Tables<'static>);

impl Spare {
    pub(super) fn revive<'t>(self) -> Tables<'t> {
        // SAFETY: only `recycle_below` builds a `Spare`, and it empties every table.
        unsafe { transmute::<Tables<'static>, Tables<'t>>(self.0) }
    }
}

/// Removing this many keys costs about as much as clearing `RECYCLE_KEEP` capacity.
pub(super) const LOG: usize = 16;

const RECYCLE_KEEP: usize = 1 << 13;

#[inline]
pub(super) fn fx<K: Hash + ?Sized>(k: &K) -> u64 {
    #[cfg(target_pointer_width = "64")]
    return FxBuildHasher.hash_one(k);
    // rustc-hash's FxHasher is usize wide, so on narrower targets it would disagree with
    // `fx_at` and memo tables would probe away from where entries were stored.
    #[cfg(not(target_pointer_width = "64"))]
    fx_at(FX_K, k)
}

/// The multiplier of `fx`, kept in a field by hot callers since loading it is one instruction
/// and building it is four.
pub(super) const FX_K: u64 = 0xf1357aea2e62a9c5;

/// Equals `fx` when `k` is `FX_K`, for keys made of words.
#[inline(always)]
pub(super) fn fx_at<K: Hash + ?Sized>(k: u64, key: &K) -> u64 {
    let mut s = FxAt { h: 0, k };
    key.hash(&mut s);
    s.finish()
}

struct FxAt {
    h: u64,
    k: u64,
}

impl Hasher for FxAt {
    #[cfg(target_pointer_width = "64")]
    fn write(&mut self, _: &[u8]) {
        unimplemented!("fx_at hashes words only")
    }

    /// `fx` is `fx_at` on narrower targets, so it takes every key there.
    #[cfg(not(target_pointer_width = "64"))]
    fn write(&mut self, bytes: &[u8]) {
        for c in bytes.chunks(8) {
            let mut w = [0u8; 8];
            w[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(w));
        }
        self.write_u64(bytes.len() as u64);
    }

    #[inline(always)]
    fn write_u64(&mut self, w: u64) {
        self.h = self.h.wrapping_add(w).wrapping_mul(self.k);
    }

    #[inline(always)]
    fn write_usize(&mut self, w: usize) {
        self.write_u64(w as u64);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        self.h.rotate_left(26)
    }
}

/// `probe` returns the hash that `insert_new` reuses for an absent key.
pub(super) struct Memo<K, V>(HashTable<(K, V)>);

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Self(Default::default())
    }
}

impl<K: Eq + Hash, V> Memo<K, V> {
    #[inline]
    pub(super) fn get<Q>(&self, q: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.0.find(fx(q), |(x, _)| x.borrow() == q).map(|(_, v)| v)
    }

    #[inline]
    pub(super) fn probe_by<Q>(&self, q: &Q) -> Result<&V, u64>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        let h = fx(q);
        self.0
            .find(h, |(x, _)| x.borrow() == q)
            .map(|(_, v)| v)
            .ok_or(h)
    }

    #[inline]
    pub(super) fn contains_key(&self, k: &K) -> bool {
        self.get(k).is_some()
    }

    /// `h` must be `fx(k)`.
    #[inline]
    pub(super) fn probe_hashed(&self, h: u64, k: &K) -> Result<&V, u64> {
        debug_assert_eq!(h, fx(k));
        self.0.find(h, |(x, _)| x == k).map(|(_, v)| v).ok_or(h)
    }

    #[inline]
    pub(super) fn insert_new(&mut self, h: u64, k: K, v: V) {
        debug_assert!(self.get(&k).is_none());
        self.0.insert_unique(h, (k, v), |(k, _)| fx(k));
    }

    pub(super) fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.insert_hashed(fx(&k), k, v)
    }

    #[inline]
    pub(super) fn insert_hashed(&mut self, h: u64, k: K, v: V) -> Option<V> {
        debug_assert_eq!(h, fx(&k));
        match self.0.entry(h, |(x, _)| *x == k, |(k, _)| fx(k)) {
            Entry::Occupied(mut e) => Some(replace(&mut e.get_mut().1, v)),
            Entry::Vacant(e) => {
                e.insert((k, v));
                None
            }
        }
    }

    fn remove(&mut self, k: &K) {
        if let Ok(e) = self.0.find_entry(fx(k), |(x, _)| x == k) {
            e.remove();
        }
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn shrink_to(&mut self, n: usize) {
        self.0.shrink_to(n, |(k, _)| fx(k));
    }
}

/// Logs its first keys so a lightly used table empties by removal instead of clearing.
pub(super) struct Logged<K, V> {
    map: Memo<K, V>,
    log: Vec<K>,
}

impl<K, V> Default for Logged<K, V> {
    fn default() -> Self {
        Self {
            map: Default::default(),
            log: Vec::new(),
        }
    }
}

impl<K, V> Deref for Logged<K, V> {
    type Target = Memo<K, V>;
    fn deref(&self) -> &Self::Target {
        &self.map
    }
}

impl<K: Copy + Eq + Hash, V> Logged<K, V> {
    #[inline]
    pub(super) fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.insert_hashed(fx(&k), k, v)
    }

    #[inline]
    pub(super) fn insert_hashed(&mut self, h: u64, k: K, v: V) -> Option<V> {
        let old = self.map.insert_hashed(h, k, v);
        if old.is_none() && self.log.len() < LOG {
            self.log.push(k);
        }
        old
    }

    #[inline]
    pub(super) fn insert_new(&mut self, h: u64, k: K, v: V) {
        self.map.insert_new(h, k, v);
        if self.log.len() < LOG {
            self.log.push(k);
        }
    }

    fn empty(&mut self, keep: usize) {
        if self.map.len() <= self.log.len() {
            for k in &self.log {
                self.map.remove(k);
            }
        } else if self.map.len() > keep {
            self.map.clear();
            self.map.shrink_to(keep);
        } else {
            self.map.clear();
        }
        self.log.clear();
    }
}

/// Direct mapped and bounded: a colliding insert evicts, so a long evaluation keeps recent
/// results instead of growing a table of entries that are mostly never read again. Only a slot
/// stamped with the current epoch is initialized, so emptying a large table writes nothing and
/// leaves no value behind. `BITS` caps
/// the slot count, or `cap_tables` below it, kept small since the tables persist across
/// declarations and a large one misses the cache on every probe.
pub(super) struct Lossy<K, V, const BITS: u32> {
    slots: Vec<(u32, MaybeUninit<(K, V)>)>,
    live: usize,
    grow_at: usize,
    epoch: u32,
}

impl<K, V, const BITS: u32> Default for Lossy<K, V, BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            live: 0,
            grow_at: 0,
            epoch: 0,
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<(u32, MaybeUninit<((NonZeroUsize, usize), Env<'_>)>)>() == 32);

const LOSSY_MIN: usize = 1 << 10;
const LOSSY_KEEP: usize = 1 << 16;

/// A cap below `BITS` for every lossy table, read only when one grows.
static TABLE_BITS: AtomicU32 = AtomicU32::new(u32::MAX);

/// Caps every lossy table at `2^bits` slots from its next growth on. Smaller tables recompute
/// more but stay in cache, which can pay off when every core runs a worker.
pub fn cap_tables(bits: u32) {
    TABLE_BITS.store(bits, Relaxed);
}

impl<K: Copy + Eq + Hash, V: Copy, const BITS: u32> Lossy<K, V, BITS> {
    #[inline]
    fn slot(&self, h: u64) -> usize {
        h as usize & (self.slots.len() - 1)
    }

    /// `h` must be `fx` of the key.
    #[inline]
    pub(super) fn find<Q>(&self, h: u64, q: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let (e, kv) = &self.slots[self.slot(h)];
        if *e != self.epoch {
            return None;
        }
        // SAFETY: the slot carries the current epoch, which only an insert stamps.
        let (x, v) = unsafe { kv.assume_init_ref() };
        (x.borrow() == q).then_some(v)
    }

    #[inline]
    pub(super) fn probe(&self, k: &K) -> Result<&V, u64> {
        self.probe_hashed(fx(k), k)
    }

    /// `h` must be `fx(k)`.
    #[inline]
    pub(super) fn probe_hashed(&self, h: u64, k: &K) -> Result<&V, u64> {
        debug_assert_eq!(h, fx(k));
        self.find(h, k).ok_or(h)
    }

    #[inline]
    pub(super) fn insert_new(&mut self, h: u64, k: K, v: V) {
        debug_assert_eq!(h, fx(&k));
        if self.live >= self.grow_at {
            self.grow();
        }
        let i = self.slot(h);
        let s = &mut self.slots[i];
        self.live += usize::from(s.0 != self.epoch);
        *s = (self.epoch, MaybeUninit::new((k, v)));
    }

    #[cfg(test)]
    pub(super) fn insert(&mut self, k: K, v: V) {
        self.insert_new(fx(&k), k, v);
    }

    #[cold]
    fn grow(&mut self) {
        let n = (self.slots.len() * 2).max(LOSSY_MIN);
        let old = replace(
            &mut self.slots,
            vec![(self.epoch.wrapping_sub(1), MaybeUninit::uninit()); n],
        );
        self.live = 0;
        let bits = BITS.min(TABLE_BITS.load(Relaxed));
        self.grow_at = if n < 1 << bits { n / 4 * 3 } else { usize::MAX };
        for (e, kv) in old {
            if e == self.epoch {
                // SAFETY: as in `find`.
                let k = unsafe { kv.assume_init_ref() }.0;
                let i = self.slot(fx(&k));
                self.live += usize::from(self.slots[i].0 != self.epoch);
                self.slots[i] = (e, kv);
            }
        }
    }

    fn empty(&mut self, keep: usize) {
        if self.slots.len() > keep.max(LOSSY_KEEP) {
            self.slots = Vec::new();
            self.grow_at = 0;
        } else if self.live != 0 {
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 {
                self.slots.iter_mut().for_each(|s| s.0 = u32::MAX);
            }
        }
        self.live = 0;
    }
}

/// Interned objects with their hashes, matched by a caller's predicate so an entry costs
/// no copy of its key.
pub(super) struct Set<'t, T> {
    table: HashTable<(u64, &'t T)>,
    log: Vec<(u64, &'t T)>,
}

impl<T> Default for Set<'_, T> {
    fn default() -> Self {
        Self {
            table: HashTable::new(),
            log: Vec::new(),
        }
    }
}

impl<'t, T> Set<'t, T> {
    #[inline]
    pub(super) fn find(&self, h: u64, mut eq: impl FnMut(&'t T) -> bool) -> Option<&'t T> {
        self.table
            .find(h, |&(g, t)| g == h && eq(t))
            .map(|&(_, t)| t)
    }

    #[inline]
    pub(super) fn insert(&mut self, h: u64, t: &'t T) {
        self.table.insert_unique(h, (h, t), |&(g, _)| g);
        if self.log.len() < LOG {
            self.log.push((h, t));
        }
    }

    fn empty(&mut self, keep: usize) {
        if self.table.len() <= self.log.len() {
            for &(h, t) in &self.log {
                if let Ok(e) = self.table.find_entry(h, |&(_, x)| ptr::eq(x, t)) {
                    e.remove();
                }
            }
        } else if self.table.len() > keep {
            self.table = HashTable::new();
        } else {
            self.table.clear();
        }
        self.log.clear();
    }
}

pub(super) struct LoggedSet<K>(Logged<K, ()>);

impl<K> Default for LoggedSet<K> {
    fn default() -> Self {
        Self(Logged::default())
    }
}

impl<K> Deref for LoggedSet<K> {
    type Target = Memo<K, ()>;
    fn deref(&self) -> &Self::Target {
        &self.0.map
    }
}

impl<K: Copy + Eq + Hash> LoggedSet<K> {
    #[inline]
    pub(super) fn insert(&mut self, k: K) -> bool {
        self.0.insert(k, ()).is_none()
    }

    #[inline]
    pub(super) fn contains(&self, k: &K) -> bool {
        self.0.map.contains_key(k)
    }

    fn empty(&mut self, keep: usize) {
        self.0.empty(keep);
    }
}

impl LoggedSet<(usize, usize)> {
    #[inline]
    pub(super) fn insert_both(&mut self, a: usize, b: usize) {
        self.insert((a, b));
        self.insert((b, a));
    }
}

/// Decided pairs of value addresses, smaller first, with the verdict in the spare low bit of
/// the larger. One probe answers either way round, and a pair is stored once.
#[derive(Default)]
pub(super) struct Verdicts {
    table: HashTable<(usize, usize)>,
    log: Vec<(usize, usize)>,
}

const _: () = assert!(align_of::<Val<'_>>() >= 2);

impl Verdicts {
    #[inline(always)]
    fn order(a: usize, b: usize) -> (usize, usize) {
        if a < b { (a, b) } else { (b, a) }
    }

    #[inline]
    pub(super) fn get(&self, a: usize, b: usize) -> Option<bool> {
        let k = Self::order(a, b);
        self.table
            .find(fx(&k), |&(x, y)| x == k.0 && y & !1 == k.1)
            .map(|&(_, y)| y & 1 != 0)
    }

    pub(super) fn insert(&mut self, a: usize, b: usize, equal: bool) {
        let k = Self::order(a, b);
        let e = (k.0, k.1 | usize::from(equal));
        match self.table.entry(
            fx(&k),
            |&(x, y)| x == k.0 && y & !1 == k.1,
            |&(x, y)| fx(&(x, y & !1)),
        ) {
            Entry::Occupied(mut o) => *o.get_mut() = e,
            Entry::Vacant(v) => {
                v.insert(e);
                if self.log.len() < LOG {
                    self.log.push(k);
                }
            }
        }
    }

    fn empty(&mut self, keep: usize) {
        if self.table.len() <= self.log.len() {
            for k in &self.log {
                if let Ok(e) = self
                    .table
                    .find_entry(fx(k), |&(x, y)| x == k.0 && y & !1 == k.1)
                {
                    e.remove();
                }
            }
        } else if self.table.len() > keep {
            self.table.clear();
            self.table.shrink_to(keep, |&(x, y)| fx(&(x, y & !1)));
        } else {
            self.table.clear();
        }
        self.log.clear();
    }
}

#[cfg(feature = "vstats")]
impl Footprint for Verdicts {
    fn footprint(&self) -> (usize, usize) {
        (
            self.table.len(),
            self.table.capacity() * (size_of::<(usize, usize)>() + 1),
        )
    }
}

thread_local! {
    pub(super) static POOL: RefCell<Option<Spare>> = const { RefCell::new(None) };
}

#[cfg(feature = "vstats")]
trait Footprint {
    fn footprint(&self) -> (usize, usize);
}

#[cfg(feature = "vstats")]
impl<K, V> Footprint for Memo<K, V> {
    fn footprint(&self) -> (usize, usize) {
        (self.0.len(), self.0.capacity() * (size_of::<(K, V)>() + 1))
    }
}

#[cfg(feature = "vstats")]
impl<T> Footprint for Set<'_, T> {
    fn footprint(&self) -> (usize, usize) {
        let (n, b) = self.table.footprint();
        (n, b + self.log.capacity() * size_of::<(u64, &T)>())
    }
}

#[cfg(feature = "vstats")]
impl<K, V, const BITS: u32> Footprint for Lossy<K, V, BITS> {
    fn footprint(&self) -> (usize, usize) {
        (
            self.live,
            self.slots.capacity() * size_of::<(u32, MaybeUninit<(K, V)>)>(),
        )
    }
}

#[cfg(feature = "vstats")]
impl<K, V> Footprint for Logged<K, V> {
    fn footprint(&self) -> (usize, usize) {
        let (n, b) = self.map.footprint();
        (n, b + self.log.capacity() * size_of::<K>())
    }
}

#[cfg(feature = "vstats")]
impl<K> Footprint for LoggedSet<K> {
    fn footprint(&self) -> (usize, usize) {
        self.0.footprint()
    }
}

#[cfg(feature = "vstats")]
impl<K, V, S> Footprint for std::collections::HashMap<K, V, S> {
    fn footprint(&self) -> (usize, usize) {
        (self.len(), self.capacity() * (size_of::<(K, V)>() + 1))
    }
}

#[cfg(all(feature = "vstats", feature = "neutral-cache"))]
impl<T> Footprint for Vec<Option<T>> {
    fn footprint(&self) -> (usize, usize) {
        (
            self.iter().flatten().count(),
            self.capacity() * size_of::<Option<T>>(),
        )
    }
}

#[cfg(feature = "vstats")]
impl<T> Footprint for HashTable<T> {
    fn footprint(&self) -> (usize, usize) {
        (self.len(), self.capacity() * (size_of::<T>() + 1))
    }
}

#[cfg(feature = "vstats")]
impl Tables<'_> {
    /// Exhaustive, so a new table has to be reported here.
    pub(super) fn footprint(&self) -> Vec<(&'static str, usize, usize)> {
        let Tables {
            conv_locals,
            eval_memo,
            subs,
            eval_closed,
            delta,
            derived: _,
            const_ty,
            rules,
            support,
            arg_support,
            infer_closed,
            infer_open,
            eval_proj,
            infer_proj,
            verdicts,
            fail_cache,
            unit_like,
            hc,
            neus,
            #[cfg(feature = "neutral-cache")]
            neu_front,
            envs,
            insts,
            prunes,
            checked,
            frames,
            lazies,
            nats,
        } = self;
        macro_rules! rows {
            ($($(#[$attr:meta])* $n:literal $f:expr),* $(,)?) => {
                vec![$($(#[$attr])* { let (l, b) = $f.footprint(); ($n, l, b) }),*]
            };
        }
        rows!(
            "conv_locals" conv_locals,
            "eval_memo" eval_memo,
            "subs" subs,
            "eval_closed" eval_closed,
            "delta" delta,
            "const_ty" const_ty,
            "rules" rules,
            "support" support,
            "arg_support" arg_support,
            "infer_closed0" infer_closed[Mode::Check],
            "infer_closed1" infer_closed[Mode::Only],
            "infer_open0" infer_open[Mode::Check],
            "infer_open1" infer_open[Mode::Only],
            "eval_proj" eval_proj,
            "infer_proj" infer_proj,
            "verdicts" verdicts,
            "fail_cache" fail_cache,
            "unit_like" unit_like,
            "hc_closed" hc[0],
            "hc_open" hc[1],
            "neus" neus,
            #[cfg(feature = "neutral-cache")]
            "neu_front" neu_front,
            "envs_closed" envs[0],
            "envs_open" envs[1],
            "insts" insts,
            "prunes" prunes,
            "checked" checked,
            "frames_closed" frames[0],
            "frames_open" frames[1],
            "lazies_closed" lazies[0],
            "lazies_open" lazies[1],
            "nats" nats,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verdicts_answer_either_way_round() {
        let mut v = Verdicts::default();
        v.insert(64, 16, true);
        v.insert(16, 32, false);
        assert_eq!(v.get(16, 64), Some(true));
        assert_eq!(v.get(64, 16), Some(true));
        assert_eq!(v.get(32, 16), Some(false));
        assert_eq!(v.get(32, 64), None);
        v.empty(0);
        assert_eq!(v.get(16, 64), None);
    }

    #[test]
    fn table_bits_caps_lossy_tables() {
        let fill = || {
            let mut t = Lossy::<usize, usize, 16>::default();
            (0..1 << 14).for_each(|i| t.insert(i, i));
            t.slots.len()
        };
        cap_tables(11);
        let capped = fill();
        cap_tables(u32::MAX);
        assert_eq!(capped, 1 << 11);
        assert_eq!(fill(), 1 << 14);
    }
}
