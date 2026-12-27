pub mod blean;
mod importer;
mod json;
mod prelude;
mod primitives;
mod scan;

use crate::error::{Result, invalid};
use crate::term::arena::Arena;
use crate::term::decl::Declar;
use crate::term::intern::Store;
use importer::Importer;
use rustc_hash::{FxHashMap, FxHashSet};
#[cfg(feature = "native")]
use scan::Batch;
use smallvec::SmallVec;
use std::fs::File;
use std::io::{self, Read};
use std::mem::replace;
#[cfg(feature = "native")]
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
#[cfg(feature = "native")]
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
#[cfg(feature = "native")]
use std::sync::{Condvar, Mutex, PoisonError, mpsc};
#[cfg(feature = "native")]
use std::thread;

#[cfg(feature = "native")]
const PAR_CHUNK: usize = 4 << 20;
const CHUNK: usize = 16 << 20;
#[cfg(feature = "native")]
const READ_AHEAD: usize = 2;
#[cfg(feature = "native")]
/// Batches of dependency events the builder may run ahead of their replay.
const RECORD_AHEAD: usize = 4;

/// A whole file's bytes: mapped with `native`, read into memory without it.
#[cfg(feature = "native")]
pub(crate) type Mapped = memmap2::Mmap;
#[cfg(not(feature = "native"))]
pub(crate) type Mapped = Vec<u8>;

/// # Safety
///
/// With `native` the file is mapped, so it must not be modified or truncated while mapped
/// (truncation raises SIGBUS).
pub(crate) unsafe fn map_file(file: &File) -> io::Result<Mapped> {
    #[cfg(feature = "native")]
    // SAFETY: the caller keeps the file unchanged while the map lives.
    return unsafe { memmap2::Mmap::map(file) };
    #[cfg(not(feature = "native"))]
    {
        let mut bytes = Vec::new();
        (&*file).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

pub fn import(arena: &Arena, path: impl AsRef<Path>) -> Result<Store<'_>> {
    import_with(arena, path, 1)
}

/// Like `import`, but an ndjson file is scanned by `threads - 1` helpers while this thread builds.
/// Without `native`, `threads` is ignored.
#[cfg_attr(not(feature = "native"), allow(unused_variables))]
pub fn import_with(arena: &Arena, path: impl AsRef<Path>, threads: usize) -> Result<Store<'_>> {
    let file = File::open(path)?;
    let len = file.metadata()?.len() as usize;
    if let Some(map) = blean::map(&file)? {
        let im = blean::read(arena, &map, None)?;
        // The records are consumed, so unmap before the fill peaks.
        drop(map);
        return im.finish();
    }
    #[cfg(feature = "native")]
    if threads > 1 && len > 2 * PAR_CHUNK {
        return import_lines(arena, &file, len, threads - 1, PAR_CHUNK, len);
    }
    import_reader(arena, file, len)
}

#[cfg(feature = "native")]
struct Ready {
    batches: FxHashMap<usize, Batch>,
    spent: Vec<Batch>,
    consumed: usize,
    closed: bool,
}

#[cfg(feature = "native")]
/// Scanners take chunks in any order and park them, at most `ahead` past the builder.
struct Pipe {
    ready: Mutex<Ready>,
    filled: Condvar,
    drained: Condvar,
    ahead: usize,
}

#[cfg(feature = "native")]
impl Pipe {
    fn put(&self, k: usize, b: Batch) -> bool {
        let mut r = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        while k >= r.consumed + self.ahead && !r.closed {
            r = self.drained.wait(r).unwrap_or_else(PoisonError::into_inner);
        }
        r.batches.insert(k, b);
        self.filled.notify_one();
        !r.closed
    }

    fn take(&self, k: usize) -> Batch {
        let mut r = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        let b = loop {
            match r.batches.remove(&k) {
                Some(b) => break b,
                None => r = self.filled.wait(r).unwrap_or_else(PoisonError::into_inner),
            }
        };
        r.consumed = k + 1;
        self.drained.notify_all();
        b
    }

    fn spare(&self) -> Batch {
        let mut r = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        r.spent.pop().unwrap_or_default()
    }

    fn give(&self, b: Batch) {
        let mut r = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        r.spent.push(b);
    }

    fn close(&self) {
        self.ready
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .closed = true;
        self.drained.notify_all();
    }
}

#[cfg(feature = "native")]
/// Scanners read and scan fixed chunks with positioned reads, this thread builds in order, and
/// one more replays the dependencies it logs. `hint` sizes the tables and is 0 for unknown.
fn import_lines<'a>(
    arena: &'a Arena,
    file: &File,
    len: usize,
    scanners: usize,
    chunk: usize,
    hint: usize,
) -> Result<Store<'a>> {
    let chunks = len.div_ceil(chunk);
    let pipe = Pipe {
        ready: Mutex::new(Ready {
            batches: FxHashMap::default(),
            spent: Vec::new(),
            consumed: 0,
            closed: false,
        }),
        filled: Condvar::new(),
        drained: Condvar::new(),
        ahead: 4 * scanners,
    };
    let next = AtomicUsize::new(0);
    let failed = Mutex::new(None);
    let mut im = Importer::new(arena, hint);
    let mut carry = Vec::new();
    let (events, replayed) = mpsc::sync_channel::<(Batch, _)>(RECORD_AHEAD);
    let (spent, spares) = mpsc::channel();
    let pipe = &pipe;
    let n = thread::scope(|s| {
        let mut deps = im.record_apart();
        let recorder = s.spawn(move || {
            let mut here = 0;
            for (b, ev) in replayed {
                deps.replay(&b.lines, &ev, &mut here);
                pipe.give(b);
                // The builder may be gone, and then nothing is left to reuse the buffers.
                drop(spent.send(ev));
            }
            deps
        });
        for _ in 0..scanners {
            s.spawn(|| {
                loop {
                    let k = next.fetch_add(1, Relaxed);
                    if k >= chunks {
                        break;
                    }
                    let at = k * chunk;
                    let mut b = pipe.spare();
                    b.buf.resize(chunk.min(len - at), 0);
                    if let Err(e) = file.read_exact_at(&mut b.buf, at as u64) {
                        *failed.lock().unwrap_or_else(PoisonError::into_inner) = Some(e);
                        b.buf.clear();
                    }
                    b.scan();
                    if !pipe.put(k, b) {
                        break;
                    }
                }
            });
        }
        let mut n = 0;
        let r = (0..chunks).try_for_each(|k| {
            let b = pipe.take(k);
            if let Some(e) = failed.lock().unwrap_or_else(PoisonError::into_inner).take() {
                return Err(e.into());
            }
            im.batch(&b, &mut carry, &mut n)?;
            // A recorder that is gone has panicked, which the join below raises again.
            drop(events.send((b, im.logged(spares.try_recv().unwrap_or_default()))));
            Ok(())
        });
        pipe.close();
        let r = r.and_then(|()| im.raw_line(&carry, carry.len(), &mut n));
        // After an error the log holds part of a batch that was never sent, and nothing reads
        // the record.
        if r.is_ok() {
            drop(events.send((Batch::default(), im.logged(Default::default()))));
        }
        drop(events);
        match recorder.join() {
            Ok(deps) => im.recorded(deps),
            Err(e) => std::panic::resume_unwind(e),
        }
        r.map(|()| n)
    })?;
    im.finish_lines(n)
}

/// Large or unsized inputs are read on a second thread, so read syscalls and disk waits
/// overlap with parsing instead of sitting on its path.
#[cfg(feature = "native")]
pub fn import_reader(arena: &Arena, r: impl Read + Send, len: usize) -> Result<Store<'_>> {
    if len != 0 && len <= 2 * CHUNK {
        return import_serial(arena, r, len);
    }
    let mut im = Importer::new(arena, len);
    let (full_tx, full) = mpsc::sync_channel(READ_AHEAD);
    let (spent, spent_rx) = mpsc::channel();
    thread::scope(|s| {
        s.spawn(move || read_blocks(r, &full_tx, &spent_rx));
        let mut n = 0;
        for block in full {
            let (buf, end): (Vec<u8>, usize) = block?;
            im.lines(&buf[..end], &mut n)?;
            spent.send(buf).ok();
        }
        im.finish_lines(n)
    })
}

/// Without `native` there are no threads, so every input is read on this one.
#[cfg(not(feature = "native"))]
pub fn import_reader(arena: &Arena, r: impl Read + Send, len: usize) -> Result<Store<'_>> {
    import_serial(arena, r, len)
}

#[cfg(feature = "native")]
/// Sends blocks cut at line ends, carrying each partial last line into the next buffer.
fn read_blocks(
    mut r: impl Read,
    full: &mpsc::SyncSender<io::Result<(Vec<u8>, usize)>>,
    spent: &mpsc::Receiver<Vec<u8>>,
) {
    let mut cur = vec![0u8; CHUNK];
    let mut filled = 0;
    loop {
        if filled == cur.len() {
            cur.resize(2 * cur.len(), 0);
        }
        let k = match r.read(&mut cur[filled..]) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                full.send(Err(e)).ok();
                return;
            }
            Ok(k) => k,
        };
        filled += k;
        if k == 0 {
            if filled > 0 {
                full.send(Ok((cur, filled))).ok();
            }
            return;
        }
        if filled < cur.len() {
            continue;
        }
        let Some(p) = memchr::memrchr(b'\n', &cur[..filled]) else {
            continue;
        };
        let tail = filled - (p + 1);
        let mut next = spent.try_recv().unwrap_or_default();
        if next.len() < CHUNK.max(2 * tail) {
            next.resize(CHUNK.max(2 * tail), 0);
        }
        next[..tail].copy_from_slice(&cur[p + 1..filled]);
        if full.send(Ok((replace(&mut cur, next), p + 1))).is_err() {
            return;
        }
        filled = tail;
    }
}

fn import_serial(arena: &Arena, mut r: impl Read, len: usize) -> Result<Store<'_>> {
    let mut im = Importer::new(arena, len);
    let mut buf = vec![0u8; CHUNK];
    let (mut filled, mut n) = (0, 0);
    loop {
        if filled == buf.len() {
            buf.resize(2 * buf.len(), 0);
        }
        let k = match r.read(&mut buf[filled..]) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            k => k?,
        };
        filled += k;
        let end = if k == 0 {
            filled
        } else {
            match memchr::memrchr(b'\n', &buf[..filled]) {
                Some(p) => p + 1,
                None => continue,
            }
        };
        im.lines(&buf[..end], &mut n)?;
        buf.copy_within(end..filled, 0);
        filled -= end;
        if k == 0 {
            break;
        }
    }
    im.finish_lines(n)
}

pub fn import_bytes<'a>(arena: &'a Arena, bytes: &[u8]) -> Result<Store<'a>> {
    if blean::sniff(bytes) {
        return blean::import(arena, bytes);
    }
    let mut im = Importer::new(arena, bytes.len());
    let mut n = 0;
    im.lines(bytes, &mut n)?;
    im.finish_lines(n)
}

/// Imports an export on top of `base`: repeats of its declarations are checked equal and
/// skipped, and the rest follow them, so `own` is where the new declarations start. The base is
/// borrowed exclusively because the two stores mark declarations in the name nodes they share.
pub fn extend<'t, 'a: 't>(
    arena: &'t Arena,
    base: &'t mut Store<'a>,
    bytes: &[u8],
) -> Result<Store<'t>> {
    let base: &'t Store<'t> = base;
    if blean::sniff(bytes) {
        return blean::read(arena, bytes, Some(base))?.finish();
    }
    let mut im = Importer::new(arena, bytes.len()).on(base, bytes.len());
    let mut n = 0;
    im.lines(bytes, &mut n)?;
    im.finish_lines(n)
}

/// Loads `roots` and their imports from `.olean` files on `search`, as a blean export would.
/// Given `targets`, the store holds only their cone, and proofs outside it stay undecoded.
pub fn olean<'a>(
    arena: &'a Arena,
    search: &[PathBuf],
    roots: &[&str],
    targets: Option<&[&str]>,
) -> Result<Store<'a>> {
    let env = match targets {
        None => olean_export::Env::load(search, roots),
        Some(t) => {
            let jobs = std::thread::available_parallelism().map_or(1, usize::from);
            olean_export::Env::load_cone(search, roots, t, jobs, &|_, _| {})
        }
    }
    .map_err(|e| invalid(format!("olean: {e}")))?;
    if let Some(c) = clash(&env) {
        return Err(invalid(format!("{c}, check them apart")));
    }
    export(arena, &env, targets)
}

/// The modules of `env` that no other imports.
pub fn tops(env: &olean_export::Env) -> Vec<usize> {
    let imported: FxHashSet<&str> = env
        .imports
        .iter()
        .flatten()
        .map(|i| i.module.as_str())
        .collect();
    (0..env.modules.len())
        .filter(|&m| !imported.contains(env.modules[m].as_str()))
        .collect()
}

/// Two modules of `env` that declare the same name though nothing imports both. Lean never loads
/// such a pair together, and `env` holds only one of the two declarations.
pub fn clash(env: &olean_export::Env) -> Option<String> {
    let tops = tops(env);
    if tops.len() < 2 {
        return None;
    }
    let mut declared: FxHashMap<_, SmallVec<[usize; 1]>> = FxHashMap::default();
    for m in 0..env.modules.len() {
        for &c in env.module_consts(m) {
            declared.entry(c).or_default().push(m);
        }
    }
    let mut pairs = FxHashMap::default();
    for (c, ms) in declared.iter().filter(|(_, ms)| ms.len() > 1) {
        for (k, &b) in ms.iter().enumerate() {
            for &a in &ms[..k] {
                pairs.insert((a, b), *c);
            }
        }
    }
    let modules = env.modules.iter().enumerate();
    let index: FxHashMap<&str, usize> = modules.map(|(i, m)| (m.as_str(), i)).collect();
    for top in tops {
        if pairs.is_empty() {
            return None;
        }
        let mut seen = vec![false; env.modules.len()];
        let mut todo = vec![top];
        while let Some(m) = todo.pop() {
            if !replace(&mut seen[m], true) {
                let imports = env.imports[m].iter();
                todo.extend(imports.filter_map(|i| index.get(i.module.as_str())));
            }
        }
        pairs.retain(|&(a, b), _| !(seen[a] && seen[b]));
    }
    let (&(a, b), &c) = pairs.iter().min_by_key(|&(&pair, _)| pair)?;
    let (a, b) = (&env.modules[a], &env.modules[b]);
    Some(format!("{a} and {b} both declare {}", env.display(c)))
}

/// Exports every constant of `env` straight into a store.
pub fn from_env<'a>(arena: &'a Arena, env: &olean_export::Env) -> Result<Store<'a>> {
    export(arena, env, None)
}

/// Exports the constants of `env` outside `modules`, which must include every module that
/// imports one of them, so that [`extend_env`] can lay those modules over the store.
pub fn from_env_without<'a>(
    arena: &'a Arena,
    env: &olean_export::Env,
    modules: &[usize],
) -> Result<Store<'a>> {
    let out: FxHashSet<_> = modules.iter().flat_map(|&m| env.module_consts(m)).collect();
    let sink = blean::Records::new(arena, records(env));
    drive(sink, env, false, |ex| {
        env.roots()
            .filter(|c| !out.contains(c))
            .try_for_each(|c| ex.constant(c))
    })
}

/// Exports `modules` of `env` on top of `base`, each referring to what it imports by name, as
/// [`extend`] reads an export. Declarations the base holds are checked equal and skipped.
pub fn extend_env<'t, 'a: 't>(
    arena: &'t Arena,
    base: &'t mut Store<'a>,
    env: &olean_export::Env,
    modules: &[usize],
) -> Result<Store<'t>> {
    let base: &'t Store<'t> = base;
    let sink = blean::Records::on(arena, base);
    drive(sink, env, true, |ex| {
        modules.iter().try_for_each(|&m| ex.module(m))
    })
}

fn export<'a>(
    arena: &'a Arena,
    env: &olean_export::Env,
    targets: Option<&[&str]>,
) -> Result<Store<'a>> {
    let sink = blean::Records::new(arena, records(env));
    drive(sink, env, false, |ex| match targets {
        None => ex.all(),
        Some(t) => t
            .iter()
            .filter_map(|n| env.find_name(n))
            .try_for_each(|c| ex.constant(c)),
    })
}

fn records(env: &olean_export::Env) -> usize {
    env.names.len() + env.levels.len() + env.exprs.len()
}

type Ex<'e, 's, 'a> = olean_export::Exporter<'e, &'s mut blean::Records<'a>>;

fn drive<'a>(
    mut sink: blean::Records<'a>,
    env: &olean_export::Env,
    per_module: bool,
    body: impl FnOnce(&mut Ex<'_, '_, 'a>) -> olean_export::Result<()>,
) -> Result<Store<'a>> {
    let mut ex = if per_module {
        olean_export::Exporter::per_module(env, &mut sink)
    } else {
        olean_export::Exporter::with_sink(env, &mut sink)
    };
    let out = ex
        .meta()
        .and_then(|()| body(&mut ex))
        .and_then(|()| ex.finish());
    if let Err(e) = out {
        sink.fail(invalid(format!("olean: {e}")));
    }
    sink.finish()
}

/// Rejects `target` unless every declaration the checkers reduce by name matches `reference`.
pub fn check_prelude(target: &Store<'_>, reference: &Store<'_>) -> Result<()> {
    prelude::compare(target, reference)
}

/// Rejects `store` if it declares an axiom outside `permitted`.
pub fn check_axioms(store: &Store<'_>, permitted: &[String]) -> Result<()> {
    for d in &store.declars {
        if let Declar::Axiom(i) = d {
            let name = i.name.to_string();
            if !permitted.contains(&name) {
                return Err(invalid(format!("axiom {name} is not permitted")));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[cfg(feature = "native")]
mod tests {
    use super::*;
    use crate::term::expr::Expr;
    use crate::term::level::Level;
    use crate::term::ptr::{ExprPtr, LevelPtr};
    use std::hash::{Hash, Hasher};
    use std::io::Write;

    fn level(l: LevelPtr<'_>) -> String {
        match *l.as_ref() {
            Level::Zero => "0".into(),
            Level::Succ(a, _) => format!("s({})", level(a)),
            Level::Max(a, b, _) => format!("max({},{})", level(a), level(b)),
            Level::IMax(a, b, _) => format!("imax({},{})", level(a), level(b)),
            Level::Param(n, _) => n.to_string(),
        }
    }

    /// A structural fingerprint, since stored hashes depend on addresses.
    fn shape<'a>(e: ExprPtr<'a>, memo: &mut FxHashMap<ExprPtr<'a>, u64>) -> u64 {
        if let Some(&h) = memo.get(&e) {
            return h;
        }
        let mut s = std::hash::DefaultHasher::new();
        match *e.as_ref() {
            Expr::Var { idx, .. } => (0, idx).hash(&mut s),
            Expr::Sort { level: l, .. } => (1, level(l)).hash(&mut s),
            Expr::Const { name, levels, .. } => {
                let ls: Vec<_> = levels.iter().map(|&l| level(l)).collect();
                (2, name.to_string(), ls).hash(&mut s);
            }
            Expr::App { fun, arg, .. } => (3, shape(fun, memo), shape(arg, memo)).hash(&mut s),
            Expr::Lam { ty, body, .. } => (4, shape(ty, memo), shape(body, memo)).hash(&mut s),
            Expr::Pi { ty, body, .. } => (5, shape(ty, memo), shape(body, memo)).hash(&mut s),
            Expr::Let { data: d, .. } => {
                let parts = [d.ty, d.val, d.body].map(|x| shape(x, memo));
                (6, parts, d.nondep).hash(&mut s);
            }
            Expr::Proj { name, idx, e, .. } => {
                (7, name.to_string(), idx, shape(e, memo)).hash(&mut s);
            }
            Expr::NatLit { n, .. } => (8, n.as_ref().to_string()).hash(&mut s),
            Expr::StrLit { s: x, .. } => (9, x.as_ref().s).hash(&mut s),
            Expr::BytesLit { s: x, .. } => (10, x.as_ref().s).hash(&mut s),
            Expr::Local { .. } => unreachable!("exports have no locals"),
        }
        let h = s.finish();
        memo.insert(e, h);
        h
    }

    fn summary(r: Result<Store<'_>>) -> String {
        let mut memo = FxHashMap::default();
        match r {
            Ok(s) => {
                let decls: Vec<_> = s
                    .declars
                    .iter()
                    .map(|d| (d.name().to_string(), shape(d.ty(), &mut memo)))
                    .collect();
                let deps = s.deps.as_ref().map(|d| {
                    let names: Vec<_> = d.names.iter().map(ToString::to_string).collect();
                    (&d.ends, &d.decls, names)
                });
                format!("{:?} {decls:?} {deps:?}", s.stats)
            }
            Err(e) => e.to_string(),
        }
    }

    fn agree(bytes: &[u8], chunks: &[usize]) {
        let mut f = tempfile::NamedTempFile::new().unwrap();
        f.write_all(bytes).unwrap();
        let arena = Arena::new();
        // A zero hint records dependencies whatever the size, as an unsized reader does.
        for hint in [0, bytes.len()] {
            let want = summary(import_serial(&arena, bytes, hint));
            for &chunk in chunks {
                for scanners in 1..=3 {
                    let (arena, file) = (Arena::new(), File::open(f.path()).unwrap());
                    let got = import_lines(&arena, &file, bytes.len(), scanners, chunk, hint);
                    assert_eq!(summary(got), want, "chunk {chunk} scanners {scanners}");
                }
            }
        }
    }

    #[test]
    fn chunked_scan_matches_sequential_reader() {
        let large = include_bytes!("../../tests/fixtures/let/nat-let-fold.ndjson");
        agree(large, &[4096, 65536]);
        let recorded = summary(import_serial(&Arena::new(), &large[..], 0));
        assert!(
            recorded.contains("Some(("),
            "dependencies were not compared"
        );
        let small = include_bytes!("../../tests/fixtures/neutral.ndjson");
        agree(small, &[1, 7, 100, 1 << 20]);
        let mut cut = small.to_vec();
        let mid = cut.len() / 2;
        cut[mid..].iter_mut().take(40).for_each(|b| *b = b'x');
        agree(&cut, &[7, 100, 4096, 1 << 20]);
        agree(&small[..small.len() - 1], &[13]);
    }
}
