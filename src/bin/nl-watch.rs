use clap::Parser;
use nano_lean::fast::{self, Checks, Config, Scope};
use nano_lean::import;
use nano_lean::term::arena::Arena;
use nano_lean::term::intern::Store;
use notify::{Event, RecursiveMode, Watcher};
use olean_export::Env;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::io::{self, ErrorKind, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{self, Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

const POLL: Duration = Duration::from_millis(50);
const DEBOUNCE: Duration = Duration::from_millis(100);
const GRACE: Duration = Duration::from_secs(3);
const CACHE: &str = ".lake/nano-lean.accepted";
const TAIL: usize = 64 << 10;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Rebuild a Lake project on every `.lean` change and recheck it in place, reloading only the
/// modules that changed and skipping declarations the cache records as accepted.
#[derive(Parser)]
#[command(name = "nl-watch")]
struct Cli {
    /// Root modules to build and check
    #[arg(required = true)]
    modules: Vec<String>,
    #[arg(short = 'j', long, value_parser = clap::value_parser!(u16).range(1..=fast::MAX_THREADS))]
    threads: Option<u16>,
    /// Shell command run before each check, `lake build MODULES` by default
    #[arg(long, value_name = "CMD")]
    build: Option<String>,
}

static QUIT: AtomicBool = AtomicBool::new(false);

extern "C" fn quit(_: libc::c_int) {
    QUIT.store(true, Relaxed);
}

fn die(e: impl std::fmt::Display) -> ! {
    eprintln!("nl-watch: {e}");
    process::exit(2)
}

fn relevant(p: &Path) -> bool {
    let hidden = p.components().any(
        |c| matches!(c, Component::Normal(s) if s.to_str().is_some_and(|s| s.starts_with('.'))),
    );
    let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
    !hidden
        && (p.extension().is_some_and(|e| e == "lean")
            || matches!(name, "lakefile.toml" | "lake-manifest.json"))
}

/// Whether a file changed within `POLL`. A dead watcher still waits, so callers cannot spin.
fn changed(rx: &Receiver<()>) -> bool {
    match rx.recv_timeout(POLL) {
        Ok(()) => true,
        Err(RecvTimeoutError::Timeout) => false,
        Err(RecvTimeoutError::Disconnected) => {
            thread::sleep(POLL);
            false
        }
    }
}

fn interrupted(rx: &Receiver<()>) -> bool {
    QUIT.load(Relaxed) || changed(rx)
}

/// The last `cap` bytes of `r`, noting what was dropped and any read error.
fn tail(mut r: impl Read, cap: usize) -> Vec<u8> {
    let mut buf = VecDeque::<u8>::new();
    let mut chunk = [0; 8192];
    let mut dropped = 0;
    let err = loop {
        match r.read(&mut chunk) {
            Ok(0) => break None,
            Ok(n) => {
                buf.extend(&chunk[..n]);
                let over = buf.len().saturating_sub(cap);
                buf.drain(..over);
                dropped += over;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => break Some(e),
        }
    };
    let mut out = Vec::new();
    if dropped > 0 {
        out.extend(format!("[{dropped} earlier bytes dropped]\n").bytes());
    }
    out.extend(buf);
    if let Some(e) = err {
        out.extend(format!("\n[read failed: {e}]\n").bytes());
    }
    out
}

fn drain(r: impl Read + Send + 'static) -> JoinHandle<Vec<u8>> {
    thread::spawn(move || tail(r, TAIL))
}

/// A child in its own process group, so a change can stop everything it started.
struct Job {
    child: Child,
    out: JoinHandle<Vec<u8>>,
    err: JoinHandle<Vec<u8>>,
}

impl Job {
    fn spawn(cmd: &mut Command) -> Self {
        let mut child = cmd
            .process_group(0)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| die(e));
        let out = drain(child.stdout.take().expect("piped stdout"));
        let err = drain(child.stderr.take().expect("piped stderr"));
        Job { child, out, err }
    }

    fn signal(&self, sig: libc::c_int) {
        // SAFETY: plain kill on the group this job leads.
        unsafe { libc::kill(-(self.child.id() as libc::pid_t), sig) };
    }

    /// Waits for the job, or stops it and returns `None` once a file changes.
    fn wait(mut self, rx: &Receiver<()>) -> Option<(ExitStatus, Vec<u8>)> {
        loop {
            match self.child.try_wait() {
                Ok(Some(status)) => return Some((status, self.output())),
                Ok(None) if !interrupted(rx) => {}
                Ok(None) => {
                    self.stop();
                    return None;
                }
                Err(e) => {
                    self.stop();
                    die(e)
                }
            }
        }
    }

    /// Ends a running job early, stopping its whole group gracefully and then by force.
    fn stop(mut self) {
        self.signal(libc::SIGTERM);
        let t = Instant::now();
        while self.child.try_wait().ok().flatten().is_none() && t.elapsed() < GRACE {
            thread::sleep(POLL);
        }
        self.signal(libc::SIGKILL);
        self.child.wait().ok();
    }

    fn output(self) -> Vec<u8> {
        let mut out = Vec::new();
        for (name, h) in [("stdout", self.out), ("stderr", self.err)] {
            out.extend(
                h.join()
                    .unwrap_or_else(|_| format!("\n[{name} reader panicked]\n").into()),
            );
        }
        out
    }
}

fn show(status: &str, out: &[u8]) {
    let mut o = io::stdout().lock();
    write!(o, "\x1b[2J\x1b[H").ok();
    o.write_all(out).ok();
    writeln!(o, "{status}").ok();
    o.flush().ok();
}

/// Waits for a change, then for the burst of events around it to settle.
fn settle(rx: &Receiver<()>) {
    loop {
        if QUIT.load(Relaxed) {
            return;
        }
        match rx.recv_timeout(POLL) {
            Ok(()) => break,
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => die("watcher stopped"),
        }
    }
    while rx.recv_timeout(DEBOUNCE).is_ok() {}
}

enum Cycle {
    Passed,
    Failed,
    Interrupted,
    /// More modules changed than the base leaves out, so it must be built again.
    Rebase,
}

/// What stays loaded between cycles. The base store holds every module outside `based`, which
/// each cycle exports again on top of it. Once a module outside it changes, the base is built
/// again without `hot`, every module that changed so far and those that import them.
struct Watch {
    cli: Cli,
    config: Config,
    checks: Checks,
    search: Vec<PathBuf>,
    env: Option<Env>,
    hot: BTreeSet<String>,
    based: BTreeSet<String>,
    /// Set when the base may hold a constant the environment no longer has.
    stale: bool,
    /// Set by a rebase, whose environment is already current.
    current: bool,
}

impl Watch {
    fn cycle<'b>(
        &mut self,
        rx: &Receiver<()>,
        arena: &'b Arena,
        base: &mut Option<Store<'b>>,
    ) -> Cycle {
        let t = Instant::now();
        if std::mem::take(&mut self.current) {
            return self.checked(rx, arena, base, t);
        }
        show("building...", b"");
        let build = self
            .cli
            .build
            .clone()
            .unwrap_or_else(|| format!("lake build {}", self.cli.modules.join(" ")));
        let Some((status, out)) = Job::spawn(Command::new("sh").args(["-c", &build])).wait(rx)
        else {
            return Cycle::Interrupted;
        };
        if !status.success() {
            show(&format!("build failed in {:.1?}", t.elapsed()), &out);
            return Cycle::Failed;
        }
        show("checking...", b"");
        if let Err(e) = self.load() {
            println!("{e}\nfailed, total {:.1?}", t.elapsed());
            return Cycle::Failed;
        }
        self.checked(rx, arena, base, t)
    }

    fn checked<'b>(
        &mut self,
        rx: &Receiver<()>,
        arena: &'b Arena,
        base: &mut Option<Store<'b>>,
        t: Instant,
    ) -> Cycle {
        let cycle = self.check(rx, arena, base).unwrap_or_else(|e| {
            println!("{e}");
            Cycle::Failed
        });
        match cycle {
            Cycle::Passed => println!("total {:.1?}", t.elapsed()),
            Cycle::Failed => println!("failed, total {:.1?}", t.elapsed()),
            Cycle::Interrupted | Cycle::Rebase => {}
        }
        cycle
    }

    /// Opens or reloads the environment, adding what changed to `hot`.
    fn load(&mut self) -> Result<(), String> {
        let olean = |e: olean_export::Error| format!("olean: {e}");
        match &mut self.env {
            Some(env) => {
                let mut gone: BTreeSet<String> = env.modules.iter().cloned().collect();
                let r = env.reload().map_err(olean)?;
                self.hot.extend(r.modules);
                env.modules.iter().for_each(|m| _ = gone.remove(m));
                // A module gone from the imports leaves its constants behind in the base.
                self.stale |= !gone.is_empty();
            }
            None => {
                let roots: Vec<&str> = self.cli.modules.iter().map(String::as_str).collect();
                let env = Env::open(&self.search, &roots, self.checks.threads).map_err(olean)?;
                self.env = Some(env);
            }
        }
        Ok(())
    }

    fn check<'b>(
        &mut self,
        rx: &Receiver<()>,
        arena: &'b Arena,
        base: &mut Option<Store<'b>>,
    ) -> Result<Cycle, String> {
        let env = self.env.as_ref().expect("loaded before checking");
        let hot = importers(env, &self.hot);
        self.hot.extend(hot.iter().map(|&m| env.modules[m].clone()));
        if base.is_some() && (self.stale || !self.hot.is_subset(&self.based)) {
            self.current = true;
            return Ok(Cycle::Rebase);
        }
        let fresh = base.is_none();
        if fresh {
            *base = Some(import::from_env_without(arena, env, &hot).map_err(|e| e.to_string())?);
            self.based.clone_from(&self.hot);
            self.stale = false;
        }
        let base = base.as_mut().expect("base built");
        let child = Arena::new();
        let store = match import::extend_env(&child, base, env, &hot) {
            Ok(s) => s,
            Err(_) if !fresh => {
                self.stale = true;
                self.current = true;
                return Ok(Cycle::Rebase);
            }
            Err(e) => return Err(e.to_string()),
        };
        fast::release_import_memory(self.checks.threads);
        self.config.admit(&store).map_err(|e| e.to_string())?;
        let path = self.config.cache.as_deref().unwrap_or(Path::new(CACHE));
        let cache = self
            .checks
            .open_cache(&store, path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let from = if fresh { 0 } else { store.own };
        let indices: Vec<u32> = (from..store.declars.len() as u32).collect();
        let stop = AtomicBool::new(false);
        let code = thread::scope(|sc| {
            let run = sc.spawn(|| {
                self.checks
                    .run(&store, &indices, cache.as_ref(), &stop, Scope::default())
            });
            while !run.is_finished() {
                if interrupted(rx) {
                    stop.store(true, Relaxed);
                    break;
                }
            }
            run.join().unwrap_or_else(|p| std::panic::resume_unwind(p))
        });
        let stopped = stop.load(Relaxed);
        if let Some(c) = &cache {
            c.save(path, stopped || !fresh)
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
        Ok(match (stopped, code) {
            (true, _) => Cycle::Interrupted,
            (false, 0) => Cycle::Passed,
            (false, _) => Cycle::Failed,
        })
    }
}

/// The modules of `env` in `changed` or importing one, in load order.
fn importers(env: &Env, changed: &BTreeSet<String>) -> Vec<usize> {
    let index: HashMap<&str, usize> = env
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.as_str(), i))
        .collect();
    let mut hot = vec![false; env.modules.len()];
    for m in 0..hot.len() {
        hot[m] = changed.contains(&env.modules[m])
            || env.imports[m]
                .iter()
                .any(|i| index.get(i.module.as_str()).is_some_and(|&j| hot[j]));
    }
    (0..hot.len()).filter(|&m| hot[m]).collect()
}

/// The search path Lake gives its tools, read once since each `lake` call costs seconds.
fn lake_path() -> Vec<PathBuf> {
    let out = Command::new("lake")
        .args(["env", "printenv"])
        .output()
        .unwrap_or_else(|e| die(format!("lake: {e}")));
    let text = String::from_utf8_lossy(&out.stdout);
    let var = |k: &str| {
        text.lines()
            .find_map(|l| l.strip_prefix(k)?.strip_prefix('='))
    };
    let mut dirs: Vec<PathBuf> = var("LEAN_PATH")
        .map(|p| std::env::split_paths(p).collect())
        .unwrap_or_default();
    dirs.extend(var("LEAN_SYSROOT").map(|r| Path::new(r).join("lib").join("lean")));
    dirs
}

fn main() {
    let cli = Cli::parse();
    let config = Config::load(None).unwrap_or_else(|e| die(e));
    let threads = cli.threads.or(config.threads).map_or_else(
        || thread::available_parallelism().map_or(1, usize::from),
        usize::from,
    );
    let checks = config.checks(threads, false, true);
    // SAFETY: the handler only stores to an atomic.
    unsafe { fast::on_signals(quit) };
    let search = lake_path();
    let mut w = Watch {
        cli,
        config,
        checks,
        search,
        env: None,
        hot: BTreeSet::new(),
        based: BTreeSet::new(),
        stale: false,
        current: false,
    };
    let (tx, rx) = mpsc::channel();
    let mut watcher = notify::recommended_watcher(move |e: notify::Result<Event>| {
        if e.is_ok_and(|e| e.paths.iter().any(|p| relevant(p))) {
            tx.send(()).ok();
        }
    })
    .unwrap_or_else(|e| die(e));
    watcher
        .watch(Path::new("."), RecursiveMode::Recursive)
        .unwrap_or_else(|e| die(e));
    while !QUIT.load(Relaxed) {
        let arena = Arena::new();
        let mut base = None;
        while !QUIT.load(Relaxed) {
            match w.cycle(&rx, &arena, &mut base) {
                Cycle::Passed | Cycle::Failed => settle(&rx),
                Cycle::Interrupted => while rx.recv_timeout(DEBOUNCE).is_ok() {},
                Cycle::Rebase => break,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Breaks(io::Cursor<Vec<u8>>);

    impl Read for Breaks {
        fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
            match self.0.read(b)? {
                0 => Err(io::Error::other("pipe broke")),
                n => Ok(n),
            }
        }
    }

    #[test]
    fn tail_keeps_the_end_and_reports_errors() {
        let input: Vec<u8> = (0..3 * TAIL as u32).map(|i| (i % 251) as u8).collect();
        let out = tail(Breaks(io::Cursor::new(input.clone())), TAIL);
        let head = format!("[{} earlier bytes dropped]\n", 2 * TAIL);
        let end = "\n[read failed: pipe broke]\n";
        assert!(out.starts_with(head.as_bytes()));
        assert!(out.ends_with(end.as_bytes()));
        assert_eq!(&out[head.len()..out.len() - end.len()], &input[2 * TAIL..]);
    }

    #[test]
    fn dead_watcher_does_not_spin() {
        let (tx, rx) = mpsc::channel();
        drop(tx);
        let t = Instant::now();
        assert!(!changed(&rx));
        assert!(t.elapsed() >= POLL);
    }
}
