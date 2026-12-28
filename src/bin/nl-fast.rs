use clap::{Args, Parser, Subcommand, value_parser};
use nano_lean::export::ExportError;
use nano_lean::fast::{self, Checks, Config, MAX_THREADS, Scope, TABLE_BITS};
use nano_lean::import::{self, blean};
use nano_lean::lake;
use nano_lean::term::{arena::Arena, decl::Declar, intern::Store};
use olean_export::Env;
use std::collections::HashSet;
use std::io::{self, BufRead, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::Instant;
use std::{fs, process, thread};

const BIG_EXPORT: u64 = 16 << 30;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Check a Lean export (ndjson or blean) with the fast checker.
#[derive(Parser)]
#[command(
    name = "nl-fast",
    version,
    args_conflicts_with_subcommands = true,
    disable_help_subcommand = true
)]
struct Cli {
    #[command(subcommand)]
    project: Option<Project>,
    /// Export to check, or `-` for stdin
    #[arg(conflicts_with = "olean")]
    path: Option<String>,
    /// Check these modules and their imports from `.olean` files on `LEAN_PATH`
    #[arg(long, value_name = "MODULES", value_delimiter = ',')]
    olean: Option<Vec<String>>,
    /// Settings file, `nano-lean.toml` in the working directory by default
    #[arg(long, value_name = "FILE")]
    config: Option<PathBuf>,
    #[arg(short = 'j', long, value_parser = value_parser!(u16).range(1..=MAX_THREADS))]
    threads: Option<u16>,
    /// Threads importing ndjson, one builder plus scanners, and with any scanner one more that
    /// records dependencies. By default 2 for exports over 16 GiB when checking with more than
    /// one thread, otherwise 1, which reads serially
    #[arg(long, value_name = "N", value_parser = value_parser!(u16).range(1..=MAX_THREADS))]
    import_threads: Option<u16>,
    /// Check only this declaration
    #[arg(long, value_name = "NAME")]
    declaration: Option<String>,
    /// Check only the declarations listed one per line in FILE
    #[arg(long, value_name = "FILE")]
    only: Option<String>,
    /// Check at most N declarations
    #[arg(long, value_name = "N")]
    limit: Option<usize>,
    /// Work budget per declaration
    #[arg(long, value_name = "N")]
    steps: Option<u64>,
    #[arg(long, value_name = "MIB")]
    arena_mib: Option<u32>,
    /// Keep a worker's tables until its session arena passes MIB
    #[arg(long, value_name = "MIB")]
    session_mib: Option<u32>,
    /// Cap every lossy memo table at 2^N slots. Smaller tables recompute more but stay in
    /// cache, which can shorten a check that runs a worker on every core
    #[arg(long, value_name = "N", value_parser = value_parser!(u32).range(TABLE_BITS))]
    table_bits: Option<u32>,
    /// Check in export order instead of near each declaration's dependencies
    #[arg(long)]
    no_reorder: bool,
    /// Check what a module view imports too, instead of taking it as given
    #[arg(long)]
    check_imports: bool,
    /// Never unfold a definition that names itself or a later one. It is rejected either way, but
    /// what uses it then fails at once instead of spending its budget. Ignores any cache
    #[arg(long, conflicts_with = "cache")]
    paranoid: bool,
    /// Stop after import
    #[arg(long)]
    import_only: bool,
    #[arg(long)]
    trace: bool,
    /// Print only failures and a summary line
    #[arg(short, long)]
    quiet: bool,
    /// Retry with a reset arena when a declaration exhausts it
    #[arg(long)]
    fallback: bool,
    /// Use the term core instead of the value core
    #[arg(long)]
    term_core: bool,
    /// Reject the export unless its primitives match this trusted export
    #[arg(long, value_name = "FILE")]
    prelude: Option<PathBuf>,
    /// Reject the export if it declares an axiom outside this list
    #[arg(long, value_name = "NAMES", value_delimiter = ',')]
    axioms: Option<Vec<String>>,
    /// Skip definitions and theorems FILE records as accepted, and record new ones
    #[arg(long, value_name = "FILE")]
    cache: Option<PathBuf>,
    /// Ignore the cache set in the config file
    #[arg(long, conflicts_with = "cache")]
    no_cache: bool,
    /// Check every declaration anyway, and fail if the cache records a rejected one as accepted
    #[arg(long)]
    cache_audit: bool,
}

#[derive(Subcommand)]
enum Project {
    /// Build the Lake project in the working directory and check it, skipping declarations an
    /// earlier run accepted
    Check(Check),
}

#[derive(Args)]
struct Check {
    /// Modules to check with their imports, those of the default targets if none are given
    modules: Vec<String>,
    /// Worker threads, one per core by default
    #[arg(short = 'j', long, value_parser = value_parser!(u16).range(1..=MAX_THREADS))]
    threads: Option<u16>,
    /// Check what is already built
    #[arg(long)]
    no_build: bool,
    /// Check every declaration again and record nothing
    #[arg(long)]
    no_cache: bool,
    /// Print only failures and a summary line
    #[arg(short, long)]
    quiet: bool,
}

struct Options {
    path: Option<String>,
    olean: Option<Vec<String>>,
    quiet: bool,
    selected: Option<String>,
    only: Option<HashSet<String>>,
    limit: usize,
    import_only: bool,
    check_imports: bool,
    paranoid: bool,
    reorder: bool,
    /// Keep what the cache records though this run does not reach it
    keep: bool,
    /// Another run follows this one
    again: bool,
    import_threads: Option<usize>,
    config: Config,
    checks: Checks,
}

fn names(file: &str) -> HashSet<String> {
    let text = fs::read_to_string(file).unwrap_or_else(|e| {
        eprintln!("{file}: {e}");
        process::exit(2)
    });
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect()
}

fn die(e: impl std::fmt::Display) -> ! {
    eprintln!("nl-fast: {e}");
    process::exit(2)
}

fn options(cli: Cli) -> Options {
    let mut c = Config::load(cli.config.as_deref()).unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(2)
    });
    c.steps = cli.steps.or(c.steps);
    c.arena_mib = cli.arena_mib.or(c.arena_mib);
    c.session_mib = cli.session_mib.or(c.session_mib);
    c.table_bits = cli.table_bits.or(c.table_bits);
    c.term_core |= cli.term_core;
    c.fallback |= cli.fallback;
    c.cache_audit |= cli.cache_audit;
    c.prelude = cli.prelude.or(c.prelude);
    c.axioms = cli.axioms.or(c.axioms);
    c.cache = cli
        .cache
        .or(c.cache)
        .filter(|_| !cli.no_cache && !cli.paranoid);
    let filtered = cli.declaration.is_some() || cli.only.is_some();
    Options {
        path: cli.path.filter(|p| p != "-"),
        olean: cli.olean,
        quiet: cli.quiet,
        selected: cli.declaration,
        only: cli.only.as_deref().map(names),
        limit: cli.limit.unwrap_or(usize::MAX),
        import_only: cli.import_only,
        check_imports: cli.check_imports,
        paranoid: cli.paranoid,
        reorder: !cli.no_reorder && cli.limit.is_none(),
        keep: filtered || cli.limit.is_some(),
        again: false,
        import_threads: cli.import_threads.or(c.import_threads).map(usize::from),
        checks: c.checks(
            cli.threads.or(c.threads).unwrap_or(1).into(),
            cli.trace,
            cli.quiet,
        ),
        config: c,
    }
}

fn exit_on(e: &ExportError) -> ! {
    println!("{e}");
    process::exit(e.exit_code().into())
}

fn load<'a>(
    arena: &'a Arena,
    path: Option<&Path>,
    threads: usize,
) -> Result<Store<'a>, ExportError> {
    match path {
        Some(p) => import::import_with(arena, p, threads),
        None => {
            let mut stdin = io::stdin().lock();
            if stdin.fill_buf().is_ok_and(blean::sniff) {
                let mut bytes = Vec::new();
                match stdin.read_to_end(&mut bytes) {
                    Ok(_) => import::import_bytes(arena, &bytes),
                    Err(e) => Err(ExportError::Invalid(e.to_string())),
                }
            } else {
                drop(stdin);
                import::import_reader(arena, io::stdin(), 0)
            }
        }
    }
}

/// Set once a signal arrives while checking, so workers stop and the cache is saved.
static STOP: AtomicBool = AtomicBool::new(false);
static CHECKING: AtomicBool = AtomicBool::new(false);

extern "C" fn interrupt(_: libc::c_int) {
    if !CHECKING.load(Relaxed) || STOP.swap(true, Relaxed) {
        // SAFETY: _exit is async-signal-safe.
        unsafe { libc::_exit(130) }
    }
}

/// Checks a Lake project, all modules at once if Lean could load them together and otherwise
/// each one nothing else imports in turn.
fn check(a: Check) -> usize {
    let mut config = Config::load(None).unwrap_or_else(|e| die(e));
    let cache = config.cache.take().unwrap_or_else(|| lake::CACHE.into());
    config.cache = (!a.no_cache).then_some(cache);
    let threads = a.threads.or(config.threads).map_or_else(
        || thread::available_parallelism().map_or(1, usize::from),
        usize::from,
    );
    if !a.no_build {
        lake::build(&a.modules).unwrap_or_else(|e| die(e));
    }
    let named = !a.modules.is_empty();
    let modules = if named {
        a.modules
    } else {
        lake::default_modules().unwrap_or_else(|e| die(e))
    };
    let search = lake::search_path().unwrap_or_else(|e| die(e));
    let open = |roots: &[&str]| {
        Env::load(&search, roots).unwrap_or_else(|e| die(format_args!("olean: {e}")))
    };
    let mut o = Options {
        path: None,
        olean: None,
        quiet: a.quiet,
        selected: None,
        only: None,
        limit: usize::MAX,
        import_only: false,
        check_imports: false,
        paranoid: false,
        reorder: true,
        keep: named,
        again: false,
        import_threads: None,
        checks: config.checks(threads, false, a.quiet),
        config,
    };
    let t = Instant::now();
    let roots: Vec<&str> = modules.iter().map(String::as_str).collect();
    let env = open(&roots);
    let Some(clash) = import::clash(&env) else {
        return run(&o, t, |arena| {
            let store = import::from_env(arena, &env);
            drop(env);
            store
        });
    };
    eprintln!("{clash}, checking each root on its own");
    let tops: Vec<String> = import::tops(&env)
        .into_iter()
        .map(|m| env.modules[m].clone())
        .collect();
    drop(env);
    (o.keep, o.again) = (true, true);
    let mut worst = 0;
    for top in &tops {
        eprintln!("{top}");
        let env = open(&[top]);
        let code = run(&o, Instant::now(), |a| import::from_env(a, &env));
        worst = if worst == 1 || code == 1 {
            1
        } else {
            worst.max(code)
        };
    }
    worst
}

fn main() {
    let mut cli = Cli::parse();
    if let Some(Project::Check(a)) = cli.project.take() {
        process::exit(check(a) as i32);
    }
    let o = options(cli);
    let code = run(&o, Instant::now(), |arena| open(arena, &o));
    process::exit(code as i32);
}

/// Loads what the command line names.
fn open<'a>(arena: &'a Arena, o: &Options) -> Result<Store<'a>, ExportError> {
    match &o.olean {
        Some(roots) => {
            let roots: Vec<&str> = roots.iter().map(String::as_str).collect();
            let targets: Option<Vec<&str>> =
                (o.selected.is_some() || o.only.is_some()).then(|| {
                    o.selected
                        .iter()
                        .chain(o.only.iter().flatten())
                        .map(String::as_str)
                        .collect()
                });
            import::olean(
                arena,
                &olean_export::search_path(),
                &roots,
                targets.as_deref(),
            )
        }
        None => {
            let path = o.path.as_deref().map(Path::new);
            // Scanning helpers cost instructions, so only exports too big to read serially get them.
            let big = || {
                path.and_then(|p| p.metadata().ok())
                    .is_some_and(|m| m.len() > BIG_EXPORT)
            };
            let threads = o
                .import_threads
                .unwrap_or(if o.checks.threads > 1 && big() { 2 } else { 1 });
            load(arena, path, threads)
        }
    }
}

/// Checks the store `open` loads, started at `t`, and returns the exit code.
fn run(
    o: &Options,
    t: Instant,
    open: impl for<'a> FnOnce(&'a Arena) -> Result<Store<'a>, ExportError>,
) -> usize {
    if o.config.cache.is_some() {
        // SAFETY: the handler only touches atomics and calls _exit.
        unsafe { fast::on_signals(interrupt) };
    }
    let arena = Arena::new();
    let mut store = open(&arena).unwrap_or_else(|e| exit_on(&e));
    fast::release_import_memory(o.checks.threads);
    let s = store.stats;
    if !o.quiet {
        eprintln!(
            "import {:.2?} arena {} MiB, {} decls {} exprs {} names {} levels",
            t.elapsed(),
            arena.allocated_bytes() >> 20,
            s.declarations,
            s.expressions,
            s.names,
            s.levels
        );
    }
    o.config.admit(&store).unwrap_or_else(|e| exit_on(&e));
    let own = if o.check_imports { 0 } else { store.own };
    // Reordering moves declarations, so the view's imports are found again by name.
    let given: Vec<_> = store.declars[..own as usize]
        .iter()
        .map(Declar::name)
        .collect();
    if o.paranoid {
        nano_lean::scope::seal(&mut store);
    }
    if o.reorder {
        nano_lean::reorder::reorder(&mut store);
    }
    let mut imported = vec![false; if own > 0 { store.declars.len() } else { 0 }];
    for i in given.iter().filter_map(|n| n.decl_idx()) {
        imported[i as usize] = true;
    }
    if own > 0 && !o.quiet {
        eprintln!("view takes {own} imported declarations as given");
    }
    if o.import_only {
        process::exit(0);
    }
    let filtered = o.selected.is_some() || o.only.is_some();
    let indices: Vec<_> = store
        .declars
        .iter()
        .enumerate()
        .filter(|&(i, d)| {
            imported.get(i) != Some(&true)
                && (!filtered || {
                    let name = d.name().to_string();
                    o.selected.as_ref().is_none_or(|s| name == *s)
                        && o.only.as_ref().is_none_or(|set| set.contains(&name))
                })
        })
        .take(o.limit)
        .map(|(i, d)| match store.blocks.get(&d.name()) {
            Some(b) if filtered => b.start,
            _ => i as u32,
        })
        .collect();
    let mut indices = indices;
    indices.dedup();
    if filtered && indices.is_empty() {
        eprintln!("requested declaration not found");
        process::exit(2);
    }
    let narrowed = filtered || indices.len() < store.declars.len() - own as usize;
    let scope = Scope {
        given: own as usize,
        partial: narrowed.then_some(store.declars.len() - own as usize),
    };
    let cache = o.config.cache.as_deref().map(|p| {
        o.checks.open_cache(&store, p).unwrap_or_else(|e| {
            eprintln!("{}: {e}", p.display());
            process::exit(2)
        })
    });
    CHECKING.store(true, Relaxed);
    let code = o.checks.run(
        &store,
        &indices,
        cache.as_ref().and_then(Option::as_ref),
        &STOP,
        scope,
    );
    if let (Some(p), Some(Some(c))) = (&o.config.cache, &cache) {
        let keep = o.keep || STOP.load(Relaxed);
        match c.save(p, keep) {
            Ok(k) if !o.quiet => {
                eprintln!("cache {} hits, {k} recorded", c.hits.load(Relaxed));
            }
            Ok(_) => {}
            Err(e) => eprintln!("{}: {e}", p.display()),
        }
    }
    if STOP.load(Relaxed) {
        process::exit(130);
    }
    if !o.again {
        // Exiting here skips freeing the store, which is pure teardown cost.
        process::exit(code as i32);
    }
    code
}
