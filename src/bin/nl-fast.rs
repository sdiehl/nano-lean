use clap::{Parser, value_parser};
use nano_lean::export::ExportError;
use nano_lean::fast::{self, Checks, Config, MAX_THREADS, Scope, TABLE_BITS};
use nano_lean::import::{self, blean};
use nano_lean::term::{arena::Arena, decl::Declar, intern::Store};
use std::collections::HashSet;
use std::io::{self, BufRead, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::Instant;
use std::{fs, process};

const BIG_EXPORT: u64 = 16 << 30;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Check a Lean export (ndjson or blean) with the fast checker.
#[derive(Parser)]
#[command(name = "nl-fast")]
struct Cli {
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

struct Options {
    path: Option<String>,
    olean: Option<Vec<String>>,
    quiet: bool,
    selected: Option<String>,
    only: Option<HashSet<String>>,
    limit: usize,
    import_only: bool,
    check_imports: bool,
    reorder: bool,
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

fn options() -> Options {
    let cli = Cli::parse();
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
    c.cache = cli.cache.or(c.cache).filter(|_| !cli.no_cache);
    Options {
        path: cli.path.filter(|p| p != "-"),
        olean: cli.olean,
        quiet: cli.quiet,
        selected: cli.declaration,
        only: cli.only.as_deref().map(names),
        limit: cli.limit.unwrap_or(usize::MAX),
        import_only: cli.import_only,
        check_imports: cli.check_imports,
        reorder: !cli.no_reorder && cli.limit.is_none(),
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

fn load<'a>(arena: &'a Arena, path: Option<&Path>, threads: usize) -> Store<'a> {
    let imported = match path {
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
    };
    imported.unwrap_or_else(|e| exit_on(&e))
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

fn main() {
    let o = options();
    if o.config.cache.is_some() {
        // SAFETY: the handler only touches atomics and calls _exit.
        unsafe { fast::on_signals(interrupt) };
    }
    let t = Instant::now();
    let arena = Arena::new();
    let mut store = match &o.olean {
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
                &arena,
                &olean_export::search_path(),
                &roots,
                targets.as_deref(),
            )
            .unwrap_or_else(|e| exit_on(&e))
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
            load(&arena, path, threads)
        }
    };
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
    let code = {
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
            let keep = filtered || o.limit != usize::MAX || STOP.load(Relaxed);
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
        code
    };
    // Exiting here skips freeing the store, which is pure teardown cost.
    process::exit(code as i32);
}
