use clap::{Parser, ValueEnum};
use nano_lean::checker::Limits;
use nano_lean::import::import_bytes;
use nano_lean::mutate::{self, Expect, Operator, Rng};
use nano_lean::term::arena::Arena;
use nano_lean::value_checker::distrust;
use nano_lean::verdict::{Verdict, Verdicts};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    thread,
    time::{Duration, Instant},
};

/// Apply single edits to a valid export and report mutants where the reference
/// kernel, the fast checker and the value core disagree, accept an invalid
/// export, or change verdict under a performance-only edit.
#[derive(Parser)]
#[command(name = "nl-mutate", after_help = AFTER_HELP)]
struct Options {
    #[arg(long, default_value_t = 0)]
    seed: u64,
    /// Mutants tried per operator
    #[arg(long, default_value_t = 50)]
    per_op: usize,
    /// Run a single operator
    #[arg(long, value_name = "NAME")]
    op: Option<Operator>,
    /// Shrink each finding and write it here as a standalone export
    #[arg(long, value_name = "DIR")]
    out: Option<PathBuf>,
    /// Also compare against an external kernel that exits 0 to accept and 1 to reject
    #[arg(long, value_name = "PROGRAM")]
    oracle: Option<PathBuf>,
    /// An argument the oracle gets before the export, such as `--from-export` for leanchecker
    #[arg(
        long,
        value_name = "ARG",
        allow_hyphen_values = true,
        requires = "oracle"
    )]
    oracle_arg: Vec<String>,
    #[arg(value_name = "FILE.ndjson")]
    path: PathBuf,
}

struct Oracle {
    program: PathBuf,
    args: Vec<String>,
    file: PathBuf,
    timeout: Duration,
}

impl Oracle {
    /// Some(true) on accept, Some(false) on reject, None on anything else.
    fn run(&self, lines: &[Value]) -> Option<bool> {
        fs::write(&self.file, mutate::render(lines)).ok()?;
        let mut child = Command::new(&self.program)
            .args(&self.args)
            .arg(&self.file)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        let started = Instant::now();
        loop {
            if let Some(status) = child.try_wait().ok()? {
                return match status.code() {
                    Some(0) => Some(true),
                    Some(1) => Some(false),
                    _ => None,
                };
            }
            if started.elapsed() > self.timeout {
                child.kill().ok();
                child.wait().ok();
                return None;
            }
            thread::sleep(Duration::from_millis(5));
        }
    }

    /// Lean accepts unsafe definitions and recomputes inductive metadata, which nl rejects
    /// by policy, so those operators only count when Lean rejects.
    fn disagrees(&self, op: Operator, lines: &[Value], v: &Verdicts) -> Option<&'static str> {
        let all = v.all();
        let policy = matches!(
            op,
            Operator::Unsafe | Operator::InductiveCount | Operator::InductiveFlag
        ) || quot_blind(lines)
            || literal_unbuilt(v);
        let accepted = all.iter().any(|(_, v)| v.accepted());
        match self.run(lines) {
            Some(true) => (!policy && all.iter().any(|(_, v)| v.rejected()) && !forged(lines))
                .then_some(DISAGREES),
            Some(false) => accepted.then_some(DISAGREES),
            None => accepted.then_some(NO_VERDICT),
        }
    }
}

/// Lean adds `Quot.mk`, `Quot.lift` and `Quot.ind` along with `Quot`, and the oracle drops their
/// entries unread, so it cannot reject an export that declares `Quot` and garbles one of them.
fn quot_blind(lines: &[Value]) -> bool {
    let kinds = |k: &[&str]| {
        let kind = |l: &Value| l["quot"]["kind"].as_str().is_some_and(|s| k.contains(&s));
        lines.iter().filter(|l| kind(l)).count()
    };
    kinds(&["type"]) == 1 && kinds(&["ctor", "lift", "ind"]) != 3
}

/// Lean types a literal by name alone, while nl also needs the constants that build it declared.
fn literal_unbuilt(v: &Verdicts) -> bool {
    [&v.fast, &v.value]
        .iter()
        .all(|v| matches!(v, Verdict::Rejected(s) if s.ends_with("literal before its builtins")))
}

/// Lean reduces a builtin natively by name alone, while nl unfolds one Lean does not ship.
fn forged(lines: &[Value]) -> bool {
    let arena = Arena::new();
    import_bytes(&arena, mutate::render(lines).as_bytes()).is_ok_and(|s| !distrust(&s).is_empty())
}

const DISAGREES: &str = "the oracle disagrees";
const NO_VERDICT: &str = "the oracle gave no verdict on an accepted mutant";

fn judge(
    oracle: Option<&Oracle>,
    op: Operator,
    expect: Expect,
    baseline: &Verdicts,
    mutant: &[Value],
    v: &Verdicts,
) -> Option<&'static str> {
    mutate::finding(expect, baseline, v).or_else(|| oracle?.disagrees(op, mutant, v))
}

/// The oracle is consulted only on a baseline both sides accept. One it cannot judge, or
/// rejects where nl accepts, is an error, so a broken oracle never passes for agreement.
fn oracle_for(
    program: Option<&Path>,
    args: &[String],
    lines: &[Value],
    baseline: &Verdicts,
    timeout: Duration,
) -> Result<Option<Oracle>, &'static str> {
    let Some(program) = program else {
        return Ok(None);
    };
    let o = Oracle {
        program: program.to_path_buf(),
        args: args.to_vec(),
        file: std::env::temp_dir().join(format!("nl-mutate-{}.ndjson", std::process::id())),
        timeout,
    };
    let accepted = baseline.all().iter().any(|(_, v)| v.accepted());
    match o.run(lines) {
        Some(true) if accepted => Ok(Some(o)),
        Some(false) if accepted && forged(lines) => {
            println!("the baseline forges a builtin, so the oracle is not consulted");
            Ok(None)
        }
        Some(false) if accepted => Err("the oracle rejects a baseline nl accepts"),
        Some(_) => {
            println!("nl does not accept the baseline, so the oracle is not consulted");
            Ok(None)
        }
        None => Err("the oracle gave no verdict on the baseline"),
    }
}

const AFTER_HELP: &str =
    "The summary counts verdict signatures per operator: one letter per checker
(reference, fast, value) for Accepted, Rejected, Unsupported or Internal.";

fn main() -> ExitCode {
    let o = Options::parse();
    let ops =
        o.op.map_or_else(|| Operator::value_variants().to_vec(), |op| vec![op]);
    let lines = match fs::read_to_string(&o.path)
        .map_err(|e| e.to_string())
        .and_then(|s| mutate::parse(&s).map_err(|e| e.to_string()))
    {
        Ok(lines) => lines,
        Err(e) => {
            eprintln!("{}: {e}", o.path.display());
            return ExitCode::FAILURE;
        }
    };
    let limits = Limits::default();
    let started = Instant::now();
    let baseline = mutate::check(&lines, limits);
    let budget = started.elapsed() * 10 + Duration::from_secs(1);
    if !baseline.agree() {
        eprint!("baseline disagrees\n{baseline}");
        return ExitCode::FAILURE;
    }
    let oracle = match oracle_for(
        o.oracle.as_deref(),
        &o.oracle_arg,
        &lines,
        &baseline,
        budget * 10,
    ) {
        Ok(oracle) => oracle,
        Err(e) => {
            eprintln!("{}: {e}", o.path.display());
            return ExitCode::FAILURE;
        }
    };
    let oracle = oracle.as_ref();
    let stem = o
        .path
        .file_stem()
        .map_or_else(|| "export".into(), |s| s.to_string_lossy().into_owned());
    let mut rng = Rng::new(o.seed);
    let (mut tried, mut findings, mut declined) = (0, 0, 0);
    let mut tally: BTreeMap<(String, String), usize> = BTreeMap::new();
    for &op in &ops {
        let mut candidates = mutate::mutants(&lines, op);
        while candidates.len() > o.per_op {
            candidates.swap_remove(rng.below(candidates.len()));
        }
        for m in candidates {
            tried += 1;
            let mutant = m.apply(&lines);
            let started = Instant::now();
            let verdicts = mutate::check(&mutant, limits);
            *tally
                .entry((op.to_string(), mutate::signature(&verdicts)))
                .or_default() += 1;
            let slow = m.expect == Expect::Same && started.elapsed() > budget;
            let Some(why) = judge(oracle, op, m.expect, &baseline, &mutant, &verdicts)
                .or(slow.then_some("performance edit exceeded time budget"))
            else {
                if mutate::declined(&verdicts) {
                    declined += 1;
                    println!(
                        "{op}: declined where another accepted ({})\n{verdicts}",
                        m.site()
                    );
                }
                continue;
            };
            findings += 1;
            println!("{op}: {why} ({})\n{verdicts}", m.site());
            if let Some(dir) = &o.out {
                let wanted = mutate::signature(&verdicts);
                let valid = mutate::signature(&baseline);
                let (base, pins) = mutate::shrink(lines.clone(), m.pins(), |c, pins| {
                    let b = mutate::check(c, limits);
                    mutate::signature(&b) == valid
                        && oracle.is_none_or(|o| o.run(c) == Some(true))
                        && {
                            let small = m.at(pins).apply(c);
                            let v = mutate::check(&small, limits);
                            judge(oracle, op, m.expect, &b, &small, &v) == Some(why)
                                && mutate::signature(&v) == wanted
                        }
                });
                let small = m.at(&pins).apply(&base);
                let file = dir.join(format!("{stem}-{op}-{findings}.ndjson"));
                if let Err(e) =
                    fs::create_dir_all(dir).and_then(|()| fs::write(&file, mutate::render(&small)))
                {
                    eprintln!("{}: {e}", file.display());
                    return ExitCode::FAILURE;
                }
                println!("shrunk to {} lines: {}\n", small.len(), file.display());
            }
        }
    }
    for ((op, signature), n) in tally {
        println!("{op:>16} {signature} {n}");
    }
    if let Some(o) = oracle {
        fs::remove_file(&o.file).ok();
    }
    println!("{tried} mutants, {findings} findings, {declined} declined");
    ExitCode::from(u8::from(findings > 0))
}
