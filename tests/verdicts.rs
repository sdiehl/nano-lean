//! Every checker must match the `.verdict` file. Run with `BLESS=1` to regenerate.

#![allow(clippy::unwrap_used, clippy::panic)]

use nano_lean::{
    checker::{Core, Limits},
    emit, parser, verdict,
};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn sources(dir: &str, extension: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut paths: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == extension))
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    paths
}

fn export(path: &Path) -> String {
    let source = fs::read_to_string(path).unwrap();
    if path.extension().is_some_and(|x| x == "ltc") {
        emit::ndjson(&parser::declarations(&source).unwrap()).unwrap()
    } else {
        source
    }
}

#[test]
fn checkers_agree_with_golden_verdicts() {
    let bless = std::env::var_os("BLESS").is_some();
    let mut failed = Vec::new();
    let paths = sources("tests/fixtures", "ndjson")
        .into_iter()
        .chain(sources("tests/fixtures/core", "ltc"));
    for path in paths {
        let verdicts = verdict::check(&export(&path), Limits::default());
        let actual = verdicts.to_string();
        let golden = path.with_extension("verdict");
        if !verdicts.agree() {
            eprintln!("--- {} disagrees\n{actual}", path.display());
            failed.push(path);
        } else if bless {
            fs::write(&golden, &actual).unwrap();
        } else if fs::read_to_string(&golden).ok().as_deref() != Some(&actual) {
            eprintln!("--- {}\n{actual}", golden.display());
            failed.push(golden);
        }
    }
    assert!(
        failed.is_empty(),
        "verdict mismatch (BLESS=1 to update): {failed:?}"
    );
}

#[test]
fn negative_fixtures_reject_in_every_checker() {
    let negative = |p: &PathBuf| {
        let stem = p.file_stem().unwrap().to_string_lossy();
        stem.starts_with("invalid-") || stem.ends_with("-bad")
    };
    let paths = sources("tests/fixtures", "ndjson")
        .into_iter()
        .filter(negative)
        .chain(sources("tests/fixtures/fuzz", "ndjson"));
    let mut failed = Vec::new();
    for path in paths {
        let verdicts = verdict::check(&export(&path), Limits::default());
        if !verdicts.all().iter().all(|(_, v)| v.rejected()) {
            failed.push(format!("{}\n{verdicts}", path.display()));
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn every_rejection_is_shared() {
    let mut failed = Vec::new();
    for path in sources("tests/fixtures/core", "ltc") {
        let source = fs::read_to_string(&path).unwrap();
        let mut accepted = Vec::new();
        for d in parser::declarations(&source).unwrap() {
            accepted.push(d);
            let verdicts = verdict::check(&emit::ndjson(&accepted).unwrap(), Limits::default());
            if !verdicts.agree() {
                failed.push(format!("{}\n{verdicts}", path.display()));
            }
            if !verdicts.reference.accepted() {
                accepted.pop();
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn persistent_sessions_match_fresh_ones() {
    let mut failed = Vec::new();
    let paths = sources("tests/fixtures", "ndjson")
        .into_iter()
        .chain(sources("tests/fixtures/core", "ltc"));
    for path in paths {
        let source = export(&path);
        for core in [Core::Term, Core::Value] {
            let fresh = verdict::each(&source, Limits::default(), core, false);
            let kept = verdict::each(&source, Limits::default(), core, true);
            if fresh != kept {
                failed.push(format!(
                    "{} {core:?}\nfresh: {fresh:?}\nkept: {kept:?}",
                    path.display()
                ));
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}
