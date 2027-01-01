#![allow(clippy::unwrap_used, clippy::panic)]

use std::{
    io::Write,
    process::{Command, Stdio},
};

#[test]
fn example_runs_from_file() {
    let result = Command::new(env!("CARGO_BIN_EXE_nl-ref"))
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/core.ltc"))
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(String::from_utf8_lossy(&result.stdout).contains("equal"));
}

#[test]
fn bad_stdin_exits_nonzero_with_diagnostic() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_nl-ref"))
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"check Type : Type")
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("command 1: type mismatch"));
}

fn export_command(args: &[&str]) -> (bool, serde_json::Value) {
    let output = Command::new(env!("CARGO_BIN_EXE_nl-ref"))
        .args(args)
        .output()
        .unwrap();
    (
        output.status.success(),
        serde_json::from_slice(&output.stdout).unwrap(),
    )
}

#[test]
fn parallel_export_matches_serial_and_workers_are_partial() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/theorem-reduction.ndjson"
    );
    use sha2::{Digest, Sha256};
    let digest = format!("{:x}", Sha256::digest(std::fs::read(path).unwrap()));
    let (ok, serial) = export_command(&["--export", path]);
    assert!(ok);
    for workers in ["1", "2", "3"] {
        let (ok, parallel) = export_command(&["--export-parallel", workers, path]);
        assert!(ok, "{parallel}");
        assert_eq!(parallel["status"], "checked");
        assert_eq!(parallel["sha256"], digest);
        for field in ["declarations", "expressions", "names", "levels"] {
            assert_eq!(parallel[field], serial[field]);
        }
    }
    let (ok, partial) = export_command(&["--export-shard", path, "0", "2"]);
    assert!(ok);
    assert_eq!(partial["status"], "shard_checked");
    assert!(partial["report"].get("status").is_none());
    for args in [
        vec!["--export-parallel", "0", path],
        vec!["--export-shard", path, "2", "2"],
        vec!["--export-parallel", "2", "/missing/nano-export.ndjson"],
    ] {
        assert!(!export_command(&args).0);
    }
}

#[test]
fn parallel_export_rejects_invalid_declarations_in_each_partition() {
    use serde_json::Value;
    let items: Vec<Value> = include_str!("fixtures/smoke.ndjson")
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let file = tempfile::NamedTempFile::new().unwrap();
    let path = file.path();
    let mut corrupted = 0;
    for index in 0..items.len() {
        if items[index].get("def").is_none() {
            continue;
        }
        let mut data = items.clone();
        data[index]["def"]["value"] = data[index]["def"]["type"].clone();
        std::fs::write(
            path,
            data.iter()
                .map(Value::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        )
        .unwrap();
        assert!(!export_command(&["--export", path.to_str().unwrap()]).0);
        let (ok, result) = export_command(&["--export-parallel", "2", path.to_str().unwrap()]);
        assert!(!ok, "{result}");
        assert_eq!(result["status"], "rejected");
        corrupted += 1;
    }
    assert!(corrupted >= 2);
}

#[test]
fn parallel_memory_budget_stops_workers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/smoke.ndjson");
    let (ok, result) = export_command(&["--export-parallel", "2", "--memory-mib", "1", path]);
    assert!(!ok);
    assert!(
        result["reason"]
            .as_str()
            .unwrap()
            .contains("memory budget exceeded"),
        "{result}"
    );
    assert!(!export_command(&["--export-parallel", "2", "--memory-mib", "0", path]).0);
}

#[test]
fn progress_stays_on_stderr_and_preserves_json_results() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/theorem-reduction.ndjson"
    );
    for enabled in ["1", "0"] {
        let output = Command::new(env!("CARGO_BIN_EXE_nl-ref"))
            .args(["--export-parallel", "2", path])
            .env("NANO_LEAN_PROGRESS", enabled)
            .env_remove("NANO_LEAN_TRACE")
            .output()
            .unwrap();
        assert!(output.status.success());
        let result: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(result["status"], "checked");
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(
            stderr.contains("[progress] complete: 36 declarations checked"),
            enabled == "1"
        );
        assert!(!stderr.contains("assigned_checked"));
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "needs release speed")]
fn deep_conversion_exhausts_budget_without_overflow() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/cli/deep-conversion.ndjson"
    );
    let output = Command::new(env!("CARGO_BIN_EXE_nl-fast"))
        .args(["--declaration", "PrimitiveFixture.hugeAdd"])
        .args(["--steps", "30000000", path])
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.code().is_some(), "{:?}", output.status);
    assert!(
        stdout.contains("hugeAdd unsupported: declaration work budget exhausted"),
        "{stdout}"
    );
}

#[test]
fn fast_checks_every_declaration_and_selected_blocks() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/mutual.ndjson");
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_nl-fast"))
            .args(args)
            .arg(path)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stderr).unwrap()
    };
    assert!(run(&[]).contains(": 7 attempted, 0 failures"));
    assert!(run(&["-j", "2", "--table-bits", "10"]).contains(": 7 attempted, 0 failures"));
    let rec = run(&["--declaration", "Tree.rec"]);
    assert!(
        rec.contains(": 1 attempted, 0 failures") && rec.contains("ind 1"),
        "{rec}"
    );
}

#[test]
fn prelude_rejects_a_forged_primitive() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
    let reference = format!("{dir}/prelude/nat-add.ndjson");
    let run = |target: &str| {
        Command::new(env!("CARGO_BIN_EXE_nl-fast"))
            .args(["--prelude", &reference, target])
            .output()
            .unwrap()
    };
    let forged = run(&format!("{dir}/forged-nat-add.ndjson"));
    assert_eq!(forged.status.code(), Some(1), "{forged:?}");
    assert!(
        String::from_utf8_lossy(&forged.stdout)
            .contains("Nat.add differs from the trusted prelude")
    );
    assert!(run(&reference).status.success());
}

/// Each export proves `False`, or inhabits a literal's type from the literal itself.
#[test]
fn forged_builtins_are_rejected() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/forged");
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let runs: [(&str, &[&str]); 6] = [
            (env!("CARGO_BIN_EXE_nl-fast"), &[]),
            (env!("CARGO_BIN_EXE_nl-fast"), &["--term-core"]),
            (env!("CARGO_BIN_EXE_nl-fast"), &["--fallback"]),
            (env!("CARGO_BIN_EXE_nl-ref"), &["--export"]),
            (env!("CARGO_BIN_EXE_nl-ref"), &["--export-stream"]),
            (env!("CARGO_BIN_EXE_nl-ref"), &["--export-parallel", "2"]),
        ];
        for (bin, flags) in runs {
            let output = Command::new(bin).args(flags).arg(&path).output().unwrap();
            assert_eq!(
                output.status.code(),
                Some(1),
                "{path:?} {flags:?} {output:?}"
            );
        }
    }
}

#[test]
fn config_permits_axioms_and_flags_override_it() {
    let export = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/session-universe-scope.ndjson"
    );
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("nano-lean.toml");
    std::fs::write(&config, "axioms = [\"propext\"]\n").unwrap();
    let run = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_nl-fast"))
            .current_dir(dir.path())
            .args(extra)
            .arg(export)
            .output()
            .unwrap()
    };
    let denied = run(&[]);
    assert_eq!(denied.status.code(), Some(1), "{denied:?}");
    assert!(String::from_utf8_lossy(&denied.stdout).contains("axiom scopeGood is not permitted"));
    assert!(
        run(&["--import-only", "--axioms", "scopeGood,scopeBad"])
            .status
            .success()
    );
    std::fs::write(&config, "steps = 1\nthread = 2\n").unwrap();
    assert_eq!(run(&[]).status.code(), Some(2));
    std::fs::write(&config, "table_bits = 9\n").unwrap();
    assert_eq!(run(&[]).status.code(), Some(2));
}

#[test]
fn fuzzed_exports_reject_without_crashing() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/fuzz");
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let output = Command::new(env!("CARGO_BIN_EXE_nl-fast"))
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{}: {output:?}",
            path.display()
        );
    }
}
