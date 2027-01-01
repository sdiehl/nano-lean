mod check;
mod json;
mod prepass;

use crate::Environment;
use crate::checker::distrusted;
pub use crate::error::ExportError;
use crate::error::{Result, invalid};
use crate::import::import_reader;
use crate::resource::on_stack;
use crate::schema::{META, Ref};
use crate::term::arena::Arena;
use crate::value_checker::distrust;
use prepass::count_uses;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fmt,
    fs::File,
    io::{BufRead, BufReader, Cursor, Read, Seek},
    path::Path,
    rc::Rc,
};

use crate::schema::FLAGS_VERSION;
pub use crate::schema::FORMAT_VERSION;
pub const TRACE_VAR: &str = "NANO_LEAN_TRACE";
const STACK_BYTES: usize = 64 * 1024 * 1024;
const EXPRESSION: &str = Ref::Expr.key();

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Axiom,
    Def,
    Thm,
    Opaque,
    Quot,
    Inductive,
}

impl Kind {
    const ALL: [Self; 6] = [
        Self::Axiom,
        Self::Def,
        Self::Thm,
        Self::Opaque,
        Self::Quot,
        Self::Inductive,
    ];

    fn key(self) -> &'static str {
        match self {
            Self::Axiom => "axiom",
            Self::Def => "def",
            Self::Thm => "thm",
            Self::Opaque => "opaque",
            Self::Quot => "quot",
            Self::Inductive => "inductive",
        }
    }

    fn of(key: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|k| k.key() == key)
    }

    fn has_value(self) -> bool {
        matches!(self, Self::Def | Self::Thm | Self::Opaque)
    }
}

fn current_format(item: &Value) -> bool {
    let v = &item[META]["format"]["version"];
    v == FORMAT_VERSION || v == FLAGS_VERSION
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportReport {
    pub declarations: usize,
    pub expressions: usize,
    pub names: usize,
    pub levels: usize,
}

/// Valid only if every partition succeeds on the same input digest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardReport {
    pub shard: usize,
    pub workers: usize,
    pub assigned: usize,
    pub ordinary: usize,
    pub sha256: String,
    pub report: ExportReport,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Report {
    Checked {
        #[serde(flatten)]
        report: ExportReport,
        #[serde(skip_serializing_if = "Option::is_none")]
        workers: Option<usize>,
        #[serde(skip_serializing_if = "Option::is_none")]
        sha256: Option<String>,
    },
    ShardChecked(ShardReport),
    Rejected {
        reason: String,
    },
    Unsupported {
        reason: String,
    },
}

impl From<ExportReport> for Report {
    fn from(report: ExportReport) -> Self {
        Self::Checked {
            report,
            workers: None,
            sha256: None,
        }
    }
}

impl From<ShardReport> for Report {
    fn from(report: ShardReport) -> Self {
        Self::ShardChecked(report)
    }
}

impl From<ExportError> for Report {
    fn from(e: ExportError) -> Self {
        let reason = e.to_string();
        match e {
            ExportError::Invalid(_) => Self::Rejected { reason },
            ExportError::Unsupported(_) | ExportError::Internal(_) => Self::Unsupported { reason },
        }
    }
}

impl Report {
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Checked { .. } | Self::ShardChecked(_) => 0,
            Self::Rejected { .. } => 1,
            Self::Unsupported { .. } => 2,
        }
    }
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&serde_json::to_string(self).map_err(|_| fmt::Error)?)
    }
}

/// One stderr line per declaration when tracing.
#[derive(Debug, Serialize, Deserialize)]
pub struct Trace {
    pub line: usize,
    pub checked: Option<usize>,
    pub imported: usize,
    pub shard: Option<usize>,
    pub assigned_checked: usize,
    pub kind: String,
    pub name: Option<String>,
}

#[derive(Default)]
struct CheckPlan {
    shard: Option<(usize, usize)>,
    ordinary: usize,
    assigned: usize,
    digest: Sha256,
}

/// The builtins `export` does not define as Lean does, which must not reduce natively.
fn forged(export: impl Read + Send) -> Result<Rc<BTreeSet<String>>> {
    let arena = Arena::new();
    let store = import_reader(&arena, export, 0)?;
    distrust(&store);
    Ok(distrusted(&store))
}

/// Holds the whole export, since a builtin is judged before anything that uses it is checked.
pub fn check_export(mut reader: impl BufRead + Send) -> Result<ExportReport> {
    #[cfg(feature = "profile")]
    let _profile = crate::profile::export();
    let mut export = Vec::new();
    reader.read_to_end(&mut export)?;
    check_with_counts(Cursor::new(export), None)
}

fn open_counted(path: impl AsRef<Path>) -> Result<(BufReader<File>, Option<Vec<u32>>)> {
    let mut reader = BufReader::new(File::open(path)?);
    let counts = count_uses(&mut reader)?;
    reader.rewind()?;
    Ok((reader, counts))
}

pub fn check_export_file(path: impl AsRef<Path>) -> Result<ExportReport> {
    #[cfg(feature = "profile")]
    let _profile = crate::profile::export();
    let (reader, counts) = open_counted(path)?;
    check_with_counts(reader, counts)
}

pub fn check_export_file_shard(
    path: impl AsRef<Path>,
    shard: usize,
    workers: usize,
) -> Result<ShardReport> {
    #[cfg(feature = "profile")]
    let _profile = crate::profile::export();
    if workers == 0 || shard >= workers {
        return Err(invalid("invalid worker partition"));
    }
    let (reader, counts) = open_counted(path)?;
    let mut plan = CheckPlan {
        shard: Some((shard, workers)),
        ..Default::default()
    };
    let report = check_planned(reader, counts, &mut plan)?;
    Ok(ShardReport {
        shard,
        workers,
        assigned: plan.assigned,
        ordinary: plan.ordinary,
        sha256: format!("{:x}", plan.digest.finalize()),
        report,
    })
}

fn check_with_counts(
    reader: impl BufRead + Seek + Send,
    counts: Option<Vec<u32>>,
) -> Result<ExportReport> {
    check_planned(reader, counts, &mut CheckPlan::default())
}

fn check_planned(
    mut reader: impl BufRead + Seek + Send,
    counts: Option<Vec<u32>>,
    plan: &mut CheckPlan,
) -> Result<ExportReport> {
    on_stack(STACK_BYTES, || {
        let forged = forged(&mut reader);
        reader.rewind()?;
        let env = Environment::distrusting(forged.as_ref().cloned().unwrap_or_default());
        let report = check::run(reader, env, counts, plan)?;
        // Without a verdict on its builtins, an export may be rejected but never accepted.
        forged.map(|_| report)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projection_prepass_counts_only_the_structure_expression() {
        let input = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":100,\"str\":{\"pre\":0,\"str\":\"S\"}}\n",
            "{\"ie\":0,\"bvar\":0}\n",
            "{\"ie\":1,\"proj\":{\"typeName\":100,\"idx\":2,\"struct\":0}}\n",
            "{\"ie\":2,\"proj\":{\"typeName\":100,\"idx\":3,\"struct\":0}}\n",
        );
        let counts = count_uses(Cursor::new(input)).unwrap().unwrap();
        assert_eq!(counts, [2, 0, 0]);
        let reclaimed = check_with_counts(Cursor::new(input), Some(counts)).unwrap();
        let stream = check_export(Cursor::new(input)).unwrap();
        assert_eq!(reclaimed, stream);
    }

    #[test]
    fn inductive_prepass_keeps_declaration_roots_alive() {
        let input = include_str!("../../tests/fixtures/inductive-boundaries.ndjson");
        let counts = count_uses(Cursor::new(input)).unwrap().unwrap();
        assert_eq!(counts.len(), 67);
        for root in [6, 17, 36, 45, 46, 50, 62, 66] {
            assert_eq!(counts[root], 1, "declaration root {root}");
        }
        let reclaimed = check_with_counts(Cursor::new(input), Some(counts)).unwrap();
        assert_eq!(reclaimed.declarations, 6);
        assert_eq!(reclaimed, check_export(Cursor::new(input)).unwrap());
    }

    #[test]
    fn primitive_prepass_handles_literals_and_quotient_signature_roots() {
        let input = include_str!("../../tests/fixtures/primitives.ndjson");
        let input = format!("{input}{{\"ie\":465,\"strVal\":\"水🦀\"}}\n");
        let counts = count_uses(Cursor::new(&input)).unwrap().unwrap();
        assert_eq!(counts.len(), 466);
        let reclaimed = check_with_counts(Cursor::new(&input), Some(counts)).unwrap();
        assert_eq!(reclaimed.declarations, 35);
        assert_eq!(reclaimed, check_export(Cursor::new(input)).unwrap());
    }
}
