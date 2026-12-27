//! What the drivers ask Lake about the project in the working directory.

use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{env, fs, process};

/// Where a project's accepted declarations are recorded unless the config file says otherwise.
pub const CACHE: &str = ".lake/nano-lean.accepted";

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Lakefile {
    #[serde(default)]
    default_targets: Vec<String>,
    #[serde(default, rename = "lean_lib")]
    libs: Vec<Target>,
    #[serde(default, rename = "lean_exe")]
    exes: Vec<Target>,
}

#[derive(Deserialize)]
struct Target {
    name: String,
    root: Option<String>,
}

/// `lake` with what it logs left on stderr, returning its stdout.
fn lake(args: &[&str]) -> Result<String, String> {
    let out = Command::new("lake")
        .args(args)
        .stderr(Stdio::inherit())
        .output()
        .map_err(|e| format!("lake: {e}"))?;
    if !out.status.success() {
        return Err(format!("lake {} failed", args.join(" ")));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The search path Lake gives its tools, read once since each `lake` call costs seconds.
pub fn search_path() -> Result<Vec<PathBuf>, String> {
    let text = lake(&["env", "printenv"])?;
    let var = |k: &str| {
        text.lines()
            .find_map(|l| l.strip_prefix(k)?.strip_prefix('='))
    };
    let mut dirs: Vec<PathBuf> = var("LEAN_PATH")
        .map(|p| env::split_paths(p).collect())
        .unwrap_or_default();
    dirs.extend(var("LEAN_SYSROOT").map(|r| Path::new(r).join("lib").join("lean")));
    Ok(dirs)
}

/// Builds `modules`, or the default targets without any.
pub fn build(modules: &[String]) -> Result<(), String> {
    let status = Command::new("lake")
        .arg("build")
        .args(modules)
        .status()
        .map_err(|e| format!("lake: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err("lake build failed".into())
    }
}

/// The project's configuration as TOML, which Lake translates a `lakefile.lean` to.
fn lakefile() -> Result<Lakefile, String> {
    let read = |p: &Path| {
        let text = fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        toml::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
    };
    if !Path::new("lakefile.lean").exists() {
        return read(Path::new("lakefile.toml"));
    }
    let out = env::temp_dir().join(format!("nano-lean-{}.toml", process::id()));
    lake(&["translate-config", "toml", &out.to_string_lossy()])?;
    let config = read(&out);
    fs::remove_file(&out).ok();
    config
}

/// A name without the quotes Lean puts around parts that are not identifiers.
fn bare(name: &str) -> String {
    name.replace(['«', '»'], "")
}

/// The modules of the default targets: all of a library's and the root of an executable.
pub fn default_modules() -> Result<Vec<String>, String> {
    let config = lakefile()?;
    let (mut libs, mut modules) = (Vec::new(), Vec::new());
    for t in config.default_targets.iter().map(|t| bare(t)) {
        if config.libs.iter().any(|l| bare(&l.name) == t) {
            libs.push(format!("{t}:modules"));
        } else if let Some(e) = config.exes.iter().find(|e| bare(&e.name) == t) {
            modules.push(e.root.as_deref().map_or(t, bare));
        } else {
            eprintln!("default target {t} is not a library or executable, skipping it");
        }
    }
    if !libs.is_empty() {
        let mut args = vec!["query"];
        args.extend(libs.iter().map(String::as_str));
        modules.extend(lake(&args)?.lines().map(bare));
    }
    if modules.is_empty() {
        return Err("no default targets to check, name the modules".into());
    }
    Ok(modules)
}
