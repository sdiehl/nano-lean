<p align="center">
  <img src=".github/logo.png" width="250" height="250" alt="Nano Lean, the tiny Lean kernel that can">
</p>

# nano-lean

A minimalist (but complete) parallel Lean type checker in Rust built on [unbound](https://github.com/sdiehl/unbound), using de Bruijn indices for binders. Designed for checking enormous proofs at the AI frontier.

We built it on NbE (normalization by evaluation), in the Berger and Schwichtenberg tradition which is why it's so fast, because beta reduction is just an environment push and every value remembers its own normal form.

The package provides four binaries:

- [`nl-fast`](src/bin/nl-fast.rs): the main fast typechecker
- [`nl-ref`](src/bin/nl-ref.rs): reference kernel for checking core-syntax files and exports
- [`nl-mutate`](src/bin/nl-mutate.rs): mutation tester that edits an export and diffs every checker's verdict
- [`nl-watch`](src/bin/nl-watch.rs): a fast cached build watch tool for Lake projects

Successfully type-checks all of Mathlib (718k declarations) with 0 errors and 0 timeouts.

To check a Lake project, run this from its root:

```sh
nl-fast check
```

It builds the default targets, reads their `.olean` files directly, and checks them with everything they import on every core. The accepted declarations are recorded in `.lake/nano-lean.accepted`, so the next run only checks what changed. Name modules to check those instead (`nl-fast check MyProject.Main`), and use `--no-build` to check what is already built. Lean 4.26 to 4.38 are supported.

A proof that uses `sorry` still type checks, because `sorry` is an axiom. Use `lake check` (Lean 4.35 on) or `#print axioms` to see which axioms a project rests on.

## Install

Every [release](https://github.com/sdiehl/nano-lean/releases) from 0.6.0 on has binaries for Linux on x86-64 and arm64, and for macOS on arm64. With cargo:

```sh
# Prebuilt binaries
cargo binstall --git https://github.com/sdiehl/nano-lean nano-lean

# From source
cargo install --git https://github.com/sdiehl/nano-lean
```

## GitHub Action

Add this after the step that builds the project to recheck it on every push and pull request:

```yaml
- uses: leanprover/lean-action@v1
- uses: sdiehl/nano-lean@v0.6.0
```

The inputs are `modules`, `directory`, `cache` and `version`, all optional. Accepted declarations are cached between runs. Pull requests read that cache but never write it. The build runs the project's own code on the same machine, so this catches kernel and toolchain bugs, not a pull request that sets out to deceive it.

## Usage

```sh
# Check a Lean export (NDJSON or blean)
nl-fast FILE.ndjson [-j THREADS] [--import-threads N]
nl-fast FILE.blean [-j THREADS]

# Reject an export whose primitives differ from a trusted export of Init
nl-fast --prelude init.blean FILE.blean

# Skip declarations a previous run accepted
nl-fast --cache FILE.accepted FILE.blean

# Check one module over its imports' interfaces, from `olean-export join -m`
nl-fast VIEW.blean [--check-imports]

# Check one declaration straight from oleans, decoding only the proofs it needs
nl-fast --olean Init --declaration Nat.add_comm

# Rebuild and recheck a Lake project on every save, from its root
nl-watch MODULE [-j THREADS]

# Check a core-syntax file
nl-ref examples/core.ltc

# Check an export with the reference kernel, optionally in parallel
nl-ref --export FILE.ndjson
nl-ref --export-parallel JOBS [--memory-mib MIB] FILE.ndjson

# Write a core-syntax file's declarations as an NDJSON export
nl-ref --emit FILE.ltc > FILE.ndjson

# Mutate an export and report checker disagreements, shrinking each finding
nl-mutate [--seed N] [--per-op N] [--op NAME] [--out DIR] FILE.ndjson
```

## Checking Mathlib

Exports come from [olean-export](https://crates.io/crates/olean-export), run inside a Mathlib checkout so `lake env` can find its oleans.

```sh
# Install the exporter
cargo install olean-export

# Fetch Mathlib and its prebuilt oleans (no compile)
git clone --depth 1 https://github.com/leanprover-community/mathlib4 && cd mathlib4
lake exe cache get

# Export Mathlib to a file, then check it
lake env olean-export Mathlib -o mathlib.ndjson
nl-fast mathlib.ndjson

# Or pipe it straight through
lake env olean-export Mathlib -q | nl-fast

# The blean binary format is smaller and faster to load, nl-fast detects it
lake env olean-export Mathlib -f blean -o mathlib.blean
nl-fast mathlib.blean

# Convert an existing export between NDJSON and blean
olean-export convert mathlib.ndjson -o mathlib.blean
```

## Caching

`--cache FILE` skips declarations a previous run accepted and records the new ones. Each declaration is keyed by a hash over its whole dependency closure, so editing a declaration rechecks it and everything that depends on it, and a new checker version starts the file over.

The keys and the file format come from [olean-export](https://github.com/sdiehl/olean-export)'s `key` and `accepted` modules, so other checkers can share one store, each in its own section. With `olean-export --per-module` and `join`, an unchanged module's export can be reused as is too.

```sh
nl-fast --cache mathlib.accepted mathlib.blean
nl-fast --cache mathlib.accepted --cache-audit mathlib.blean  # recheck everything
```

In `nano-lean.toml`, `cache = "mathlib.accepted"` turns it on and `--no-cache` turns it off for one run.

## Configuration

`nl-fast` reads `nano-lean.toml` from the working directory if one exists, or the file given with `--config`. Every key is optional and a flag on the command line overrides it. A relative `prelude` or `cache` path resolves against the file's directory.

```toml
threads = 10
steps = 200000000
arena_mib = 4096
session_mib = 192
table_bits = 11
fallback = false
term_core = false
prelude = "init.blean"
axioms = ["propext", "Classical.choice", "Quot.sound"]
cache = "mathlib.accepted"
cache_audit = false
```

Without the file the defaults are one thread, no prelude check, no axiom restriction and no cache.
Each worker reuses its tables until its session arena exceeds `session_mib` (192 MiB by default).
Lower this threshold to reduce memory use with many workers.

## License

Released under the MIT License. See [LICENSE](LICENSE) for details.
