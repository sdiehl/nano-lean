# Changelog

## 0.6.0 (2026-12-28)

- Add `nl-fast check` for Lake projects.
- Add a GitHub Action.
- Attach prebuilt binaries to releases.
- Test `ByteArray` reader bodies before reducing.
- Compute `Nat.pow` on bases 0, 1.
- Reject modules Lean cannot load together.
- Charge long spines to step budgets.
- Add `--paranoid` for self-referential definitions.
- Verify parameter gadgets before stripping them.
- Pin well-founded `Nat` primitives by digest.
- Expand strings unless `String` is Lean's.
- Require builtins before string, byte literals.
- Unfold distrusted primitives in reference fallback.
- Unfold distrusted primitives in `nl-ref`.
- Charge reference kernel spines to budgets.

## 0.5.3 (2026-12-23)

- Reduce binder body sorts in scope.
- Compare shared recursor terms linearly.
- Accept 32-bit bound variable indices.

## 0.5.2 (2026-12-21)

- Bound inductive telescopes by declared arity.

## 0.5.1 (2026-12-21)

- Skip structure eta on parameter mismatch.

## 0.5.0 (2026-12-21)

- Verify `Nat` primitives before native reduction.
- Reject `Nat.pow` beyond any reduction.
- Require `Nat`, `Bool` and `String` to be inductives.
- Memoize unit-like types per declaration.
- Unfold before evaluating native `Nat` operations.
- Read export format 3.2.0 flags in `nl-ref`.
- Project string literals over bytes, as Lean 4.38.
- Charge steps for inductive telescopes.
- Add `flags` to `kernel::InductiveType` (breaking).
- Layer imports on a base store with `import::extend`.
- Recheck only rebuilt modules in `nl-watch`.
- Build the library for `wasm32-wasip1`.
- Gate threads, mimalloc and mmap behind `native`.
- Read blean version 2.
- Bump `olean-export` to 0.10.0.
- Add fuzz targets for blean and NDJSON.

## 0.4.9 (2026-12-20)

- Check byte array literals natively.
- Accept export format 3.2.0 `byteArrayVal`.
- Split `imax` parameters in level comparison.
- Reject nested types indexed by block.
- Bound nested expansion by declared count.
- Remember types that are not unit-like.
- Record pairs inside exhausted argument probes.
- Accept definition groups naming another declaration.

## 0.4.8 (2026-12-14)

- Raise the default worker session size to 192 MiB.
- Perf optimizations

## 0.4.7 (2026-12-06)

- Fix eta for Prop structure majors.
- Bump `olean-export` to 0.9.1.

## 0.4.6 (2026-12-05)

- Check lambda arguments against expected Pi.
- Build with Rust 1.100.0.
- Summaries name given and partial runs.
- Fail `nl-mutate` on a silent oracle.
- Reject negative fixtures in every checker.
- Name `Quot` in the primitives fixture.
- Skip oracle-blind quotient mutants.
- Guard major eta against Prop structures.
- Type inductives in the term core.
- Propagate resource stops from rule derivation.
- Keep stale lossy slots uninitialized.

## 0.4.5 (2026-12-05)

- Train PGO on arena-format Init.
- Compare all Nat primitive arguments.
- Expand `""` without `Char.ofNat`.

## 0.4.4 (2026-11-28)

- Reject Eq.refl without universe parameters.
- Check level counts before instantiating.
- Guard remaining recursions against stack.
- Keep fuzz repros as fixtures.
- Unfold `Nat.log2` like Lean's kernel.

## 0.4.3 (2026-11-26)

- Decide equality with one table probe.
- Merge sorted supports instead of sorting.
- Return cheap exits before the frame.
- Train `scripts/pgo.sh` on `NL_PGO_TRAIN` exports.
- Allow exports without `isReflexive`.
- Accept `Quot` in `Sort (max 1 u)`.
- Add unit-like eta for structures, functions.
- Eta-expand partial constructors and recursors.
- Reduce Nat ops on open terms.
- Shift zero left by huge counts.
- Eta-expand structure majors before reducing.
- Narrow crate-internal visibility.
- Share export errors via `error.rs`.
- Merge big-stack thread helpers.
- Share trust checks across binaries.
- Fold vstats counters into `stat!`.
- Report every table in vstats footprint.
- Derive clap `ValueEnum` for operators.
- Add `--table-bits` to cap memo tables.
- Prefetch and record dependencies off-builder.
- Accept export format 3.2.0.
- Validate declared inductive feature flags.
- Gate projections and eta on flags.
- Decline reference fallbacks on flagged exports.

## 0.4.2 (2026-11-20)

- Import exports over 16 GiB with two threads by default.
- Allow up to 1024 checking threads.
- Return freed memory to the OS above 16 threads.
- Meet earlier unfoldings in lazy delta, fixing `loop-unfolded-once`.
- Add `scripts/pgo.sh`, training on a released Init export.

## 0.4.1 (2026-11-19)

- Hash big `Nat` literals and multiply sparse ones faster.

## 0.4.0 (2026-11-17)

- Check only a module's own declarations in `join -m` views.
- Add `--check-imports` to check imported declarations too.
- Store each big `Nat` literal once, halving memory.
- Hash big `Nat` literals in one pass.
- Skip zero limbs in long by short `Nat` multiplication.
- Raise the default arena budget to 4096 MiB.
- Retry in a fresh session only after a warm one.

## 0.3.3 (2026-11-09)

- Update `olean-export` dependency to latest version.
- Add `--session-mib` to keep worker tables across more declarations.
- Add arena-order Init and Std benches exported with `lean4export`.
- Abort on panic, safe since nothing catches unwinding panics.
- Decode only the selected declarations' cone with `--olean`.
- Overlap export reads with parsing.
- Check large exports near each declaration's dependencies, keeping tables warm.
- Store accepted keys in olean-export's shared accepted format.
- Keep other checkers' sections when saving the cache.
- Test cache keys against olean-export's reference keys.

## 0.3.2 (2026-11-05)

- Intern Pi values built by rule substitution, so deep `List` indexing runs about 12x cheaper.
- Accept recursors that match the ones built from their inductive.
- Check nested inductive blocks natively by expanding nested occurrences.
- Start faster on tiny inputs: one worker per declaration at most, no mimalloc environment scan.
- Keep long sparse environments untrimmed, so shift cascades check about 40% cheaper.
- Give argument probes under cheap heads a smaller budget, so lazy projections check about 35% cheaper.
- Check inductive blocks about a quarter cheaper.

## 0.3.1 (2026-11-03)

- Cut Mathlib checking cost by about a tenth:
  - Hash memo keys once and check projected memo hits with a lockstep environment walk.
  - Memoize Pi codomain instantiation across application spines.
  - Index environment frames directly from node runs.
  - Build applications of up to 16 arguments on the stack.
  - Build runs of application lines straight into the import table.
- Check long beta ladders in near linear time by collapsing deep environment runs into frames.

## 0.3.0 (2026-11-02)

- Check `.olean` files directly with `nl-fast --olean`, importing records straight into the checker.
- Add `nl-watch`, which keeps the environment loaded and rechecks a Lake project on every save.
- Add a content cache of accepted declarations, with `--cache`, `--cache-audit` and `--no-cache`, saved on interrupt.
- Add `--prelude` and `--axioms` to reject untrusted primitives and unexpected axioms.
- Read settings from `nano-lean.toml` or `--config`, and add `--quiet`.
- Cut Mathlib checking cost substantially:
  - Derive reduction rules for hot definitions.
  - Memoize evaluation, including wide applications.
  - Memoize whnf and types on values.
  - Keep bounded tables across declarations.
  - Scan import lines in a single pass.
- Scale cleanly across threads by claiming declarations in contiguous runs.
- Bound value core memory, and enforce pointer and table invariants in release builds.
- Keep `Nat` let values behind a local, as in Lean's kernel.
- Add a memocheck oracle, a weekly mutation campaign, a kernel benchmark suite and new adversarial fixtures.

## 0.2.0 (2026-10-25)

- Reject primitive names like `Nat` or `List` reused with another signature.
- Gate quotient reduction on `Quot` declarations and reject quotient names elsewhere.
- Compare structure names when stuck projections meet, as the reference kernel does.
- Match Lean on oversized `Nat.pow` and `Nat.shiftLeft`, and add `Nat.log2`.
- Decline deep declarations with a stack guard instead of overflowing.
- Bound importer memory and value core probes on large inputs.
- Report rejections over unsupported in the `nl-fast` exit code.
- Accept missing `"all"` groups like the reference loader.
- Strengthen mutation testing with stable shrinking and a `quot-axiom` operator.
- Pin Rust, elan and olean-export, and check Mathlib and corpora in CI.
- Add a Nix flake dev shell.

## 0.1.0 (2026-10-08)

- Initial release.
