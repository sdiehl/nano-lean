#!/bin/sh
# Builds target/release/nl-fast with a profile from checking Init, an export kept as a release asset
# in the arena's format (lean4export 3.1.0, Lean 4.36.0).
# NL_PGO_TRAIN names more exports to train on, separated by spaces.
# Pass the same optional features to training and release builds.
set -eu
features=
for flag in "$@"; do
    case "$flag" in
        --neutral-cache|--closed-prefix) features="${features:+$features,}${flag#--}" ;;
        *) echo "usage: $0 [--neutral-cache] [--closed-prefix]" >&2; exit 2 ;;
    esac
done
set --
if [ -n "$features" ]; then set -- --features "$features"; fi
cd "$(dirname "$0")/.."

TAG=pgo-data-2
SHA=8fd52770281a3416dfd3712a82958a5987cf238bf665c66a56f1b09cd9498c4e
URL=https://github.com/sdiehl/nano-lean/releases/download/$TAG/init.ndjson.gz
FLAGS="-C target-cpu=native -C llvm-args=-align-all-functions=6"

D=target/pgo-data
GZ=$D/init.ndjson.gz
mkdir -p "$D"
sha() { (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1; }
if [ ! -f "$GZ" ] || [ "$(sha "$GZ")" != "$SHA" ]; then
  curl -fsSL "$URL" -o "$GZ"
  [ "$(sha "$GZ")" = "$SHA" ] || { echo "pgo data checksum mismatch" >&2; exit 1; }
  rm -f "$D/init.ndjson"
fi
[ -f "$D/init.ndjson" ] || gzip -dc "$GZ" > "$D/init.ndjson"

HOST=$(rustc -vV | sed -n 's/^host: //p')
PROFDATA=$(rustc --print sysroot)/lib/rustlib/$HOST/bin/llvm-profdata
[ -x "$PROFDATA" ] || PROFDATA=llvm-profdata
RAW=$(mktemp -d "$D/raw.XXXXXX")

RUSTFLAGS="$FLAGS -Cprofile-generate=$PWD/$RAW" cargo build --release --locked --bin nl-fast "$@"
for f in "$D/init.ndjson" ${NL_PGO_TRAIN:-}; do
  target/release/nl-fast -q -j 4 "$f" > /dev/null
done
"$PROFDATA" merge -o "$RAW/merged.profdata" "$RAW"
RUSTFLAGS="$FLAGS -Cprofile-use=$PWD/$RAW/merged.profdata" cargo build --release --locked --bin nl-fast "$@"
