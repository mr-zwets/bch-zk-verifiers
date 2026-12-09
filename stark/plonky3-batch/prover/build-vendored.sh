#!/usr/bin/env bash
# Offline build of the prover from a vendored copy of every dependency (BENCH.md, "Build").
#
#   VENDOR_DIR=<dir> ./build-vendored.sh vendor
#       Copy the 75 dependency crates of Cargo.lock into VENDOR_DIR with `cargo vendor --locked`.
#       cargo checks every crates.io crate against its Cargo.lock checksum and takes Plonky3 at the
#       pinned commit. Needs the crates in the cargo cache, or network. Not needed again afterwards.
#   VENDOR_DIR=<dir> CARGO_TARGET_DIR=<dir> ./build-vendored.sh build
#       Build with an empty CARGO_HOME, --offline --locked, sources replaced by VENDOR_DIR. Source
#       paths are remapped (/vendor, /prover), so the binary does not depend on where the folders are.
#       Prints the SHA-256 of the binary and the compiler version.
#   VENDOR_DIR=<dir> ./build-vendored.sh digest
#       One SHA-256 over the vendored files (names and contents), to compare two vendor folders.
#
# JOBS (default 4) is the cargo job count. Run one build at a time.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${VENDOR_DIR:?set VENDOR_DIR}"
case "$VENDOR_DIR" in /*) ;; *) echo "VENDOR_DIR must be an absolute path" >&2; exit 2 ;; esac
cd "$HERE"
case "${1:-}" in
  vendor)
    cargo vendor --locked --versioned-dirs "$VENDOR_DIR" > /dev/null
    echo "vendored $(ls "$VENDOR_DIR" | wc -l) crates into $VENDOR_DIR"
    ;;
  digest)
    (cd "$VENDOR_DIR" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)
    ;;
  build)
    : "${CARGO_TARGET_DIR:?set CARGO_TARGET_DIR}"
    EMPTY_HOME="$(mktemp -d)"
    trap 'rm -rf "$EMPTY_HOME"' EXIT
    cat > "$EMPTY_HOME/vendor.toml" <<EOF
[source.crates-io]
replace-with = "vendored-sources"

[source."git+https://github.com/Plonky3/Plonky3?rev=0d803737b681774186cd283b1fd2d8e493655c82"]
git = "https://github.com/Plonky3/Plonky3"
rev = "0d803737b681774186cd283b1fd2d8e493655c82"
replace-with = "vendored-sources"

[source.vendored-sources]
directory = "$VENDOR_DIR"
EOF
    CARGO="$(command -v cargo)"
    RUSTFLAGS="--remap-path-prefix=$VENDOR_DIR=/vendor --remap-path-prefix=$HERE=/prover" CARGO_HOME="$EMPTY_HOME" \
      nice "$CARGO" build --release --offline --locked -j"${JOBS:-4}" --config "$EMPTY_HOME/vendor.toml"
    sha256sum "$CARGO_TARGET_DIR/release/pq-stark-batch-prover"
    rustc -Vv | grep -E '^(rustc|host|LLVM)'
    ;;
  *)
    echo "usage: VENDOR_DIR=<dir> [CARGO_TARGET_DIR=<dir>] $0 vendor|build|digest" >&2
    exit 2
    ;;
esac
