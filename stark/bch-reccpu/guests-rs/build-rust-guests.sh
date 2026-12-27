#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="$DIR/build"
TARGET_DIR="${CARGO_TARGET_DIR:-$DIR/target}"
mkdir -p "$OUT"

cd "$DIR"

echo "Building rust_sha256.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo build --release --bin rust_sha256
cp "$TARGET_DIR/riscv32im-unknown-none-elf/release/rust_sha256" "$OUT/rust_sha256.elf"

echo "Building rust_rollup_compact.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo build --release --bin rust_rollup_batch --features compact
cp "$TARGET_DIR/riscv32im-unknown-none-elf/release/rust_rollup_batch" "$OUT/rust_rollup_compact.elf"

echo "Building rust_rollup_sha256.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo build --release --bin rust_rollup_batch
cp "$TARGET_DIR/riscv32im-unknown-none-elf/release/rust_rollup_batch" "$OUT/rust_rollup_sha256.elf"

echo "Building rust_rollup_p2.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR/opt2" cargo build --release --config profile.release.opt-level=2 --bin rust_rollup_p2
cp "$TARGET_DIR/opt2/riscv32im-unknown-none-elf/release/rust_rollup_p2" "$OUT/rust_rollup_p2.elf"

echo "Building rust_rollup_pq_signed.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR/opt2" cargo build --release --config profile.release.opt-level=2 --bin rust_rollup_pq_signed
cp "$TARGET_DIR/opt2/riscv32im-unknown-none-elf/release/rust_rollup_pq_signed" "$OUT/rust_rollup_pq_signed.elf"

echo "Building rust_private_pool.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo build --release --bin rust_private_pool
cp "$TARGET_DIR/riscv32im-unknown-none-elf/release/rust_private_pool" "$OUT/rust_private_pool.elf"

echo "Building rust_private_rollup.elf ..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo build --release --bin rust_private_rollup
cp "$TARGET_DIR/riscv32im-unknown-none-elf/release/rust_private_rollup" "$OUT/rust_private_rollup.elf"

ls -lh "$OUT"/*.elf
