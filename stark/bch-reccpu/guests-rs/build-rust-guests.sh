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

CHUNK_FLAGS="-C relocation-model=static -C jump-tables=false -C link-arg=-Tlinker_chunk.ld -C link-arg=--gc-sections -C link-arg=--nmagic"

echo "Building rust_rollup_pq_32tx.elf (linker_chunk.ld) ..."
RUSTFLAGS="$CHUNK_FLAGS" CARGO_TARGET_DIR="$TARGET_DIR/chunk_optz" cargo build --release --bin rust_rollup_pq_32tx
cp "$TARGET_DIR/chunk_optz/riscv32im-unknown-none-elf/release/rust_rollup_pq_32tx" "$OUT/rust_rollup_pq_32tx.elf"

echo "Building rust_spv_header_chain.elf (linker_chunk.ld) ..."
RUSTFLAGS="$CHUNK_FLAGS" CARGO_TARGET_DIR="$TARGET_DIR/chunk_opts" cargo build --release --config 'profile.release.opt-level="s"' --bin rust_spv_header_chain
cp "$TARGET_DIR/chunk_opts/riscv32im-unknown-none-elf/release/rust_spv_header_chain" "$OUT/rust_spv_header_chain.elf"

echo "Building rust_rollup_bridge.elf (linker_chunk.ld) ..."
RUSTFLAGS="-C target-feature=+relax $CHUNK_FLAGS" CARGO_TARGET_DIR="$TARGET_DIR/chunk_optz" cargo build --release --bin rust_rollup_bridge
cp "$TARGET_DIR/chunk_optz/riscv32im-unknown-none-elf/release/rust_rollup_bridge" "$OUT/rust_rollup_bridge.elf"

ls -lh "$OUT"/*.elf
