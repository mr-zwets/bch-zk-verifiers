#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="$DIR/build"
mkdir -p "$OUT"

CFLAGS=(
    -target riscv32-unknown-none-elf
    -march=rv32im
    -mabi=ilp32
    -nostdlib
    -ffreestanding
    -fno-builtin
    -fno-exceptions
    -fno-asynchronous-unwind-tables
    -fno-jump-tables
    -O2
)

LDFLAGS=(
    -T "$DIR/linker.ld"
    -nostdlib
    --gc-sections
)

clang "${CFLAGS[@]}" -c "$DIR/crt0.S" -o "$OUT/crt0.o"

for prog in fibonacci sha256_preimage rollup_transfer; do
    echo "Building $prog.elf ..."
    clang "${CFLAGS[@]}" -c "$DIR/$prog.c" -o "$OUT/$prog.o"
    ld.lld "${LDFLAGS[@]}" "$OUT/crt0.o" "$OUT/$prog.o" -o "$OUT/$prog.elf"
done

ls -lh "$OUT"/*.elf
