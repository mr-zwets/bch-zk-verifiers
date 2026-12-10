#!/usr/bin/env bash
# Benchmark interface (BENCH.md): acceptance of the trees T0/T1 and of the `stmt` mode, determinism,
# prove time and peak memory. Writes bench-report/. One heavy job at a time, under nice.
#
#   BIN=<prover binary> BENCH_CACHE=<scratch dir> AIR8_REF_DIR=<bench>/research/pq-stark/design-t8 ./gen-bench.sh
#
#   BIN            the binary to test (./build-vendored.sh build, or cargo build --release --offline)
#   BENCH_CACHE    scratch folder for the vectors (not committed)
#   AIR8_REF_DIR   zk-verifier-bench research/pq-stark/design-t8 (air8_ref.py), for the Python check
#   SETS           parameter sets, default "Z128 Z128+cap=3 Z128+cap=5 Z128+cap=7"
#   DET_THREADS    thread counts of the determinism check, default 1,2,4,6
#   TIME_THREADS   thread counts of the time and memory measurement, default 1,6
#   RAYON_NUM_THREADS  threads of every other step, default 4
# The CTX check against ../onchain/ctx.mjs runs only if libauth is installed at the repo root.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${BIN:?set BIN}" "${BENCH_CACHE:?set BENCH_CACHE}" "${AIR8_REF_DIR:?set AIR8_REF_DIR}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
SETS="${SETS:-Z128 Z128+cap=3 Z128+cap=5 Z128+cap=7}"
C="$BENCH_CACHE"; R="$HERE/bench-report"
mkdir -p "$R" "$C/vec" "$C/full" "$C/vk" "$C/cases" "$C/regen" "$C/measure"
tag() { echo "$1" | tr '+' '_' | tr -d '='; }

# 0. the binary under test
{ echo "sha256 $(sha256sum < "$BIN" | cut -d' ' -f1)"; echo "bytes $(stat -c %s "$BIN")"; rustc -V; "$BIN" version; } > "$R/binary.txt"

# 1. the trees: T0 (benchmark) and T1 (the other tree); self-check over all 1,024 notes
"$BIN" tree --tree 0 --out "$R/tree-T0.json"
"$BIN" tree --tree 1 --out "$R/tree-T1.json"
"$BIN" tree --tree 0 --notes --out "$C/tree-T0-notes.json" 2> /dev/null
"$BIN" tree --tree 1 --notes --out "$C/tree-T1-notes.json" 2> /dev/null

# 2. statements: per set, four notes of T0 (one per example outputs profile), the same statement with a
#    second zk seed, and note 17 of T1. Each run also writes the full vector and the verifying-key data.
stmt() { nice "$BIN" stmt "$@" 2>> "$C/stmt.log"; }
: > "$C/stmt.log"
for set in $SETS; do
  t="$(tag "$set")"
  "$BIN" vk --set "$set" --out "$C/vk/$t.json"
  i=0
  for note in 17 300 512 1023; do
    stmt --tree 0 --note $note --outputs "$HERE/examples/outputs-profile$i.json" --zk-seed $((400 + i)) --set "$set" \
      --index $i --profile $i --out "$C/vec/t0-$note-$t.json" --full-out "$C/full/t0-$note-$t.json" --vk-out "$C/vk/$t-from-stmt.json"
    cmp "$C/vk/$t.json" "$C/vk/$t-from-stmt.json"
    i=$((i + 1))
  done
  stmt --tree 0 --note 17 --outputs "$HERE/examples/outputs-profile0.json" --zk-seed 900 --set "$set" \
    --out "$C/vec/t0-17-seed2-$t.json" --full-out "$C/full/t0-17-seed2-$t.json"
  stmt --tree 1 --note 17 --outputs "$HERE/examples/outputs-profile0.json" --zk-seed 400 --set "$set" \
    --out "$C/vec/t1-17-$t.json" --full-out "$C/full/t1-17-$t.json"
  # ZK: a second seed must give another proof of the same statement
  if [ "$(python3 -c "import json,sys; print(len({json.load(open(f))['proofSha256'] for f in sys.argv[1:]}))" \
        "$C/vec/t0-17-$t.json" "$C/vec/t0-17-seed2-$t.json")" != 2 ]; then
    echo "the second zk seed gave the same proof ($set)" >&2; exit 1
  fi
done
grep -c ' -> OK$' "$C/stmt.log" | sed 's/^/stmt runs with self-check OK: /' | tee "$R/statements.txt"

# 3. independent rebuild of both trees and of every vector's statement (Python, air8_ref.py's Poseidon2)
nice python3 "$HERE/bench-crosscheck.py" "$AIR8_REF_DIR" --tree "$C/tree-T0-notes.json" --tree "$C/tree-T1-notes.json" "$C"/vec/*.json \
  | sed "s|$C/||" | tee "$R/crosscheck.txt" | tail -1

# 4. every proof again from its file: Rust (verifying key rebuilt, verify_batch) and the JS reference verifier
nice "$BIN" check "$C"/full/*.json 2>&1 | sed "s|$C/||" | tee "$R/rust-check.txt" | tail -1
(cd "$HERE/../verifier" && nice node verify-batch.mjs --trace "$C"/full/*.json) | sed "s|$C/||" | tee "$R/js-check.txt" | tail -1

# 5. statement-level rejections: an honest proof against a statement it was not made for
first="$(tag "${SETS%% *}")"
for set in $SETS; do
  t="$(tag "$set")"; other="$first"; [ "$t" = "$first" ] && other="$(tag "$(echo $SETS | cut -d' ' -f2)")"
  python3 "$HERE/bench-statement-cases.py" --base "$C/full/t0-17-$t.json" --same-note-t1 "$C/full/t1-17-$t.json" \
    --other-note "$C/full/t0-512-$t.json" --other-set "$C/full/t0-17-$other.json" --out "$C/cases/stmt-$t.json"
done > "$R/statement-cases.txt"
nice "$BIN" check "$C"/cases/*.json 2>&1 | sed "s|$C/||" >> "$R/statement-cases.txt"
(cd "$HERE/../verifier" && nice node verify-batch.mjs "$C"/cases/*.json) | sed "s|$C/||" >> "$R/statement-cases.txt"
grep 'cases,' "$R/statement-cases.txt"

# 6. CTX against the JS definition the on-chain block is tested with (needs libauth)
if [ -d "$HERE/../../../node_modules/@bitauth/libauth" ]; then
  node "$HERE/bench-ctx-check.mjs" "$C"/vec/*.json | sed "s|$C/||" | tee "$R/ctx-check.txt" | tail -1
else
  echo "skipped: libauth is not installed at the repo root" | tee "$R/ctx-check.txt"
fi

# 7. the committed vectors of the older cases, regenerated with this binary
nice python3 "$HERE/regen-check.py" "$BIN" --allow-unstable --tmp "$C/regen" --report "$R/regen-check.json" | tail -1

# 8. determinism across thread counts, prove time and peak memory per set
nice python3 "$HERE/bench-measure.py" "$BIN" --sets "$(echo $SETS | tr ' ' ',')" --det-threads "${DET_THREADS:-1,2,4,6}" \
  --time-threads "${TIME_THREADS:-1,6}" --tmp "$C/measure" --out "$R/measure.json" | tee "$R/measure.txt" | tail -1
