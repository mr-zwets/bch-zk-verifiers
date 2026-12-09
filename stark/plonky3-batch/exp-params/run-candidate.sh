#!/usr/bin/env bash
# exp-params step 2: one parameter set through the existing generators, end to end.
#   CARGO_TARGET_DIR=<cache>/target X_CACHE=<cache> ./run-candidate.sh NAME 'Z128+cap=5+lb=10+...' [--no-sweep]
# 1. proves 3 transaction-bound M1 statements (the S4/S7 statements 0..2) with the release prover
#    (nice, RAYON_NUM_THREADS=4, one proof at a time), plus a second-seed proof of statement 0;
# 2. grading with onchain/grade-a.mjs (every input standard + consensus, BCHN-adjusted op-cost within the
#    budget, whole-transaction verify, sizes) and the per-phase profile (onchain/profile-a.mjs);
# 3. the rejection sweep onchain/test-a.mjs (1-transaction plan, production statement, layout families)
#    on the S3 case families of statement 0 (full) and of statements 1, 2, the second-seed proof and a
#    baseline-set proof (light). Skipped with --no-sweep (for sets whose valid proof is not accepted).
# Results go to results/NAME/. Proofs and case files stay in $X_CACHE/NAME.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ON=$HERE/../onchain
: "${CARGO_TARGET_DIR:?set CARGO_TARGET_DIR}" "${X_CACHE:?set X_CACHE}"
NAME=$1; SET=$2; SWEEP=${3:-}
B=$CARGO_TARGET_DIR/release/pq-stark-batch-prover
D=$X_CACHE/$NAME; R=$HERE/results/$NAME
mkdir -p "$D/vec" "$D/full" "$D/light" "$D/ovk" "$R"
TAG=$(echo "$SET" | sed 's/+/_/g; s/=//g')

nice node "$ON/gen-statements.mjs" --bin "$B" --set "$SET" --outdir "$D/vec" --count 3 --leaves 0,1073741823 --tag x 2>&1 | grep '^m1-x' | tee "$R/prove.txt"
V0=$D/vec/m1-x-0-$TAG.json
append_s4() {  # copy the statement fields of $2 into the prover vector $1
  node -e '
    const fs = require("fs"); const [f, src] = process.argv.slice(1);
    const raw = fs.readFileSync(f, "utf8"); if (raw.includes("\"s4_outputs\"")) process.exit(0);
    const s = JSON.parse(fs.readFileSync(src, "utf8").replace(/:\s*(\d{16,})/g, ":\"$1\""));
    fs.writeFileSync(f, raw.replace(/\}\s*$/, `,"s4_outputs":${JSON.stringify(s.s4_outputs)},"s4_ctx":"${s.s4_ctx}","s4_leaf":${s.s4_leaf},"s4_wseed":${s.s4_wseed}}\n`));' "$1" "$2"
}
node -e '
  const fs = require("fs");
  for (const f of process.argv.slice(1)) {
    const v = JSON.parse(fs.readFileSync(f, "utf8").replace(/:\s*(\d{16,})/g, ":\"$1\""));
    console.log(`${f.split("/").pop()}: proof ${v.sizes.total} B, prove ${v.prove_ms} ms, peak RSS after prove ${v.peak_rss_kb_after_prove} kB, Plonky3 verify_batch on the decoded bytes: ${v.rust_verify}`);
  }' "$D"/vec/*.json | tee -a "$R/prove.txt"

nice node "$ON/grade-a.mjs" --out "$R/grade-a.json" "$D"/vec/*.json > "$D/grade-a.log" 2>&1 || true
grep -v '^   [A-Z]\|^grade-a' "$D/grade-a.log" | cut -c1-700 > "$R/grade-a.txt" || true
grep '^grade-a\|^   [A-Z]' "$D/grade-a.log" | tee -a "$R/grade-a.txt"
nice node "$ON/profile-a.mjs" "$V0" --out "$R/profile-a.json" > "$R/profile-a.txt" 2>&1 || echo "profile-a: not accepted on the loose VM or failed (see profile-a.txt)"

if [ "$SWEEP" = "--no-sweep" ]; then echo "sweep skipped"; exit 0; fi
C0=$(node -e "console.log(JSON.parse(require('fs').readFileSync('$V0','utf8').replace(/:\s*(\d{16,})/g, ':\"\$1\"')).case)")
nice env RAYON_NUM_THREADS=4 "$B" prove --case "$C0" --set "$SET" --seed 70 --out "$D/ovk/m1-x-0-$TAG-seed2.json" > /dev/null
append_s4 "$D/ovk/m1-x-0-$TAG-seed2.json" "$V0"
if [ "$SET" != "Z128+cap=5" ]; then
  nice env RAYON_NUM_THREADS=4 "$B" prove --case "$C0" --set "Z128+cap=5" --seed 71 --out "$D/ovk/m1-x-0-Z128_cap5.json" > /dev/null
  append_s4 "$D/ovk/m1-x-0-Z128_cap5.json" "$V0"
fi
ln -sf ../vec/m1-x-0-$TAG.json "$D/full/"
for i in 1 2; do ln -sf ../vec/m1-x-$i-$TAG.json "$D/light/"; done
rm -rf "$D/cases"
nice node "$ON/../verifier/gen-cases.mjs" --out "$D/cases" --light-prefix "$D/light/" --light-prefix "$D/ovk/" \
  "$D"/full/*.json "$D"/light/*.json "$D"/ovk/*.json | tail -1
CAPH=$(echo "$SET" | sed -n 's/.*cap=\([0-9]*\).*/\1/p')
nice node "$ON/test-a.mjs" --plan 1tx --layout --cap "${CAPH:-0}" --out "$R/test-a-1tx.json" "$D"/cases/*.json > "$D/test-a-1tx.log" 2>&1 || true
grep -h '^test-a\|^FAIL' "$D/test-a-1tx.log" | cut -c1-600 | tee "$R/test-a.txt"
