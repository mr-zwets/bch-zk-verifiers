# exp-params: parameter sweep for the M1 "private spend" verifier, layout a′

Date: 2026-12-09. Branch `wip/exp-params`. Research only. Nothing here is registered in the benchmark.

Question: which parameter sets keep at least 128 bits under the existing accounting and make the
1-transaction layout a′ smaller under today's rules? Candidates E1 (queries against query PoW), E2
(rate 2^-10) and E4 (Merkle cap, fold arity, final-polynomial length) of the 2026-12-09 research scan.

No verifier logic was changed. The generator (`onchain/gena.mjs`, `genn.mjs`), the model and the
prover are untouched. Changed: parameter sets (prover `--set` overrides that already existed) and
options of the grading and sweep scripts (see "Script changes").

## Result

Baseline: Z128 cap 5, 12 inputs, 98,690 B, worst input 91.0% of its op-cost budget.

| | set (rate, queries, PoW query/commit/batch, cap, FRI) | λ_IOP (binding round) | inputs | tx bytes | vs baseline | worst input, % of budget | accepted | rejection sweep | prover time | prover peak RSS |
|---|---|---|--:|--:|--:|--:|---|---|--:|--:|
| baseline (control, re-run) | 2^-9, Q 24, 24/2/20, cap 5, one arity-8 fold, final 2^8 | 128.06 (fold) | 12 | 98,690 | 0 | 90.86 (QRY) | 3/3 | 751 cases, 0 unexpected | 1.3–4.3 s | 1.09 GB |
| **A** rate 2^-10 (E2) | 2^-10, Q 21, 25/10/20, cap 5, same FRI shape | 128.16 (query) | 11 | **92,928** | −5,762 (−5.8%) | 87.80 (QRY) | 3/3 | 844 cases, 0 unexpected | 2.6–2.8 s | 2.17 GB |
| **B** rate 2^-12 | 2^-12, Q 18, 23/13/23, cap 5, same FRI shape | 128.52 (query) | 10 | **88,741** | −9,949 (−10.1%) | 83.11 (QRY) | 3/3 | 844 cases, 0 unexpected | 8.3–9.3 s | 8.66 GB |
| **C** rate 2^-12, cap 4, Q 17 | 2^-12, Q 17, 28/15/24, cap 4, same FRI shape | 128.04 (query) | 10 | **85,691** | −12,999 (−13.2%) | **99.61–99.95** (the 2-query QRY input) | 16/16 | 678 cases, 0 unexpected | 9.4–28.4 s (median 13.8 s) | 8.66 GB |
| D arity 16, final 2^7 | 2^-12, Q 17, 28/14/24, cap 5, one arity-16 fold, final 2^7 | 128.04 (query) | 10 | 85,379 | — | FIN needs 135.5% | **0/3** | not meaningful (valid proofs rejected) | 9.7–26 s | 8.66 GB |
| E1 one query fewer | 2^-9, Q 23, 26/10/20, cap 5, same FRI shape | 128.03 (query) | 12 | 95,901 | — | 2-query QRY needs 113.8% | **0/3** | not run | 1.2–2.4 s | 1.08 GB |

- **B is the robust result:** 88,741 B, 10 inputs, every input at or below 83.1%. Two QRY inputs fewer than the baseline.
- **C is smaller but fragile.** All 16 statements were accepted, but the 2-query input used 5,269,640–5,287,815
  op-cost of a 5,290,400 budget. The spread between proofs (18,175) is larger than the smallest margin (2,585).
  Some proofs will not fit. A prover would have to re-prove with fresh randomness until the last input fits.
  Do not treat 85,691 B as a clean entry without a larger sample and a BCHN run.
- **A is the cheap step:** 92,928 B, 11 inputs, prover 2.2 GB.
- **E1 fails in this layout.** See below.

"Accepted" is `grade-a.mjs`'s criterion: every input accepted on libauth BCH 2026 standard and consensus,
BCHN-adjusted op-cost (libauth + `OP_DEFINE` body bytes) within (41 + unlocking) × 800, whole-transaction
verification, transaction at most 100,000 B. Hash iterations: at most 782 on any input, and no input of an
accepted set above 22% of its limit (`grade-a.json`, `hashIters` / `iterLimit`).

## Why the failures fail

A QRY input has a fixed cost of about 3.1M op-cost (α′ ladder and row keys 1.40M, final-polynomial unpack
1.26M, entry and cleanup) plus about 0.99M per query (measured: 3 queries 6.07M, 2 queries 5.09M at rate 2^-9).
Its budget grows only with its bytes. So a QRY input with fewer than 3 queries does not pay for its fixed cost:

- **E1 (Q 23, plan 3×7 + 2).** The 2-query input is 5,548 B, budget 4,471,200. It needs 5,087,133
  (`results/E1-lb9-q23/profile-a.txt`, loose VM). 113.8%. No parameter fixes this at rate 2^-9: lowering
  the cap makes the input larger but the transaction too (calculator: cap 3 gives 98,729 B and still 104%).
  Padding the input would need a script change, and about 770 B of pad would eat a quarter of the gain.
- **Q must be a multiple of 3 at rates 2^-9 to 2^-11** for the same reason. That is why the useful sets are
  Q 21 (rate 2^-10) and Q 18 (rate 2^-12), and why rate 2^-11 gains nothing (Q 19 and 20 fail, Q 21 is
  larger than A).
- **C** works only because rate 2^-12 with cap 4 makes one query 3,286 B, so the 2-query input's budget
  (5,290,400) just covers its cost. Cap 5 at the same rate gives 5,086,400: too little (estimate 103.8%).
- **D (final polynomial 2^7).** The FIN input shrinks to 3,369 B (budget 2,728,000) but its cost does not
  shrink: 3,696,046, of which 3.10M is the A sums over the 94 opened values. Every shape with a final
  polynomial below 2^8 fails on FIN in this layout. The QRY inputs of D were fine (72–88%). A final
  polynomial of 2^9 does not fit one push (12,288 B). So the built shape (final 2^8, one arity-8 fold) is
  the only one that passes with parameter changes alone.

## Step 1: calculator table

`sweep.py` imports the Track 8 calculator (`params8.py`, `bytes8.py`, zk-verifier-bench at `8ed7cb1`) and does
not copy or change it. For each shape (rate 2^-8 … 2^-14, max fold arity 2 … 16, final length 2^3 … 2^9,
cap 3 … 7) and each Q it finds the smallest PoW per site that brings every round to 128 bits for some m in
3..24, with at most 28 bits per site and OOD PoW 0. ALI and DEEP must reach 128 without PoW. The final set is
checked again with `params8.soundness()`. Output: `sweep-table.md` (tables 0, A, B, C) and `sweep.json` (759 rows).

The byte model of layout a′ in `sweep.py` reproduces the baseline exactly (98,690 B). Predicted against
measured: A 93,004 / 92,928; B 88,854 / 88,741; C 85,821 / 85,691; E1 95,913 / 95,901. The model is high by
12–130 B because the code blobs shrink a little with fewer queries.

The op-cost column of the tables is an estimate. It was calibrated on the measured runs after they were
done (constants in `sweep.py`, `OPC`), so for the measured rows it is a fit, not a prediction.

What the calculator says, in short:

- **Rate is the lever.** Each halving of the rate adds 0.5 bit per query and 128 B per query (4 trees, one
  more level each). Commit and batch PoW must rise by about 3.5 bits per step (fold term: 126.06 raw at
  2^-9, 115.6 at 2^-12). All sites stay at or below 28 bits up to rate 2^-14.
- **Queries against query PoW (E1)** only helps when the new Q is a multiple of the per-input count.
- **Cap height (E4).** Cap 5 is the byte optimum when all QRY inputs are full. Cap 6 and above do not fit:
  HEAD would be 10,550 B. Cap 4 costs 256 B more than cap 5 at Q 18, but buys budget for a 2-query input (C).
- **Fold arity and final length (E4).** No shape other than the built one passes (FIN op-cost, FIN size,
  or more bytes per query).
- **Not run, best on paper:** rate 2^-13, cap 4, Q 16, PoW 27/14/24, two queries per QRY input (2×8):
  84,682 B predicted, 12 inputs, estimated 97% on every QRY input. Rate 2^-14 gives nothing better (86,730 B).

## Step 2: what was run

Per candidate (`run-candidate.sh`): 3 transaction-bound statements (the S4/S7 statements 0–2; 16 for C),
proved by the release prover at the Plonky3 pin; `grade-a.mjs`; `profile-a.mjs`; then `test-a.mjs`
(1-transaction plan, production statement, with the layout families) on the S3 case families of statement 0
(full), statements 1 and 2, a second-seed proof and a baseline-set proof (light). Every sweep case needs the
same verdict from the chain, the a′ model and the JS reference verifier. Plonky3's `verify_batch` accepted
every proof after decoding (`results/*/prove.txt`).

`results/asbuilt.txt` recomputes λ from the VK data of each real vector with the calculator's own as-built
functions. All six sets: gate met, model shape equal to the exported shape.

Files: `results/<candidate>/{prove.txt, grade-a.txt, grade-a.json, profile-a.txt, profile-a.json, test-a.txt,
test-a-1tx.json}`; `vectors/` holds statement 0 of A, B, C, D and E1 so they can be re-graded without the prover.

## Limits of this measurement

- 3 statements per candidate (16 for C), not the 24 of the S7 run. Sizes do not depend on the statement.
- Sweeps: the 1-transaction production sweep only. The 2-transaction sweep and the harness sweep on S3 case
  files were not run. `grade-a.mjs` did grade the 2-transaction plan (A, B, C accepted; totals in `grade-a.txt`).
- Op-cost is libauth 3.1.0-next.8 (unpatched) plus the `OP_DEFINE` body bytes. No BCHN node was run.
  For C that matters: its margin is 0.05%.
- Prover time is one run per proof on 4 threads, on a machine shared with other jobs. It includes grinding,
  whose time varies (C grinds 28 bits at the query site). Peak RSS is the prover's own figure.
- **Rate 2^-13 and 2^-14 were not proved.** Memory doubles per step (1.09, 2.17, 4.33, 8.66 GB measured for
  2^-9 … 2^-12), so 2^-13 needs about 17 GB. The machine had 12–17 GB available. The 84,682 B row is a
  calculator prediction with an estimated op-cost.
- D is the first run of an arity-16 fold in layout a′. The model and the reference accepted its valid proofs;
  the chain rejected them for op-cost only. Its sweep output is kept as the record of the failure.

## Soundness notes (parameter changes only)

- Every acceptance-affecting value is still owned where it was: the parameter set is verifying-key data
  (`set` in the vector → `vkxA`), and the generator derives the FRI schedule, cap lengths and PoW checks from it.
  The VK-time checks (strict FRI height, hiding budget) passed for every set.
- The new sets lean more on grinding: commit PoW 10–15 bits (baseline 2) and query PoW up to 28. The argument
  that the SHA-256 prefix PoW does not amortize (scan item B3) carries more weight for them than for Z128.
- `SOUNDNESS-T8.md` states its numbers for Z128. A set from this table needs those numbers redone before it is
  called reviewed. The round formulas are the same; the per-round values are in `results/asbuilt.txt`.
- A new set is a new verifying key and new scripts (new code hashes).

## Script changes (no verifier logic)

- `onchain/grade-a.mjs`: `--out FILE`, `--per N` (queries per QRY input, default 3).
- `onchain/profile-a.mjs`: `--out FILE`, `--per N`.
- `onchain/test-a.mjs`: `--cap N` (cap height of the deployment under test, default 5), `--per N`. Two tamper
  offsets were written for cap 5 (`FROOTS` byte 32·31, quotient cap digest 17). They now follow the cap height
  and are the same bytes for cap 5. With cap 4 the old `FROOTS` offset was past the end of the item, so the
  "tampered" witness was the valid one and the case reported "chain ACCEPT". After the fix: 678 cases, 0
  unexpected. This was a test-harness bug, not a verifier finding. The cap-5 control gave the same 751 cases
  before and after.
- Defaults are unchanged: `node grade-a.mjs ../prover/vectors/S7/m1-s7-0-Z128_cap5.json` still prints 98,690 B.
- `--per 2` was only checked to run (baseline proof, rejected for op-cost as expected). No set that needs it
  was proved.

## Reproduce

```sh
# needs: repo-root node_modules with unpatched @bitauth/libauth 3.1.0-next.8; python3; the bench repo next to this one
cd stark/plonky3-batch/exp-params
python3 sweep.py                                   # step 1 (4 s); or --design-dir <bench>/research/pq-stark/design-t8
node ../onchain/grade-a.mjs --out /tmp/g.json vectors/m1-x-0-Z128_cap5_lb12_q18_qpow23_cpow13_bpow23.json   # B, no prover needed

export CARGO_TARGET_DIR=<cache>/target X_CACHE=<cache>
(cd ../prover && nice cargo build --release --offline -j6)
./run-candidate.sh A-lb10-q21      'Z128+cap=5+lb=10+q=21+qpow=25+cpow=10+bpow=20'
./run-candidate.sh B-lb12-q18      'Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=23'              # 8.7 GB
./run-candidate.sh C-lb12-q17-cap4 'Z128+cap=4+lb=12+q=17+qpow=28+cpow=15+bpow=24'              # 8.7 GB
./run-candidate.sh D-lb12-a16-q17  'Z128+cap=5+lb=12+arity=4+lf=7+q=17+qpow=28+cpow=14+bpow=24' # fails on FIN
./run-candidate.sh E1-lb9-q23      'Z128+cap=5+q=23+qpow=26+cpow=10+bpow=20' --no-sweep          # fails on QRY
python3 asbuilt.py $X_CACHE/*/vec/m1-x-0-*.json > results/asbuilt.txt
```
