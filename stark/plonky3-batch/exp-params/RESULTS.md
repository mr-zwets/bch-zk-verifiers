# exp-params: parameter sweep for the M1 "private spend" verifier, layout a′

Date: 2026-12-09. Branch `wip/exp-params`. Research only. Nothing here is registered in the benchmark.

**Status of every new set in this file: measured, calculated at 128 bits or more, NOT reviewed.** The reviewed
argument (`../SOUNDNESS-T8.md`) states its numbers, tests and code for Z128 only. See "Independent review" at the end.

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
| **A** rate 2^-10 (E2) | 2^-10, Q 21, 25/10/20, cap 5, same FRI shape | 128.16 (query) | 11 | **92,928** | −5,762 (−5.8%) | 87.80 (QRY) | 3/3 | 854 cases, 0 unexpected | 2.6–2.8 s | 2.17 GB |
| **B** rate 2^-12 | 2^-12, Q 18, 23/13/23, cap 5, same FRI shape | 128.52 (query) | 10 | **88,741** | −9,949 (−10.1%) | 83.11 (QRY) | 3/3 | 854 cases, 0 unexpected | 8.3–9.3 s | 8.66 GB |
| **B28** = B with batch PoW 28 (added in review) | 2^-12, Q 18, 23/13/28, cap 5, same FRI shape | 128.52 (query); batch round 133.83 instead of 128.83 | 10 | **88,741** | −9,949 (−10.1%) | 83.03 (QRY) | 3/3 | 854 cases, 0 unexpected | 10.2–13.6 s | 8.66 GB |
| **C** rate 2^-12, cap 4, Q 17 | 2^-12, Q 17, 28/15/24, cap 4, same FRI shape | 128.04 (query) | 10 | **85,691** | −12,999 (−13.2%) | **99.61–99.95** (the 2-query QRY input) | 16/16 | 688 cases, 0 unexpected | 9.4–28.4 s (median 13.8 s) | 8.66 GB |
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
functions. All seven sets (the six above and B28): gate met, model shape equal to the exported shape.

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
./run-candidate.sh B28-lb12-q18    'Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28'              # 8.7 GB (review)
./run-candidate.sh C-lb12-q17-cap4 'Z128+cap=4+lb=12+q=17+qpow=28+cpow=15+bpow=24'              # 8.7 GB
./run-candidate.sh D-lb12-a16-q17  'Z128+cap=5+lb=12+arity=4+lf=7+q=17+qpow=28+cpow=14+bpow=24' # fails on FIN
./run-candidate.sh E1-lb9-q23      'Z128+cap=5+q=23+qpow=26+cpow=10+bpow=20' --no-sweep          # fails on QRY
python3 asbuilt.py $X_CACHE/*/vec/m1-x-0-*.json > results/asbuilt.txt
```

## Independent review (2026-12-09)

Done by a second agent that did not build the experiment. No attack was built or searched for.

### Measurement: confirmed

- Baseline, committed S7 vectors, this branch's `grade-a.mjs`: 3/3 accepted, 12 inputs, **98,690 B**, worst input
  90.86%. The six rows are byte-identical to the recorded `onchain/results/grade-a.json`.
- B, the three cached proofs: 3/3 accepted, **10 inputs, 88,741 B, worst input 83.11%** (QRY 82.79–83.11%, 9,474 B
  unlocking, 758 hash iterations of 4,757 allowed; R is 118 B).
- B statement 0 was proved again from the same seed: the proof bytes are identical to `vectors/` (8.1 s, 8.66 GB).
- With the bench's patched libauth (it charges `OP_DEFINE` bodies itself, as the harness will): all 30 inputs of B are
  accepted by the standard and consensus VM, same bytes, worst input 83.11%. Patched op-cost = unpatched + define bytes
  on every input.
- A (92,928 B, 11 inputs, 87.80%), C (85,691 B, 99.95%) and the failures of D and E1 were re-graded and agree.
- Not done: no BCHN node run, no 2-transaction sweep, no S3 harness sweep, 3 statements per set and not 24.

### Calculator: confirmed, with one point the report did not make

`params8.soundness()` was run again on the set and on the three vectors (bench at `8ed7cb1`; since the reviewed
`c488300` only label strings changed in `params8.py` / `bytes8.py`). Bits per round, raw + PoW = total:

| round | baseline Z128 | A | B | B28 |
|---|--:|--:|--:|--:|
| ALI (no PoW site) | 174.94 | 173.26 | 171.94 | 171.94 |
| DEEP (PoW 0) | 155.17 | 151.81 | 149.17 | 149.17 |
| batch | 116.33 + 20 = 136.33 | 108.43 + 20 = 128.43 | 105.83 + 23 = 128.83 | 105.83 + 28 = **133.83** |
| fold1 | 126.06 + 2 = 128.06 | 118.17 + 10 = 128.17 | 115.56 + 13 = 128.56 | 128.56 |
| query | 104.70 + 24 = 128.70 | 103.16 + 25 = 128.16 | 105.52 + 23 = 128.52 | 128.52 |
| λ_IOP (m) | 128.06 (5) | 128.16 (8) | 128.52 (5) | 128.52 (5) |
| λ, strict digest | 128, 127.21 | 128, 127.21 | 128, 127.21 | 128, 127.21 |

**The batching round is the only round that rests on the powers-batching proof (internally reviewed only).** Z128
has 8.33 bits of slack there (`SOUNDNESS-T8.md` §6). B has 0.83 and A has 0.43. Batch PoW is free in bytes: the witness
is 8 bytes and the constant push has the same length. **B28** (batch PoW 28, the cap) restores 5.83 bits: same 88,741 B,
10 inputs, worst input 83.03%, 854-case sweep with 0 unexpected, prover 10.2–13.6 s (4 threads) and 8.66 GB.
B28 is the set to register, not B.

### Differences from the reviewed baseline, and who owns each value

| # | difference | acceptance-affecting values | owner | covered by `SOUNDNESS-T8.md`? |
|---|---|---|---|---|
| 1 | rate 2^-9 → 2^-12 | LDE height 23 (was 20), FRI tree height 20, path lengths, 23 index bits, x tables | VK constants. `vkxN` / `vkxA` derive them from the set; `gena.mjs` / `genn.mjs` compile them into the code blobs; R pins the blobs' SHA-256. The FRI separator also carries the rate and the index bits. | Form: yes (§7 group V, Lemmas 1–4, 7, query round hold for any rate). Numbers: no. §1, §5, §6 are Z128 figures. Lane-packing bounds (§9.1) do not depend on the rate. |
| 2 | Q 24 → 18 | query count, 6 QRY ranges, 10 inputs, TBL 294 B | VK constants in the blobs; the last blob pins the input count; each QRY role holds its range; FIN checks TBL byte for byte. | Form: yes (Lemma 9). Hiding budget and strict height passed at generation. |
| 3 | PoW query/commit/batch 24/2/20 → 23/13/23 (B), 23/13/28 (B28) | three bit counts | `powCheck` in `genn.mjs`, run by HEAD. `pow-reject.mjs` finds exactly [13, 23, 23] and [13, 23, 28] in the generated blobs. The PCS and FRI separators carry the bit counts too. | Partly. §3 says grinding adds g bits to its round, at most 28: met. **No written argument that the PoW does not amortize** (RULES §7, scan item B3). Open for Z128 as well; the new sets use 13 bits at the commit site where Z128 uses 2. |
| 4 | batching margin 8.33 → 0.83 (B), 5.83 (B28) | none in Script | – | No. §6's slack statement is a Z128 figure. |
| 5 | binding round fold1 → query | none | – | Number only. |
| 6 | new code blobs (9,236 / 9,233 B), new hashes, new R | code hashes | R | The reviewed tests (24 statements, 3,765 + 4,181 + 2,387 sweep cases) ran on Z128 only. |
| 7 | bound argument | sizes are fixed by the VK; worst input 82.79–83.11% over 6 proofs (B and B28, 3 each) | – | Not written for this set. Margin is 16.9% (Z128: 9.0%). |

Unchanged: cap 5, the FRI shape, the AIR and DAG, the statement and CTX code, the generator, model and prover source.

Verdict: every changed value is a VK constant with the same owner as in the reviewed baseline, and the calculator gives
128 bits or more per round. The reviewed document does not cover the new numbers, the grinding argument is missing,
and the test base is smaller. So the label is **measured, calculated ≥ 128, not reviewed**.

### Added in review

- `pow-reject.mjs`: counts the PoW checks compiled into the blobs, and runs three honest proofs of statement 0 that
  were made with one PoW site at 1 bit under B's scripts, model and reference. All three are rejected by all three
  (`results/review/`); each is accepted under its own key. The separators already change the transcript for such a
  proof, so this does not isolate the bit-count check. The compiled-constant count does.
- `onchain/layouta.mjs`: the program cache key lacked the rate, the FRI shape and the batch and commit PoW. Two sets
  equal in Q, query PoW and cap would have shared one program in a process. No run in this folder had such a pair.
- `onchain/test-a.mjs`: a flip outside an item now throws instead of testing the valid witness. The "another
  statement" mix cases were built only for files named `…-Z128_cap5.json`; they are now built for any set tag. That adds
  10 cases to A, B and C (854, 854, 688; 0 unexpected). The baseline sweep is unchanged (751, identical output).

### Use on the leaderboard

- Keep Z128 cap 5 (98,690 B, 12 inputs) as the baseline entry. It is the only set with the full argument and tests.
- Register **B28** as a second fixed-proof set through the rules route (RULES §2.3: calculator output plus measured
  prover time): rate 2^-12, 18 queries, PoW 23/13/28, cap 5, one arity-8 fold, final polynomial 2^8.
  88,741 B, 10 inputs, worst input 83.03%, λ_IOP 128.52, prover 10–14 s and 8.66 GB. With ten 127 B funding outputs
  the score would be about 90,011 B (estimate, same basis as the 100,214 B of the baseline). Its row stays `unreviewed`.
- Do not register C: honest proofs can exceed the op-cost budget of its last input.
- Rate 2^-13 needs about 17 GB (extrapolated from the doubling per rate step, not run), above the 16 GB prover
  ceiling of RULES §7. If that holds, rate 2^-12 is the lowest rate that fits.
- Before B28 can be `reviewed`: redo §1, §5, §6 of `SOUNDNESS-T8.md` for the set, write the non-amortizing PoW
  argument, run 24 public statements and the full sweeps, and run BCHN.
