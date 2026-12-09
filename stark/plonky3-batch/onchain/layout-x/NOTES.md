# Layout experiment for the private-spend verifier (layout a′, one transaction)

Research only. Nothing here is deployed, reviewed or registered in the benchmark. Branch `wip/exp-layout`.
**Label for P0 and P1: measured, not reviewed** (§8 says what an independent check covered and what is open).

The baseline is layout a′ of `stark/plonky3-batch/onchain` (statement M1, Z128, Merkle cap 5): 1 transaction,
12 inputs, 98,690 B. The baseline files (`gena.mjs`, `layouta.mjs`, `grade-a.mjs`, ...) are not changed. This folder
holds a copy of the generator with options. Without options the copy gives the baseline bytes
(`results/grade-x-base.txt`: 98,690 B for the three committed S7 statements).

**Result (measured, libauth 3.1.0-next.8 unpatched, BCH 2026 standard and consensus, whole-transaction check):**

| build | options | bytes | inputs | worst input, op-cost % of budget | 24 statements |
|---|---|--:|--:|--:|---|
| baseline | none | 98,690 | 12 | 91.0 (QRY) | 24/24 |
| P0 | `ptree,hpart=19:25,dagChunk=75,compact=prof,lq=50,lc=25` | **93,658** | 12 | 92.0 (CODE 1) | 24/24 |
| P1 | `ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50` | **92,467** | 12 | 90.4 (CODE 2) | 24/24 |

- P0 saves 5,032 B (5.1%). It adds no value that crosses inputs.
- P1 saves 6,223 B (6.3%). It adds one published value (PER, 264 B, owned by CODE 1).
- Sizes are the same for every statement. Op-cost is "BCHN-adjusted" as in `grade-a.mjs` (libauth + the OP_DEFINE
  body bytes). It was not re-measured on a BCHN node for these builds (§6).
- All of the saving is code: 18,582 B → 13,550 B (P0) → 12,092 B (P1). Proof data and Merkle paths are unchanged.

## 1. Where the 98,690 B go (step 1)

`node breakdown.mjs VECTOR` (`results/breakdown-base.txt`). Every byte is in exactly one class; the classes add up
to the transaction size (asserted).

| role | n | proof data | Merkle paths | hint | statement | published | code | pad | push headers | tx overhead | sum |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| HEAD | 1 | 6,376 | 0 | 0 | 64 | 0 | 0 | 0 | 14 | 43 | 6,497 |
| CODE | 2 | 0 | 0 | 0 | 0 | 48 | 18,582 | 0 | 8 | 86 | 18,724 |
| FIN | 1 | 6,144 | 0 | 0 | 0 | 312 | 0 | 0 | 6 | 43 | 6,505 |
| QRY | 8 | 22,464 | 43,776 | 192 | 0 | 0 | 0 | 0 | 144 | 344 | 66,920 |
| fixed | | | | | | | | | | 44 | 44 |
| **total** | 12 | 34,984 | 43,776 | 192 | 64 | 360 | 18,582 | 0 | 172 | 560 | 98,690 |
| % | | 35.4 | 44.4 | 0.2 | 0.1 | 0.4 | 18.8 | 0 | 0.2 | 0.6 | |

- Proof data: Merkle caps 4,096 B, opened values 2,256 B, PoW 24 B, final polynomial 6,144 B, opened rows and
  FRI sibling values 22,464 B (of which salts 4,224 B).
- Merkle paths: 57 digests per query (3 input trees × 15 levels, FRI tree 12 levels), 24 queries.
- Code, 18,582 B in 64 functions: logic 8,933 B, constants 9,329 B (pushes longer than 4 bytes, header included),
  framing 290 B, dispatch 30 B. The constants: the prime p pushed 242 times (2,420 B), the periodic-column
  coefficients (2,880 B), the constraint program (about 2,360 B), transcript constants (730 B).
- Padding: none. Candidate E6 (padding audit) has nothing to act on in this layout.
- 80.0% of the transaction is proof data and Merkle paths. A layout cannot shrink these (see §2).

## 2. The four pq-wrap options in a one-transaction plan (step 2)

Measured with the pq-wrap generator itself (`research/pq-wrap/onchain/grade-a2.mjs`), which reproduces 98,690 B on
the M1 vector without options (`results/pq-wrap-options-on-m1.txt`):

| option | applies to 1 tx? | measured on M1 | verdict |
|---|---|---|---|
| `sib` (one push per sibling) | yes | 99,924 B (+1,234), QRY 90.9% → 84.1% | **negative**: 54 more header bytes per query; the op-cost it frees buys nothing, QRY is byte-bound at 3 queries (4 would be 11,090 B) |
| `lad` (α′ ladder published by FIN) | yes | no 1-tx plan: FIN +2,259 B, the plan falls to 2 txs, 136,456 B | **negative** |
| `sib,lad` | yes | 2 txs, 137,628 B | **negative** |
| `state` (state in the thread NFT) | no | — | multi-transaction only |
| `cap=c` (per-transaction cap layer) | no | — | needs a proof with Merkle cap 0; at c = 5 the layer is the same 4,096 B the proof-level cap already costs, plus the roots and code |

Why they helped the large stand-in proof and not M1: there every query input was op-cost bound and carried
padding, and the plan had 7 transactions that each repeated the overhead. M1 has no padding and one transaction.

Path sharing (not built, counted only, `path-sharing.mjs`, `results/path-sharing.txt`, 24 proofs): one multiproof
for all 24 queries below the cap would need 2,560 B less on average (1,792 to 4,096 B) of 43,776 B. Sharing only
inside each 3-query input saves 395 B on average. A cross-input multiproof needs position bookkeeping and a
coverage check, and makes the size depend on the proof. Not pursued.

## 3. Options built (step 3)

All options are in `plan.opt` of `genx.mjs` (`--opt` in `grade-x.mjs`, `test-x.mjs`, `breakdown.mjs`). Each alone,
statement 0 (`results/options-single.txt`):

| option | what | bytes alone | op-cost effect alone |
|---|---|--:|---|
| `compact` | outlining + identifier renumbering, fixed list of loop functions left alone | 94,228 (−4,462) | CODE 1 96.0%, QRY 95.8% |
| `compact=prof` | the same, priced with execution counts (`lq`, `lc`, `lh`, `lf` = price in % for QRY, CODE, HEAD, FIN) | 94,031 at `lq=100,lc=100` | CODE 1 98.4%, QRY 91.3% |
| `ptree` | path item cut into one piece per tree before the climbs | 98,714 (+24) | QRY 90.9% → 87.1% |
| `hpart=a:b` | HEAD evaluates constraints [b, 53) itself; CODE 1 [0, a), CODE 2 [a, b) | 98,865 (+175) at 19:25 | CODE 73% → 62%, HEAD 25% → 83% |
| `dagChunk=75` | constraint program pushed in 75-byte chunks (40 in the baseline) | 98,578 (−112) | +0.2% |
| `per` | periodic columns evaluated in the Lagrange basis | 96,928 (−1,762) | CODE 1 73.1% → 88.9% |
| `pub` | CODE 1 publishes the periodic values at ζ (PER), CODE 2 and HEAD read them | 99,287 (+597) | CODE 2 66.6% → 50.7% |

Why the combinations: compaction makes the code blobs smaller, so the CODE inputs get less op-cost budget
(800 per byte) while their work stays. `hpart` moves part of the constraint work to HEAD, which has spare budget.
`ptree` frees QRY op-cost, which pays for outlined calls there. `per` saves bytes but costs 0.55M op-cost in every
input that evaluates constraints; it only fits together with `pub`, which lets two of the three such inputs skip
the periodic evaluation.

Per-role figures for P0 and P1: `results/grade-x-p0.txt`, `results/grade-x-p1.txt` (3 committed statements),
`results/grade-x-p0-24.txt`, `results/grade-x-p1-24.txt` (24 statements), `results/breakdown-p0.txt`,
`results/breakdown-p1.txt`.

| role | baseline B / % | P0 B / % | P1 B / % |
|---|---|---|---|
| HEAD | 6,454 / 25.2 | 6,454 / 88.5 | 6,454 / 80.6 |
| CODE 1 | 9,322 / 73.1 | 6,803 / 92.0 | 6,341 / 80.1 |
| CODE 2 | 9,316 / 66.6 | 6,803 / 87.9 | 6,074 / 90.4 |
| FIN | 6,462 / 72.4 | 6,462 / 76.4 | 6,462 / 75.8 |
| QRY (×8) | 8,322 / 91.0 | 8,322 / 90.2 | 8,322 / 90.0 |

(% = highest op-cost share of the input's budget over the 24 statements. Baseline over 24 statements:
`results/grade-x-base-24.txt`; `results/grade-x-base.txt` holds the three committed statements only, 90.9% there.)

### Rejection sweeps

`test-x.mjs` is `test-a.mjs` with `--opt`, plus the family `xopt` (path pieces, ACC, PER). Same case files as the
baseline sweeps (S7 production cases, 26 files; S3 M1 cap-5 harness cases, 36 files), 1-transaction plan
(`results/test-x.txt`, `results/test-x-*.json`):

| build | sweep | cases | unexpected | of which `xopt` | owner checks |
|---|---|--:|--:|--:|--:|
| P0 | production | 4,233 | 0 | 468 | 52 |
| P0 | harness (CTX a witness item) | 2,387 | 0 | — | — |
| P1 | production | 4,571 | 0 | 780 | 364 |
| P1 | harness | 2,387 | 0 | — | — |

- The baseline's own figures are 3,765 (production, 1 transaction) and 2,387 (harness). The extra cases are `xopt`
  and, for P1, the `mix` cases with PER from another proof.
- As in the baseline: 55 (production) and 69 (harness) cases are malformed-by-length proofs that the encoder turns
  into the valid witness, so the script accepts them; 35 harness cases are refused before a script exists. They
  are counted as the baseline counts them.
- Owner check: for an `xopt` case that tampers a published value (ACC_j, PER) the test evaluates the owning input
  alone and requires that it rejects.
- The 2-transaction sweep was not run (the options are for the one-transaction plan).

## 4. Soundness notes, per option

These are arguments for review, not reviewed results. "Owner" = the input whose script checks the value.

### 4.1 `compact`, `compact=prof` (compact.mjs)

What changes: the bytes of the function table. No role checks anything more or less.

- **Outline.** A helper body X is a run of consecutive instructions taken from a function body. X never contains
  IF/NOTIF/ELSE/ENDIF/BEGIN/UNTIL, OP_DEFINE, OP_RETURN, OP_NOP, a computed OP_INVOKE, OP_ACTIVEBYTECODE,
  OP_CODESEPARATOR or a signature-checking opcode (`BARRED`). Each occurrence becomes `<h> OP_INVOKE`. OP_INVOKE runs
  the body on the same stack and alternate stack and continues after the call, so the instructions executed are
  the same, in the same order. Differences: 201 more op-cost per call, one more control-stack level while inside
  (deepest static call chain below a role: 4 in the baseline, 7 in P0 and P1; the limit is 100), one more stack item
  for an instant (the identifier).
- **Renumber.** Identifiers are reassigned by static call count (16 one-byte identifiers). A push directly followed
  by OP_INVOKE is a static call; every other OP_INVOKE is "computed". The generator declares where computed calls
  are (`D_RUN`, and the dispatch, which is outside the table) and `compactTable` throws if it finds another one.
  The targets of computed calls keep their identifiers: the roles (`ROLE_BASE + 100·kind + input index`) and the
  constraint-program ops (100..113, bytes of script constants). No other function may get an identifier in 100..113
  or a blob identifier (`reserved`).
- **Machine check.** `expandTable` inlines every helper and maps identifiers back. `compactTable` throws unless
  the result equals the input table byte for byte. So the compacted code is the baseline code up to these two
  rewrites. This runs on every build.
- **Pricing (`compact=prof`).** `exec-profile.json` holds how often each instruction ran for one valid proof
  (`profile-exec.mjs`). It only decides which sequences are outlined. A wrong or stale profile gives a larger or
  costlier program, never a different check. A body whose instruction count differs from the profile (a statement
  constant of another length) is priced at its highest count.
- **Owner of the code:** R, as before. R holds the SHA-256 of each blob. The blobs differ from the baseline's, so R
  (and the address) differs.
- To review: that OP_INVOKE has exactly these semantics on BCHN (same stacks, no extra restriction on bodies);
  `BARRED` is complete; the two computed-call sites are the only ones.

### 4.2 `ptree`

What changes: QRY's path check reads the same bytes in the same order, from four items instead of one.

- Baseline: PTH is one witness item, size checked (1,824 B). The climbs of trees 0..3 consume it left to right and
  it must be empty at the end.
- `ptree`: after the same size check PTH is cut at the fixed offsets 480, 960, 1,440 into one piece per tree.
  Climb t consumes piece t; every piece must be empty after its climb.
- Each sibling is the same 32-byte slice of PTH as in the baseline. The compressions, the left/right order and the
  comparison with the cap entry are unchanged.
- Owner of PTH: the QRY input (its own witness). It is bound by the climb ending at a cap entry of HEAD's caps,
  which are in the transcript. No value crosses inputs.
- Tests (`xopt`): first and last byte of every piece flipped, digests swapped across every piece boundary, a
  rotation inside a piece, PTH one byte short and long.

### 4.3 `dagChunk`

An existing generator option (`opts.dagChunk` in `genn.mjs`). The constraint program is the same byte string; it is
pushed in fewer, longer chunks. `D_RUN` runs a chunk one op at a time and an op is never split across chunks.

### 4.4 `hpart=a:b`

What changes: which input evaluates which constraints.

- Baseline: CODE j evaluates range j and checks its own ACC_j. HEAD checks
  Σ_j ACC_j·α^(C − hi_j) = q(ζ)·Z_H(ζ)·Dd^maxScale. The ranges partition [0, C).
- `hpart`: three ranges, CODE 1 [0, a), CODE 2 [a, b), HEAD [b, C). `buildA` throws unless they partition [0, C) in
  order. HEAD runs the same `AIRPRE` and constraint interpreter on its range and adds the result acc_H to the sum
  with exponent 0 (its range ends at C). acc_H never leaves HEAD.
- Owners: ACC_1 CODE 1, ACC_2 CODE 2 (unchanged). acc_H is computed by HEAD from values HEAD already owns or
  derives: OOD (its push, in the transcript), ζ and α (its transcript), NF (its push, lanes < p), ROOT and the
  periodic constants (script constants).
- The left side is still Σ_i α^(C−1−i)·c_i over all constraints, so Lemma 9's AIR argument holds with three ranges.
- Tests: the baseline's ACC cases (flip, swap, ACC_1 + 1 with ACC_2 compensated so that HEAD's sum holds) and
  `xopt` ACC cases with the owner check.

### 4.5 `per`

What changes: how `AIRPRE` computes the 11 periodic columns at ζ. The values are the same field elements.

- Baseline: g_c(y) = Σ_i coef_{c,i}·y^i with y = ζ^(n/32), 32 rows of 11 coefficients (2,880 B of constants).
- `per`: g_c(y) = Σ_r w_{c,r}·N_r(y), N_r(y) = Π_{j≠r}(y − ω^j), w_{c,r} = g_c(ω^r)·ω^r/32, ω = g_N^(n/32).
  Most w are zero (the round constants and the row selectors are sparse over the 32 rows), and trailing zero
  columns of a row are not stored: 1,128 B of constants.
- **Identity.** Π_{j≠r}(ω^r − ω^j) = 32·ω^(−r), so Σ_r w_{c,r}·N_r is the polynomial of degree < 32 with value
  g_c(ω^r) at ω^r, which is g_c. The generator also checks both forms at 64 points for every column on every build
  and throws on a difference (two polynomials of degree < 32 that agree on 64 points are equal).
- **Arithmetic.** N_r = pre_r·suf_r with prefix and suffix products of (y − ω^j), all through the existing `MULE`
  and `MM` (results reduced, non-negative). y − ω^j is computed as (y_0 − ω^j + p) mod p; both terms are below p.
  The packed accumulation is the baseline's: slot = Σ_r N_r[c]·w < 32·2^64·2^64 = 2^133. A slot is 17 bytes and is read with the signed
  `BIN2NUM`, so it must stay below 2^135; it does.
- Pass 1 pushes 3·32 items on the alternate stack and pass 2 pops 3·32. Loop counts are constants.
- **Owner of w:** the verifying key. They are script constants computed at build time from the VK's coefficients.
- Evidence beyond the identity: CODE j accepts only if its range value equals ACC_j, which the JS model computes
  with the coefficient form. This holds for all three ranges on the 24 statements.

### 4.6 `pub` (a new value that crosses inputs)

What changes: CODE 2 and HEAD no longer compute the periodic values; they read PER from CODE 1.

- **PER:** 264 B, the 33 lanes (11 columns × 3) of the periodic values at ζ, 8 bytes LE each, in a fixed order
  (lane-major, columns in the order of the packed rows; `perOrder`). It is CODE 1's second push: blob, PER, ACC.
- **Owner: CODE 1.** It derives ζ from the transcript, computes the values in `AIRPRE`, writes each as 8 bytes
  (the values come out of `BIN2NUM p MOD`, so they are in [0, p)) and requires byte equality with its PER push.
  Only the canonical encoding of the true values passes. CODE 1 pins DEPTH 3, PER's size (264) and ACC's size (24).
- **Readers: CODE 2 and HEAD** (`PARSE_P`). They take the last 3 + 264 + 25 bytes of input 1's unlocking, check
  the PER push header (`4d 08 01`), take 264 bytes and check that the next byte is ACC's push header (`18`).
  This rests on the same fact as HEAD's read of ACC in Lemma 9: unlocking bytecode is push-only with minimal push
  encodings, so with CODE 1's item count and sizes pinned, its unlocking ends with exactly these bytes.
- Every input must accept. If CODE 1 accepts, PER is the periodic values for the ζ that CODE 1 derived. All inputs
  derive ζ from the same bytes (HEAD's and FIN's pushes, parsed exactly). So the readers compute with the values
  they would have computed themselves.
- Tests (`xopt`, with the owner check): PER bytes flipped, lanes swapped, a lane set to 2^64 − 1, zeros, one byte
  short and long, PER missing, PER and ACC in the other order, an extra PER push on CODE 2. Family `mix`: PER from
  another proof and from another statement.
- A lane v has a second 8-byte encoding v + p only if v < 2^32 − 1. No test vector has one; the owner's byte
  comparison would reject it.

## 5. Negative results and things not built

- `sib`, `lad`, `sib,lad`: negative for one transaction (§2, measured).
- `state`, `cap`: do not apply to this plan (§2).
- Padding audit (E6): there is no padding in this layout, before or after compaction.
- Code placement (E5): the baseline already loads its code by hash. R holds the SHA-256 of each blob, the blobs sit
  once in the CODE inputs, and every input reads them with OP_INPUTBYTECODE. There is nothing to gain from "lazy
  loading". Run-time table synthesis is also already used (`TBL3`, `TBL4`); the constants that remain are the
  constraint program, the transcript constants and the periodic rows (the last are what `per` shrinks).
- `per` alone: saves 1,762 B but takes CODE 1 to 88.9%. With compaction the CODE inputs cannot pay for it. It is
  only used together with `pub`.
- `pub` alone and `hpart` alone cost bytes (+597, +175). They are budget tools.
- `compact` with every function open to outlining (`compact=prof` with all prices 0): 93,210 B, but CODE 1 is at
  125% and QRY at 104% of budget. Not a valid build.
- Not built, estimates only: no inverse hint in the query blob (about −150 B, 8 B × 24, an in-script inversion
  instead); one push per QRY input instead of six (about −110 B); zero runs in the transcript constants built with
  OP_NUM2BIN (about −200 B); one-byte operands in the constraint program (about −400 B, needs a changed
  interpreter); a whole-proof multiproof (−2,560 B on average, §2).
- The 2-transaction plan was not run with these options (`pub` refuses it; no execution profile exists for it).

## 6. Open points

- None of §4 is reviewed.
- Op-cost uses the `grade-a.mjs` formula (libauth + OP_DEFINE body bytes). P0 and P1 define 130 and 140 functions
  against 64. Cross-check done: with the patched libauth build of this repo (`patches/`, which charges the
  OP_DEFINE bytes itself) the raw op-cost of every input of statement 0 equals the adjusted figure, for the
  baseline, P0 and P1. The review (§8) repeated this on all 24 statements. Not checked on a BCHN node for these
  builds.
- `exec-profile.json` is an input of the P0 and P1 builds. It is committed. `profile-exec.mjs --opt ... VECTOR`
  regenerates an entry.
- The prices (`lq`, `lc`) and the range cuts (`hpart`) were chosen by hand from a few measured candidates so that
  no input is above 92% of its budget. They are not optimal.
- The harness (`zk-verifier-bench`) is untouched.

## 7. Reproduce

Needs `@bitauth/libauth` 3.1.0-next.8 (unpatched) in `node_modules` at the repo root. Each grade takes a few
seconds; a sweep takes 15 to 25 minutes on one thread.

```sh
cd stark/plonky3-batch/onchain/layout-x
V=../../prover/vectors/S7
P0=ptree,hpart=19:25,dagChunk=75,compact=prof,lq=50,lc=25
P1=ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50
node breakdown.mjs $V/m1-s7-0-Z128_cap5.json                    # 98690 B, the table of §1
node grade-x.mjs $V/*.json                                      # baseline through the copy: 98690 B
node grade-x.mjs --opt $P0 $V/*.json                            # 93658 B
node grade-x.mjs --opt $P1 $V/*.json                            # 92467 B
node test-x.mjs --opt $P1 --plan 1tx --layout <S7 cases>/*.json # the sweep (case files: ../gen-s7.sh, step 2)
node ../grade-a.mjs $V/m1-s7-0-Z128_cap5.json                   # the untouched baseline: 98690 B (rewrites ../results/grade-a.json)
node check-trace.mjs --opt $P1 $V/*.json                        # compacted and uncompacted builds execute the same instructions
```

## 8. Independent check (2026-12-09)

Done by a second agent that did not build the experiment. Constructive only: no attack was built or searched for.
Raw output: `results/review-2026-12-09.txt`.

**Measurement, repeated.** libauth 3.1.0-next.8 unpatched, 24 cached statements, standard and consensus,
whole-transaction check:

| build | bytes | inputs | worst input (BCHN-adjusted) | worst input, patched libauth (raw) | accepted |
|---|--:|--:|--:|--:|--:|
| baseline, `../grade-a.mjs` (3 committed statements) | 98,690 | 12 | 90.86% | | 3/3 |
| baseline through this copy | 98,690 | 12 | 91.01% (QRY) | 91.01% | 24/24 |
| P0 | 93,658 | 12 | 91.98% (CODE 1) | 91.98% | 24/24 |
| P1 | 92,467 | 12 | 90.38% (CODE 2) | 90.38% | 24/24 |

- Without options this copy and the baseline generator give byte-identical transactions and R for all 24
  statements, in the 1-transaction and the 2-transaction plan (48/48).
- The rejection sweeps were repeated: see `results/review-2026-12-09.txt` for the counts.
- No proof parameter changes. Proofs, verifying key, queries, PoW bits, cap and digest are the baseline's (Z128,
  cap 5). The calculator on the S7 vectors gives λ_IOP 128.06 (rounds: ali 174.94, deep 155.17, batch 136.33,
  fold1 128.06, query 128.70), λ = 128, strict digest 127.21: unchanged. Label as in SOUNDNESS-T8: calculated, not
  proved; powers batching internally reviewed only.

**Every difference from the reviewed baseline (SOUNDNESS-T8.md §7 owner table, §8.3 Lemma 9).**

| difference | in | acceptance-affecting value and its owner | does SOUNDNESS-T8 cover it? |
|---|---|---|---|
| `dagChunk=75` | P0, P1 | the constraint program bytes: verifying key, in the blobs (R holds their SHA-256) | yes. Same byte string, cut at instruction boundaries. Row V "constraint DAG and its emission order". |
| `ptree` | P0, P1 | PTH: the QRY input's own item, bound by the climb to HEAD's caps | yes, row Q7. Same bytes in the same order; each piece must be empty after its climb. |
| `hpart` | P0, P1 | ranges [0,19) [19,25) [25,53) (P0), [0,16) [16,23) [23,53) (P1): constants in the blobs. ACC_1: CODE 1. ACC_2: CODE 2. The third range value never leaves HEAD. | Lemma 9's ACC argument, with three ranges in place of two. The owner table's range entry and Lemma 9's text need the edit. Checked here: the build throws unless the ranges are integers that partition [0, 53) in order, and HEAD adds its own value with exponent 0. |
| `compact=prof` | P0, P1 | the function table: R, through the blob hashes. Identifiers reached by computed calls: the 12 roles (1000..1011, from the input index after the input count is pinned to 12) and the 14 constraint-program ops (100..113, bytes of script constants). | **no.** It needs one new lemma (§4.1). Checked here: the barred list holds every opcode whose effect depends on its position or on control flow; no table body holds OP_DEFINE; `D_RUN` is the only body with a computed call; all 26 computed targets keep their identifiers, and no other function has an identifier in 100..113 or at 990 and above; libauth's OP_INVOKE keeps both stacks and returns after the call; `check-trace.mjs` shows the same executed instructions with and without `compact` on 3 statements. Open: the same on a BCHN node. |
| `per` | P1 | the Lagrange weights and ω constants: verifying key (script constants built from its coefficients) | **no.** New arithmetic in `AIRPRE` (§4.5). Checked here: the identity; the build-time comparison at 64 points; no proof-supplied lane enters (only ζ-derived values and constants), so §9.1 of SOUNDNESS-T8 is not touched; slot bound 2^133 < 2^135. |
| `pub` | P1 | PER (264 B): **CODE 1**, which recomputes it and compares bytes. Readers: CODE 2 and HEAD. | **no.** A new cross-input value (§4.6). It follows Lemma 9's ACC pattern. Checked here: CODE 1 pins DEPTH 3 and the sizes 264 and 24, so its unlocking ends with `4d0801 ‖ PER ‖ 18 ‖ ACC`; the readers take exactly those bytes of input 1; only canonical lanes pass CODE 1. |

Not changed: R's structure (118 B; the blob lengths and hashes in it differ, so the address differs), the dispatch
(byte-identical), the transcript, every
PoW check, the query function apart from the path cut, FIN, TBL, CTX, the statement items.

**Result.** No gap was found in §4. P0 and P1 stay **measured, not reviewed**:
- §4.1, §4.5 and §4.6 are new arguments. They are not in SOUNDNESS-T8.md and have had one reader.
- Neither build has run on a BCHN node. Op-cost with 130 and 140 defined functions rests on libauth (unpatched plus
  the formula, and the patched build).
- The 2-transaction plan was not built or swept with these options.

**Small fixes made in the check.** Baseline worst input corrected to 91.0% and baseline FIN to 72.4% (the 24-statement
figures; the table had the 3-statement ones); `results/grade-x-base-24.txt` added; the slot bound wording in §4.5;
a guard that range cuts are integers; a stale comment in `genx.mjs`; `check-trace.mjs` added.
