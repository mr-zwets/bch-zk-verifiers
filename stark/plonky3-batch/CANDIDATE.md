# Candidate verifier: parameter set B28 with layout options P1

Date: 2026-12-09. Branch `wip/stark-candidate` of bch-zk-verifiers: `wip/stark-bench-data` with
`wip/exp-params` and `wip/exp-layout` merged (no textual conflicts). Bench side: zk-verifier-bench
branch `wip/stark-candidate` (from `wip/stark-harness`), entry
`stark/submission/private-spend.fixed-proof.bch-2026.128/b28-p1-1tx-cap5`.

**Label: measured, calculated ≥ 128, reviewed (internally)** (2026-12-09), the baseline's label. The
arguments for every difference are in `SOUNDNESS-T8-ADDENDUM-1.md`; one reader who did not write them
checked them against the generated code and re-ran the measurements (addendum §13), and a second
reader checked them again with independent tools on the deployed bytes (addendum §14: pass with minor
fixes). Not reviewed externally; the bench status stays `unreviewed` (RULES §8 items 5–7 are open, as
for the baseline). The text below was written before the addendum; §4 lists what is still open.
After the reviews the bench gained defective proofs of true statements (a changed trace cell, a PoW
witness that is not ground, a wrong folding or batching challenge on the prover's side); the candidate
rejects all of them, and a stock BCHN node agrees on the scored runs (addendum §15).

- Set: `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28` ("B28").
- Layout options: `ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50` ("P1"). P1 fits, so the
  fallback P0 was not needed.
- One transaction, 10 inputs (HEAD, CODE 1, CODE 2, FIN, 6 × QRY).

## 1. Measured

| | baseline (Z128 cap 5, no options) | B28, no options | **B28 + P1** |
|---|--:|--:|--:|
| transaction, output profile 0 / 1 / 2 / 3 | 98,690 / 98,724 / 98,734 / 98,770 | 88,741 / … / 88,821 | **82,536 / 82,570 / 82,580 / 82,616** |
| bench score (largest run: transaction + funding outputs) | 100,340 | not scored | **83,932** |
| inputs | 12 | 10 | 10 |
| worst input, % of op-cost budget (24 T0 statements, `grade-x.mjs`) | 91.0 (QRY) | 83.15 (QRY) | **90.56 (CODE 2)** |
| worst input over the 40 scored runs (bench, patched libauth) | 91.02 | – | **90.58 (CODE 2)** |
| hash iterations, most on one input | 688 | 758 | 656 (QRY; limit 4,757) |
| code (R + 2 blobs) | 118 + 9,294 + 9,288 | 118 + 9,236 + 9,233 | 118 + 5,996 + 6,001 (139 functions) |

Per input, B28 + P1, 24 T0 statements (`layout-x/results/candidate/grade-x-t0-b28-p1.json`):

| role | unlocking B | op-cost % of budget | hash iterations ≤ |
|---|--:|--:|--:|
| HEAD | 6,454 | 80.10–80.28 | 410 |
| CODE 1 | 6,291 | 80.06–80.26 | 407 |
| CODE 2 | 6,029 | 90.44–90.56 | 407 |
| FIN | 6,444 | 75.86–76.23 | 407 |
| QRY × 6 | 9,474 | 80.52–80.88 | 656 |

Grading: every input accepted on libauth 3.1.0-next.8 BCH 2026 standard and consensus, op-cost
BCHN-adjusted (libauth + OP_DEFINE body bytes) within (41 + unlocking) × 800, whole-transaction
verification true, 24 of 24 statements (all four output profiles; profile 3 with the statement token
on input 0's coin, as the bench's `statementTokens`).

Rejection sweep (`layout-x/test-x.mjs --opt P1 --plan 1tx --layout --cap 5`) on five case files of
exp-params (B28: statement 0 full, statements 1, 2 and a second-seed proof light, 875 cases; and one
Z128 proof light, built with the same options, 132 cases):
1,007 cases, **0 unexpected**, 150 `xopt` cases, 70 owner checks, 45 malformed-by-length (11
encoder-only, counted as the baseline counts them). `layout-x/results/candidate/test-x-1tx-b28-p1.json`.
The S3 harness sweep and the 2-transaction plan were not run (P1 refuses 2 transactions).

Bench scorer (`pnpm stark:score`, 6 threads, strict sandbox): every gate passed. 40 of 40 honest runs
accepted (24 public, 16 fresh); 43,312 tampers rejected, 0 accepted (41,848 G-reject, of which 11,704
were first checked against the reference verifier; 1,464 G-chain); no encoder refusal, no same-bytes
answer, no malleable push. G-security: λ 128, λ_IOP 128.52.

Prover (release binary, `srcSha256 365def02…`, B28): one T0 statement 6.6–11.1 s at 6 threads,
26.6–50.5 s at 1 thread, peak RSS 8.66 GB (two statements, one run each, shared machine). The 16
fresh proofs of the scoring run took 228 s at 6 threads (14 s each on average). Proofs of the 24
public statements: 65,408 to 68,608 B. The proofs did not depend on the thread count (two statements,
1 and 6 threads, identical to the package).

Calculator (`stark_bits.py` 1.0.0, and `crosscheck.py` against `params8.py`: no difference), bits per
round: ali 171.94, deep 149.17, batch 105.83 + 28 = 133.83, fold1 115.56 + 13 = 128.56, query
105.52 + 23 = 128.52. λ_IOP 128.52 (query round, m = 5), λ 128, strict digest 127.21, preprint
sensitivity 130.46. Rests on: powers batching, internally reviewed only. Calculated, not proved.

## 2. Every difference from the reviewed baseline

Baseline: layout a′, set `Z128+cap=5`, `onchain/gena.mjs` + `layouta.mjs`, argued in
`SOUNDNESS-T8.md` (owner table §7, Lemma 9 in §8.3). "VK constant" means: derived from the set by
`modela.mjs` `vkxA` / `modeln.mjs` `vkxN`, compiled into the blobs, pinned by R through the blobs'
SHA-256.

### 2.1 Parameters (set B28; from wip/exp-params, `exp-params/RESULTS.md`)

| # | difference | code location (owner) | in SOUNDNESS-T8? |
|---|---|---|---|
| P-1 | rate 2^-9 → 2^-12 (LDE height 23, FRI tree height 20, 23 index bits, 3 more path levels per tree) | VK constant: `modeln.mjs` `vkxN` (`logH`, `L`), `genn.mjs` query and path code; the FRI separator carries the rate | form yes (§5, §7 group V); numbers no |
| P-2 | queries 24 → 18 (6 QRY inputs, 10 inputs, TBL 294 B) | VK constant (`vk.Q`); input count pinned by the last blob (`layout-x/genx.mjs` around line 628–631, `TXINPUTCOUNT NUMEQUALVERIFY`); each QRY role holds its query range; FIN checks TBL | form yes (Lemma 9) |
| P-3 | PoW query/commit/batch 24/2/20 → 23/13/28 | `genn.mjs` line 175 `powCheck`, called at lines 200 (batch), 208 (commit), 214 (query); bit counts are VK constants; `exp-params/pow-reject.mjs` counts [13, 23, 28] in the blobs | partly: §3 "≤ 28 bits per site" met; the non-amortization argument (RULES §7) is addendum §3: Lemma P, which is ethSTARK documentation 1.2 Theorems 6 and 8 (random-oracle model, oracle queries) |
| P-4 | batching-round slack 8.33 → 5.83 bits | none in Script | no (§6 is a Z128 figure) |
| P-5 | binding round fold1 → query | none | number only |

The prover source is unchanged: B28 is the override string of `prover/src/cfg.rs` `get_set`.

### 2.2 Script (layout options P1; from wip/exp-layout, `onchain/layout-x/NOTES.md` §4 and §8)

All in `onchain/layout-x/genx.mjs` (a copy of `gena.mjs` that gives the baseline bytes without options)
and `onchain/layout-x/compact.mjs`.

| # | option | code location | acceptance-affecting value, owner | in SOUNDNESS-T8? |
|---|---|---|---|---|
| S-1 | `dagChunk=75` | `genx.mjs` line 89 (passes `genn.mjs` `opts.dagChunk`) | constraint program bytes: VK, in the blobs | yes (row V) |
| S-2 | `ptree` | `genx.mjs` lines 581–595 | PTH: the QRY input's own item, bound by the climbs to HEAD's caps | yes (row Q7) |
| S-3 | `hpart=16:23` (ranges [0,16) CODE 1, [16,23) CODE 2, [23,53) HEAD) | `genx.mjs` lines 82, 317–329; `layoutx.mjs` `makePlanA` | ACC_1 CODE 1, ACC_2 CODE 2; HEAD's own sum never leaves HEAD | Lemma 9 with 3 ranges: text needs the edit |
| S-4 | `compact=prof,lq=50` (outlining, renumbering; 139 functions instead of 62) | `genx.mjs` lines 635–660, `compact.mjs` `compactTable` (machine check: `expandTable` gives the uncompacted table byte for byte, every build); pricing input `layout-x/exec-profile.json` | the function table: R through the blob hashes | **no** (NOTES §4.1) |
| S-5 | `per` (periodic columns in the Lagrange basis) | `genx.mjs` lines 169–190 (build-time check of both forms at 64 points) | Lagrange weights and ω: VK constants | **no** (NOTES §4.5) |
| S-6 | `pub` (PER, 264 B, published by CODE 1, read by CODE 2 and HEAD) | `genx.mjs` lines 74–77, 119–127 (`PARSE_P`), 148, 388–403 | PER: **CODE 1** recomputes and compares bytes; it pins DEPTH 3 and the sizes 264 and 24 | **no** (NOTES §4.6); a new cross-input value |

Not changed: R's structure (118 B; hashes differ), the dispatch, the transcript, every PoW check
apart from its bit count, FIN, CTX, the statement items, the FRI shape (one arity-8 fold, final
polynomial 2^8), cap 5, the digest.

`exec-profile.json` was measured on Z128 proofs. For B28 it is only a price list: a stale profile can
make the code larger or costlier, never change a check (NOTES §4.1). It was not regenerated for B28.

### 2.3 Tooling changed on this branch (no verifier logic)

| file | change |
|---|---|
| `onchain/layout-x/layoutx.mjs` | program cache key names the rate, FRI shape and every PoW bit count (port of the wip/exp-params fix of `layouta.mjs`); `txsA`: a statement token sits on input 0's coin when there is no thread |
| `onchain/layout-x/test-x.mjs` | `--cap`, `--per`, the flip guard, cap-dependent tamper offsets, any set tag for the "another statement" cases (port of the wip/exp-params changes of `test-a.mjs`) |
| `onchain/layout-x/grade-x.mjs` | statement outputs keep their token |
| `onchain/layout-x/t0-vectors.mjs` | new: bench `stark-vector-v1` files → the vector form the graders read |
| `onchain/layout-x/export-entry-x.mjs`, `layout-x/entry/encode.mjs`, `layout-x/entry/ARGUMENT.md` | new: the entry exporter, encoder and argument for layout-x builds |

## 3. The baseline path is unchanged

- `onchain/grade-a.mjs` on the three committed S7 vectors: 98,690 B, 12 inputs; the six result rows
  are identical to the committed `onchain/results/grade-a.json`.
- `onchain/export-entry.mjs <bench> --check` against the committed baseline entry: every file
  identical (R, blobs, plan, encoder, lib) except `SOURCE.json`, which records the SHA-256 of
  `layouta.mjs`. That file changed in wip/exp-params (cache key only). No code byte differs.
- `layout-x/grade-x.mjs` without options on B28 gives 88,741 B, as exp-params measured with `grade-a.mjs`.

## 4. Open before this could be reviewed

Items 1 and 2 of the first version of this list are now written in `SOUNDNESS-T8-ADDENDUM-1.md` (one author,
two internal reviews): the B28 numbers of §1, §5, §6; the PoW argument (Lemma P; its per-round rule A-PoW is
ethSTARK documentation 1.2, Theorems 6 and 8, read in the second review); Lemma C (compaction), Lemma L (`per`), Lemma PER (`pub`), Lemma 9′ (three ranges); the size
bound; the owner table for this layout. What stays open:

1. ~~An independent review of the addendum, including A-PoW.~~ Done internally, twice (addendum §13 and §14):
   pass with minor text fixes; A-PoW is T8 §3's grinding rule and has a published theorem behind it (addendum
   §3.2). An external review is open.
2. Op-cost bound: measured only (worst 90.58 % over 40 runs, CODE 2). The executed instruction sequence does not
   depend on the proof (`layout-x/trace-invariance.mjs`), but no worst-case pass was made. HEAD fits about 105
   P2PKH outputs (estimate, `layout-x/ctx-cost.mjs`); the baseline about 207.
3. ~~A BCHN node run (139 defined functions, OP_INVOKE semantics).~~ Done for the 40 scored runs with the
   bench's `pnpm stark:node-check` on stock BCHN v29.1.0 (addendum §15.1): relay policy and block connect accept
   all 40, 98 tampered transactions are refused. Op-cost agrees by acceptance only. Open for the promotion set.
4. The S3 harness sweep with 24 statements; the promotion set (100 statements).

## 5. Reproduce

```sh
# bench side (zk-verifier-bench, branch wip/stark-candidate)
STARK_PROVER=<bin> pnpm stark:vectors --sets 'Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28' --threads 6   # 284 s, 9 GB per proof
# verifier side (this branch), in stark/plonky3-batch/onchain/layout-x
S='Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28'; P1=ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50
node t0-vectors.mjs <bench>/stark/statements/private-spend/vk/$S.json /tmp/t0 <bench>/stark/statements/private-spend/vectors/$S/[0-9]*.json
node grade-x.mjs --opt $P1 /tmp/t0/*.json                                                  # 24/24, 82,536-82,616 B
node test-x.mjs --opt $P1 --plan 1tx --layout --cap 5 <exp-params cache>/B28-lb12-q18/cases/*.json   # 1,007 cases, 0 unexpected
node export-entry-x.mjs <bench> --set $S --opt $P1 --id b28-p1-1tx-cap5 [--check]
# bench side
pnpm stark:score stark/submission/private-spend.fixed-proof.bch-2026.128/b28-p1-1tx-cap5   # 83,932 B
```
