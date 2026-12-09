# Argument for the candidate entry (set B28, layout options P1)

Layout a′ in one transaction, statement M1 "private spend", ROOT of the benchmark tree T0. Board
`private-spend.fixed-proof.bch-2026.128`. Parameter set
`Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28` ("B28"). Layout options
`ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50` ("P1").

**Status: unreviewed, and the argument is incomplete.** This entry is the reviewed baseline
`layout-a-1tx-cap5` with the differences listed in `stark/plonky3-batch/CANDIDATE.md` of
bch-zk-verifiers (branch `wip/stark-candidate`). For the parts that did not change, the baseline's
argument (`SOUNDNESS-T8.md`, internal review only) applies. For the parts that changed, the
arguments below are written but have had at most one reader, and three of them are not in
SOUNDNESS-T8.md at all. Do not read a passing score as soundness. This file is written by
`layout-x/export-entry-x.mjs` from `onchain/layout-x/entry/ARGUMENT.md`.

## 1. Claim

The baseline's claim: if the verdict transaction is accepted, M1 holds for (ROOT of T0, NF, CTX of the
transaction's outputs), except with error 2^-λ. For B28 the calculator gives λ_IOP 128.52 (query round
binding; ali 171.94, deep 149.17, batch 133.83, fold1 128.56, query 128.52), λ 128, strict digest
127.21. **Calculated, not proved**, and resting on the powers-batching proof (internally reviewed only).

## 2. The entry in short

One transaction with 10 inputs, every one locked by the same bare script R.

| input | role | difference from the baseline |
|---|---|---|
| 0 | HEAD | also evaluates constraints [23, 53) itself (`hpart`); reads PER from input 1 instead of computing the periodic columns (`pub`) |
| 1 | CODE 1 | evaluates constraints [0, 16); computes the periodic columns in the Lagrange basis (`per`) and requires its PER push to equal them byte for byte (`pub`) |
| 2 | CODE 2 | evaluates constraints [16, 23); reads PER from input 1 (`pub`) |
| 3 | FIN | 18 queries instead of 24 (table of 294 B) |
| 4 to 9 | QRY | three queries each (6 inputs instead of 8); the path item is cut into one piece per tree (`ptree`); rate 2^-12, so paths are 3 levels longer |

The function table is compacted (`compact=prof`: outlining and renumbering, machine-checked to expand
back to the uncompacted table byte for byte on every build). The constraint program is pushed in
75-byte chunks (`dagChunk`).

## 3. Where each part of the argument is

| change | argument | state |
|---|---|---|
| parameters (rate, queries, PoW bits) | form: SOUNDNESS-T8 §5, §7 group V hold for any rate; numbers: exp-params RESULTS.md "Independent review" | numbers not in SOUNDNESS-T8; **no written argument that the PoW does not amortize** (RULES §7) |
| `dagChunk`, `ptree` | covered by SOUNDNESS-T8 §7 rows V and Q7 (same bytes, same order) | covered |
| `hpart` (three ranges) | Lemma 9 with three ranges; layout-x NOTES §4.4 | text of Lemma 9 needs the edit |
| `compact=prof` | layout-x NOTES §4.1 (new lemma: OP_INVOKE of a straight-line body) | **not in SOUNDNESS-T8**, one reader |
| `per` | layout-x NOTES §4.5 (Lagrange identity, slot bound) | **not in SOUNDNESS-T8**, one reader |
| `pub` (new cross-input value PER, owner CODE 1) | layout-x NOTES §4.6 (follows Lemma 9's ACC pattern) | **not in SOUNDNESS-T8**, one reader |

RULES §8: item 1 (`export-entry-x.mjs --check`) done; item 2, 3 partial (above); item 4 not needed
(one transaction); item 5 below; items 6 and 7 missing.

## 4. Bounds

- **Size: fixed.** Every push has a fixed length. The transaction is 82,502 B plus the serialized
  outputs (82,536 B for one P2PKH output, 82,616 B for output profile 3).
- **Op-cost: measured, not bounded.** Worst input over the 40 scored runs: CODE 2 at 90.58 %.
  QRY inputs 80.5 to 80.9 %. No argument shows that no honest proof passes 100 %.
- **Hash iterations:** at most 656 per input (a QRY input), of 4,757 allowed.

## 5. Assumptions and not covered

As in the baseline entry's ARGUMENT.md §4 and §8 (random oracle, collision resistance, powers
batching, DEEP-ALI front end, simulation extractability, replay not prevented, proof lanes not
range-checked). In addition: OP_INVOKE semantics on BCHN were checked on libauth only; no BCHN node
run was made for this code.
