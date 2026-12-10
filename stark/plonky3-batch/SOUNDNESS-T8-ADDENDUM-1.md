# SOUNDNESS-T8, addendum 1: the candidate B28 + P1

Date: 2026-12-09. Research only. Written by one author; **reviewed internally** by one reader who did not write
it (2026-12-09, §13) and by a second reader with independent tools (2026-12-09, §14), at the same level as
`SOUNDNESS-T8.md`. Not reviewed externally.

This addendum extends `SOUNDNESS-T8.md` (the reviewed argument for layout a′, set Z128, cap 5) to the candidate
of `CANDIDATE.md`: parameter set B28 with layout options P1 in one transaction. It does not repeat what is
unchanged. Section numbers in the form "T8 §n" refer to `SOUNDNESS-T8.md`.

- **Code under argument:** bch-zk-verifiers `wip/stark-candidate` at b8d03e4 (`onchain/genn.mjs`,
  `onchain/layout-x/genx.mjs`, `onchain/layout-x/compact.mjs`, `onchain/layout-x/layoutx.mjs`). The commit that
  adds this file adds measurement and guard scripts only (§10); no verifier byte changes.
- **Set B28:** `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28`. Rate 2^-12, 18 queries, PoW batch / commit /
  query 28 / 13 / 23 bits, cap 5, one arity-8 fold, final polynomial 2^8, SHA-256, Goldilocks, D = 3.
- **Options P1:** `ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50`. One transaction, 10 inputs:
  0 HEAD, 1 CODE 1, 2 CODE 2, 3 FIN, 4..9 QRY (queries [0,3), [3,6), ..., [15,18)).
- **Calculator:** zk-verifier-bench `wip/stark-candidate` at 10bf859, `stark/calc/stark_bits.py` 1.0.0 on the
  set's verifying key; `crosscheck.py` against `research/pq-stark/design-t8/params8.py`: no difference.
- Every λ carries T8's label: **"JB; powers batching by [BCIKS20] Thm 7.2, FRI step proved in BATCHING-PROOF.md
  (internally reviewed, not externally)"**. Calculated, not proved.

## 1. Result

| # | difference from the reviewed baseline | where | status after this addendum |
|--:|---|---|---|
| 1 | parameter set B28 | §2 | **argued** (T8 §5 lemmas at B28's shape; numbers recomputed); rests on powers batching as T8 does |
| 2 | proof-of-work bits 28 / 13 / 23 | §3 | **argued in the random-oracle model; the per-round +g rule (A-PoW) is ethSTARK documentation 1.2, Theorems 6 and 8** (read in full in the second review, §14); counted in oracle queries |
| 3 | function-table compaction (`compact=prof`) | §4 | **argued** (Lemma C), relative to the libauth semantics of OP_DEFINE / OP_INVOKE; **BCHN conformance OPEN** |
| 4 | periodic columns in the Lagrange basis (`per`) | §5 | **argued** (Lemma L); exact for every ζ |
| 5 | new cross-input value PER (`pub`), owner CODE 1 | §6 | **argued** (Lemma PER) |
| 6 | three constraint ranges (`hpart=16:23`) | §7 | **argued** (Lemma 9′, replaces T8 Lemma 9 for this layout) |
| 6b | `dagChunk=75`, `ptree` | §7 | covered by T8 §7 rows V and Q7 (same bytes in the same order) |
| 7 | size and op-cost bounds | §8 | **size: closed** (constant for every accepted spend). **Op-cost: OPEN** (measured, not bounded; not a soundness matter) |

Owner table for the candidate: §9. Tests run for this addendum: §10.

**Label for the candidate after the review of §13:** "measured, calculated ≥ 128, **reviewed (internally)**",
the baseline's label. Conditions (a) and (b) of the first version of this paragraph are met: an independent reader
checked §2–§9 against the generated code and accepted A-PoW as T8 §3's grinding rule, which the reviewed baseline
already uses (§3.2). Condition (c), a BCHN node run, is open for the baseline too; it is RULES §8 item 7 and blocks
the bench status `reviewed`, not the internal label. Op-cost (§8.3) does not block the soundness label; it blocks
a completeness claim (RULES §8 item 5, also open for the baseline).

## 2. The parameter set B28 (T8 §1, §5, §6 restated)

### 2.1 Shape

From the verifying key (calculator `inputs`, and `vkxA` on the T0 vectors):

| | Z128 cap 5 (T8) | B28 |
|---|--:|--:|
| log blowup (rate) | 9 (2^-9) | 12 (2^-12) |
| trace rows (ZK doubled) | 2^10 (2^11) | same |
| LDE height (input trees) | 2^20 | 2^23 |
| FRI: one arity-8 fold, tree height; final polynomial | 2^17; 2^8 | 2^20; 2^8 |
| queries Q; index bits | 24; 20 | 18; 23 |
| PoW batch / commit / query | 20 / 2 / 24 | 28 / 13 / 23 |
| batched openings per height t_h | {20: 94} | {23: 94} |
| [ADK] list size L at m = 5 | 2,572.56 | 20,580.49 |
| path bytes per query (3 input trees and the FRI tree, depth − cap levels, × 32) | 1,824 (57 digests) | 2,208 (69 digests) |
| TBL | 312 B | 294 B |

The AIR, DAG (53 constraints, degree 4), quotient chunks (8), opening points (2), random codewords (3), salt (2
elements), cap 5 and digest (32 B) are unchanged. The shape checks pass: strict FRI height, full arity, hiding
budget (calculator `shapeChecks`, `zk.hidingBudget`). Mixed heights do not occur (one table), so Lemma 4's
roll-in charge and Lemma 3's per-height split are not used.

### 2.2 Round terms

Same lemmas as T8 §5, same formulas; only ρ, N_max, Q and the PoW bits change. q = p^3, m = 5.

| round | lemma | raw (no PoW) | PoW | total | Z128 total (T8) |
|---|---|--:|--:|--:|--:|
| ALI | T8 Lemma 1, Σ L·\|C\|/q, \|C\| = 53 | 171.94 | – (no site) | 171.94 | 174.94 |
| DEEP | T8 Lemma 2, L²·num/q | 149.17 | 0 (ood) | 149.17 | 155.17 |
| batch | T8 Lemma 3, (t − 1)(A0 + B1) at N = 2^23, t = 94 | 105.83 | 28 | **133.83** | 136.33 |
| fold1 | T8 Lemma 4 without roll-in, (a − 1)·A0·(N_out/N)² + a·B1 | 115.56 | 13 | **128.56** | 128.06 |
| query | (√ρ·(1 + 1/2m))^Q, 5.8625 bits per query | 105.52 | 23 | **128.52** | 128.70 |
| **λ_IOP** | min | | | **128.52 (query)** | 128.06 (fold1) |

- λ = min(λ_IOP, 4h) = 128; strict [BGKTTZ] digest reading 127.21 (unchanged, h = 32).
- Preprint sensitivity (DKT26 line count, never ranked): 130.46.
- m is a parameter of the analysis, chosen once for all rounds. λ_IOP over m: m = 3: 127.00 (query); m = 4: 127.94
  (query); **m = 5: 128.52**; m = 6: 126.87 (fold1); m = 8: 124.17 (fold1). Only m = 5 reaches 128.
- Margins over 128: query 0.52, fold1 0.56, batch 5.83. The two binding rounds do not use the powers factor;
  both use grinding (§3).
- PoW needed per round to reach 128: batch 22.17, fold1 12.44, query 22.48 bits. Each site is ≤ 28 (RULES §7).
- Fold1 read exactly as [BCIKS20] Thm 7.2 (a − 1)·max(A0(N_out), B1(N)) gives the same 128.56 (B1(N) is 41.17
  bits smaller than A0(N_out), and 47.17 bits smaller than A0(N)).
- Fold1 in the two published forms (§14): [ADK] Thm 2 item 4, (a − 1)(ε3/a² + B1), gives 128.56; the ethSTARK
  documentation 1.2, Thm 5 item 4, prints a in place of a − 1, ε3/a + a·B1, and gives 128.37. The as-built fold is
  a curve of degree a − 1 = 7 in β (three halvings with β, β², β⁴), which is the [BCIKS20] Thm 7.2 case. Both forms
  stay above 128 for B28. (For Z128 the same two forms give 128.06 and 127.87.)
- Without the PoW credit on the batching and commit rounds (PoW counted at the query site only, as the ethSTARK
  code does): 110.39 (m = 3, batch round). Without any PoW credit: 105.52 (m = 5, query round). Z128: 120.89 and
  106.69. `exp-params/round-terms.py` prints all of these from the printed formulas, without the calculator.

Reproduce: `python3 stark_bits.py --vk <vk of B28>`; the raw terms by calling `term_ali`, `term_deep`,
`term_batch`, `term_folds`, `term_query` of the same file at m = 5.

### 2.3 What rests on the powers-batching proof (T8 §6 for B28)

| item | what depends on it | B28 | if the proof failed |
|---|---|---|---|
| batching round, factor (t_h − 1) = 93 | T8 Lemma 3 | 133.83 (**5.83 over 128**) | the bound would have to be redone. Unlike Z128, **batch PoW is already at the RULES cap of 28 bits**, so there is no free knob left at this site: a larger constant would need another set (for example the rate of Z128, whose batch round has 8.33 bits of margin at 20 bits of PoW) |
| per-height splitting | T8 Lemma 3 (T0) | not used (one height) | – |
| curve of degree a in a roll-in | T8 Lemma 4 (T2) | not used (no roll-in) | – |
| ALI with powers of α | T8 Lemma 1 (Schwartz–Zippel) | 171.94 | 43.9 bits of slack |

- Independent batching challenges ([ADK] Thm 2 with Thm 7.4) would give 140.37 bits at batch PoW 28; the powers
  factor costs 6.54 bits, as for Z128.
- Set B (batch PoW 23) would have had a margin of 0.83 bits here. B28 was chosen for that reason
  (exp-params RESULTS.md, "Independent review").
- Not dependent on powers batching: ALI (apart from the standard item 4), DEEP, fold1 (no roll-in), the query round
  and the digest term. So B28's binding rounds (query 128.52, fold1 128.56) do not depend on it; they depend on
  grinding instead (§3).

## 3. Proof of work: charging and non-amortization

### 3.1 The PoW as built

Transcript order (T8 §4 rows 6–8, B28 bit counts). The transcript is a chain of SHA-256 digests: each observation
step replaces the state d by SHA-256(d ‖ observed bytes) (`genn.mjs` `obs`), byte-identical to Plonky3's
`SerializingChallenger64<HashChallenger<Sha256>>`.

| site | state d before it binds | PoW | challenge drawn from the PoW digest e = SHA-256(d ‖ w) |
|---|---|--:|---|
| batch | domain seed and degree bits, main cap, ROOT, NF, CTX, quotient and random caps, PCS separator, every opened value | 28 | α′ (bytes 16..23, 8..15, 0..7 of e) |
| commit (one FRI round) | the above, the batch witness, FRI separator, FRI cap | 13 | β_0 (bytes 16..23, 8..15, 0..7 of e) |
| query | the above, the commit witness, the final polynomial | 23 | the 18 indices: 3 from e, then 4 per further digest SHA-256(e), SHA-256(SHA-256(e)), ... |

- The check (`powCheck`, `genn.mjs` line 175, inside the shared transcript function TRN): observe the 8-byte
  witness w, take the 64-bit field from bytes 24..31 of e (`POP8`), require it ≡ 0 mod 2^g. The PoW bits and the
  challenge bits are disjoint bits of e, or bits of later digests computed from e.
- TRN runs in HEAD, CODE 1, CODE 2 and FIN, so each of these four inputs checks every PoW. The bit counts are
  compiled constants of TRN: `guards-x.mjs` check C finds `2^28`, `2^13`, `2^23` followed by `MOD 0
  NUMEQUALVERIFY`, in this order, in the uncompacted TRN body; R pins the code through the blob hashes.
- No challenge is drawn from the digest that precedes a PoW. `powCheck` starts with `obs`, which drops the unread
  bytes r of the previous digest before it observes w; so at each of the three sites every challenge bit comes from
  e = SHA-256(d ‖ w) or from digests computed from e (`genn.mjs` lines 170–175; review §13).
- The witness is observed raw (8 bytes, no `< p` check; T8 §9.2). That only enlarges the set of candidate inputs;
  each candidate is still one oracle query.
- RULES §7 asks that the nonce be hashed with the full transcript state and checked in Script. Both hold: d is
  the chained digest of everything observed before the site.

### 3.2 Lemma P (grinding, random-oracle model)

Model SHA-256 as a random oracle H with 256-bit outputs, in the plain (non-relativized) model: the relation M1
does not evaluate H (its hash is Poseidon2), and nothing the verifier checks is computed by the statement.

**Lemma P.** Let round i of the IOP have round-by-round error ε_i (T8 §5) and let a PoW of g_i bits precede its
challenge. For any single oracle query x, the probability that x lets a doomed transcript state leave doom in
round i is at most 2^−g_i·ε_i (plus events already counted in the digest term).

*Proof.* Such an x must have the form d ‖ w with d a round-i state. Its answer e = H(x) is uniform and independent
of all earlier answers, because x is a fresh query (a repeated query gives the same answer and gains nothing).
The state leaves doom only if (a) the 64-bit field of e that the PoW reads is ≡ 0 mod 2^g_i, probability 2^−g_i,
and (b) the challenge derived from e is bad, probability ≤ ε_i. The challenge uses other bits of e, or H applied
to e; in the random-oracle model those are independent of (a), unless e collides with an earlier query input,
which the digest term of [BGKTTZ] Cor. 5 already counts. A challenge sample ≥ p is rejected, not redrawn, so (b)
is at most ε_i. Hence the bound 2^−g_i·ε_i. ∎

**Composition.** Each oracle query is useful in at most one round: the state d of a site chains every earlier
message, so the same d at two different sites, or in two transcripts that differ before the site, needs a
collision (digest term). Summing Lemma P over the Q_H queries of the prover gives
ε_FS ≤ Q_H·max_i 2^−(λ_i + g_i) + 3(Q_H² + 1)/2^{8h}, which is [BGKTTZ] Cor. 5 with λ_IOP = min_i(λ_i + g_i).
This is how T8 §3 ("grinding adds g bits to the round whose challenge it precedes") and the calculator count PoW.

**Non-amortization.** A PoW is non-amortizing if k distinct accepted puzzle–solution pairs cost about k times the
work of one (Bünz, Chen, Guan, "It Takes Two: Proofs of Work for Fiat–Shamir", ePrint 2026/2326; read from the
abstract only). The prefix PoW here has this property in the random-oracle model, directly from Lemma P:
- *Across attempts at one site:* each try is a fresh oracle query that succeeds independently with probability
  2^−g; k successes need about k·2^g queries in expectation.
- *Across sites:* the state of a later site chains the witnesses and messages of the earlier sites, so a solution
  found for one site is not a solution for another, and no work can start before the state exists.
- *Across proofs:* the state binds the statement (ROOT, NF, CTX) and every commitment. Two proofs share a state
  only if they share the whole transcript prefix, and then they share the same single query.
- *Precomputation:* none is possible before the state d is known, and d is an oracle output.

**Published support (second review, §14).** The first version of this section could not retrieve the sources
(HTTP 403). They were read on 2026-12-09 from archived copies:
- **ethSTARK documentation, version 1.2 (July 2023), ePrint 2021/582, §6.3 and §7** (read in full). §6.3 defines
  the *grinded IOP* for a vector of grinding parameters (z_1, ..., z_k), one per round: in round i the prover sends
  an extra message pow_i, the verifier sends z_i extra random bits and accepts only if they are all zero.
  **Theorem 6:** if the IOP has round-by-round soundness (ε_1, ..., ε_k), the grinded IOP has round-by-round
  soundness (ε_1·2^−z_1, ..., ε_k·2^−z_k). **Theorem 8:** the BCS-compiled non-interactive argument of the grinded
  IOP has soundness error at most T·max_i{ε_i·2^−z_i} + 3(T² + 1)/2^κ against T-query provers. Its own 128-bit
  example uses z_i = 4 on the batching and commit rounds and z_k = 20 on the query round. This is Lemma P and its
  composition: the extra bits are the low g bits of the word read from bytes 24..31 of e, the challenge is read
  from other bits of e (or from digests computed from e), and pow_i is the 8-byte witness.
- **Plonky3 at the pin** (`p3-security` `grinding.rs`, 0d80373) states the same rule per site (out-of-domain,
  batch combination, lookup, commit phase, query phase), citing ethSTARK §5 and [ADK] §2.
- **[ADK] §7.1.6** applies it to the query round (z_5 = 12), citing ethSTARK §6.3.
- **[BGKTTZ]** (ePrint 2023/1071) does not analyse grinding; its §1.3 says the ethSTARK documentation does.
- **"It Takes Two"** (ePrint 2026/2326): the abstract only (the paper could not be retrieved; no archived copy).
  The abstract says challenge grinding amplifies soundness and needs a non-amortizing PoW; its negative result
  is about one PoW that must also be "strong" against diagonalization. Its definitions were not checked.

What the support is and is not: a theorem in the random-oracle model that counts oracle queries, in a technical
document on ePrint by the authors of the system, not a paper reviewed at a venue. Its corollary for "λ bits"
(Corollary 3) asks for max_i ε_i·2^−z_i ≤ 2^−(λ+1) and κ ≥ 2λ + 3; with a 256-bit digest that convention gives
about 126.5 bits for this set and for Z128 alike. T8 §12 states the convention used here (λ = min(λ_IOP, 4h),
strict 127.21).

**Rule A-PoW.** In the random-oracle model for SHA-256, a PoW of g bits checked as above adds g bits to the
round it precedes: ethSTARK documentation 1.2, Theorems 6 and 8, for the transcript of §3.1. (Called
"assumption A-PoW" in the first version, when no published theorem had been read.)

*Review (§13).* A-PoW is not new to the candidate. It is T8 §3's base rule "grinding adds g bits to the round whose
challenge it precedes", which the reviewed baseline already uses: Z128's binding rounds are query 104.70 + 24 and
fold1 126.06 + 2. Lemma P is the standard random-oracle argument for that rule, and the reviewer found no gap in
it. What is new is how much the candidate leans on it (13 commit bits against 2) and the thin margins (0.52 /
0.56 bits), so the table below stays. Accepted for the internal label; an external theorem is still wanted.

**Consequences if A-PoW failed.** B28 leans on grinding more than Z128 does (commit 13 bits against 2).

| round | without any PoW credit | with PoW, A-PoW | if each grinding bit were worth only 1 − δ/g |
|---|--:|--:|---|
| batch | 105.83 | 133.83 | stays ≥ 128 for a loss δ ≤ 5.83 bits |
| fold1 | 115.56 | 128.56 | ≥ 128 for δ ≤ 0.56 bits |
| query | 105.52 | 128.52 | ≥ 128 for δ ≤ 0.52 bits |
| λ_IOP | **105.52** | 128.52 | ≥ 128 for δ ≤ 0.52 bits |

Z128 for comparison: without PoW 104.70 (query, m = 5), with PoW 128.06.

If PoW were credited at the query site only (the one site the ethSTARK code uses), the batching round would bind:
110.39 for B28 (m = 3), 120.89 for Z128 (m = 3). Theorem 6 covers every round, so this reading is not needed; it
shows how much of the candidate's figure comes from the batch and commit sites (18.1 bits, against 7.2 for Z128).

**Work against queries (estimate, not part of the bound).** The bound counts oracle queries. In work, one PoW
try is one SHA-256 compression of a single 64-byte block: d fills words 0–7, w words 8–9, padding the rest. The
first 8 rounds depend only on d, and the field the check reads is fixed a few rounds before the end, so a grinder
can skip about 11 of 64 rounds per try. That is a constant factor of about 64/53, or about 0.27 bits per grinding
round. It does not grow with the number of tries, so it is not amortization. Counted in work, query and fold1
would be about 128.25 and 128.29. We report query counts, as T8 and the calculator do.

## 4. Lemma C: function-table compaction (`compact=prof`)

### 4.1 What changes

`genx.mjs` builds the uncompacted function table T (65 functions for P1, including the 10 roles and 14 DAG ops).
`compact.mjs` `compactTable` returns T′ (139 functions: the 65 plus 74 helpers) by two rewrites:
- **outline:** a run X of consecutive instructions of some body is moved into a helper h, and each occurrence of X
  is replaced by `<h> OP_INVOKE`;
- **renumber:** identifiers of functions that are only reached by static calls are reassigned.

A *static call* is a push directly followed by OP_INVOKE; any other OP_INVOKE is *computed*. The two blobs define
T′ (`<body> <id> OP_DEFINE` per function) and the last blob ends with the dispatch, which is not in the table.

### 4.2 Statement

**Lemma C.** Fix a transaction tx′ that uses code built from T′, and let tx be the same transaction with code
built from T: the two blob pushes (inputs 1 and 2) and R's two hash constants replaced, everything else equal. Every
cross-input read is independent of the blob lengths (R reads the first push of inputs 1 and 2 with a checked header;
PARSE_H reads input 0, PARSE_F input 3, ACC_j and PARSE_P read fixed-length tails of inputs 1 and 2), so each
role reads the same values in tx and tx′. Run an input once in tx′ and once in tx (same dispatch, same witness
items apart from the blob). If the tx′ run accepts, then the tx run executes the same
sequence of instructions apart from static-call pairs `<id> OP_INVOKE`, on the same stack and alternate-stack
contents at corresponding points, and every check (VERIFY, EQUALVERIFY, NUMEQUALVERIFY, the final stack) has the
same inputs and outcome in both runs.

Consequence: the soundness argument for the uncompacted P1 code (§5–§7 and T8, which argue only about which checks
run on which values) applies to the deployed T′ code. Resource limits (op-cost, control-stack depth, stack depth)
are not part of that argument: a run that breaks a limit rejects, so a limit can only turn an accept into a reject.

### 4.3 Proof

The proof uses five facts. Each is either checked on every build or checked by `guards-x.mjs` (§10), and the
facts rest on the OP_DEFINE / OP_INVOKE semantics of the BCH 2026 functions upgrade as libauth implements them.

1. **Inverse (every build).** `expandTable(T′)` inlines every helper and maps each renumbered identifier back;
   `compactTable` throws unless the result equals T body for body, byte for byte (guards-x A6 repeats it: 65/65).
   Both rewrites work on decoded instructions (`compact.mjs` `decode`, `tokens`), so a helper body is a sequence of
   whole instructions: no push is split between a helper and its caller, and byte equality is instruction equality.
2. **Helper bodies are straight-line and position-free (guards-x A3).** None of the 74 helper bodies holds IF,
   NOTIF, ELSE, ENDIF, BEGIN, UNTIL, OP_RETURN, OP_NOP, OP_DEFINE, OP_CODESEPARATOR, OP_ACTIVEBYTECODE, a
   signature check, or a computed OP_INVOKE. In addition no body of T′ at all, and not the dispatch, holds
   OP_RETURN, OP_NOP, OP_DEFINE, OP_CODESEPARATOR, OP_ACTIVEBYTECODE or a signature check (A8). So no instruction
   that moves between functions can observe where it sits.
3. **Computed targets keep their identifiers (A1, A2, A4).** The only computed OP_INVOKEs are in D_RUN (the
   constraint-program interpreter) and in the dispatch. Their targets are the 14 DAG ops (identifiers 100..113,
   bytes of the constant constraint program) and the 10 roles (1000..1009, `1000 + 100·kind + input index`; kind
   is the constant 0 in a one-transaction plan, and the dispatch pins the input count to 10). Both sets keep their
   identifiers; no other function has an identifier in 100..113 or at 990 and above (the others use 1..140,
   outside 100..113). The dispatch holds no static call, so it needs no renumbering.
4. **One definition per identifier (A5).** The blobs define 139 identifiers, each once, before the dispatch runs.
   R defines both blobs, then invokes blob 1 and blob 2; blob 2 ends with the dispatch. So every call, static or computed,
   resolves to the T′ function with that identifier.
5. **OP_INVOKE semantics.** OP_INVOKE pops the identifier and evaluates the body on the same stack and alternate
   stack, then continues after the call. The body's own conditionals must be balanced; helpers have none. In a
   branch that is not executed, the push and the OP_INVOKE are skipped together, exactly as X would be.

Induction over the T′ execution. Consider one step:
- a non-call instruction: the same instruction is at the corresponding point of T's expansion (fact 1);
- a helper call `<h> OP_INVOKE`: pushes h and pops it again, then runs body(h), whose expansion is exactly the X it
  replaced (facts 1, 2, 5); X has no control flow, so it is either executed whole or skipped whole, in both runs;
- a renumbered static call `<n′> OP_INVOKE`: runs T′[n′], whose expansion is T[n] for the original identifier n
  (facts 1, 4);
- a computed call: the identifier is computed from the same values (program bytes, input index) and names a
  function that kept its identifier (fact 3), whose expansion is its T body.

So the sequence of non-call instructions, and the stacks they act on, are the same. The only extra effects in T′
are: one identifier item on the stack between its push and the OP_INVOKE; one control-stack frame per active call
(deepest static chain below a role 7 in T′, plus the blob and role frames: 9, limit 100; A7); and 201 op-cost per
call (19,332 calls per transaction instead of 5,912). ∎

### 4.4 Evidence and what is open

- `check-trace.mjs` (the review's execution-level check, independent of compact.mjs) on all 24 B28 T0 statements:
  240 of 240 inputs execute the same instruction sequence with and without `compact`, with the identifier pushes and
  OP_INVOKEs left out (`results/candidate/check-trace-b28-p1.txt`). It only covers accepting runs; rejecting runs
  rest on facts 1–5.
- `inline-check.mjs` (second review, §14; own decoder, no use of `compact.mjs`) works on the deployed bytes: R
  rebuilt from the blob hashes, definitions parsed from the blobs, every body balanced in IF/ENDIF and BEGIN/UNTIL,
  no position-dependent opcode anywhere, D_RUN called 32 times, each time directly after the push of a chunk that
  parses as whole DAG instructions with op bytes 100..113; and every static call inlined recursively: the 24
  computed-call targets (DAG ops 100..113, roles 1000..1009) have **byte-identical fully inlined bodies** with and
  without `compact` (`results/candidate/inline-check-b28-p1.txt`, 14/14; statements 0, 7, 13, 23). This is a
  static statement, so it covers rejecting runs too.
- `exec-profile.json` was measured on Z128 proofs. It only decides which sequences are outlined (pricing); facts
  1–5 hold for whatever it decides.
- **OPEN: BCHN conformance.** Facts 4 and 5 are libauth's semantics. They match the functions upgrade as we read
  it, but no BCHN node has run this code (139 definitions, about 19,000 calls per transaction). A BCHN difference
  would most likely turn accepts into rejects (completeness), but that is not shown.

## 5. Lemma L: periodic columns in the Lagrange basis (`per`)

### 5.1 What changes

The 11 periodic columns of M1 have period m = 32 (`lm = 5`). In the baseline, `AIRPRE` evaluates each as
g_c(y) = Σ_{i<32} coef_{c,i}·y^i at y = ζ^(n/32). With `per` (`genx.mjs` lines 172–249) it evaluates
G_c(y) = Σ_{r<32} w_{c,r}·N_r(y), with N_r(y) = Π_{j≠r}(y − ω^j), ω = g_N^(n/32), and
w_{c,r} = g_c(ω^r)·ω^r / 32.

### 5.2 Statement

**Lemma L.** For every y ∈ F_{p^3}, the values the `per` code leaves in `pa<k>_<c>` are the canonical lanes of
g_k(y). In particular they equal the baseline's values for every ζ, not just with high probability.

### 5.3 Proof

1. **Identity.** ω is a primitive 32nd root of unity (checked at build: ω^32 = 1, ω^16 = −1). For r ≠ s,
   N_r(ω^s) = 0, and N_r(ω^r) = Π_{j≠r}(ω^r − ω^j) = 32·ω^(−r) (the derivative of y^32 − 1 at ω^r). So G_c has
   degree < 32 and G_c(ω^s) = w_{c,s}·32·ω^(−s) = g_c(ω^s) for all 32 points s. Two polynomials of degree < 32 that
   agree on 32 points are equal: G_c = g_c as polynomials over F_p, hence at every y in the extension field. The
   form has no division, so there is no exceptional y.
2. **Constants.** w_{c,r}, ω, ω^(−1), ω^31 are reduced constants computed at build time from the VK's
   coefficients; the build also compares both forms at 64 points for every column and throws on a difference (a
   check of the code that computes w, not needed by step 1).
3. **Arithmetic, all operands reduced.** y is a reduced output of `b.sq`. Each factor y − ω^j is computed as
   (y_0 − ω^j + p) mod p with both terms < p, so it is non-negative. The suffix products (pass 1, `SUF5`, 31
   iterations plus the final push) and prefix products (pass 2, `LAG5`, 32 iterations) use `MULE` / `MM`, whose
   outputs are reduced (T8 §9.1). Loop counts are constants. No proof-supplied lane enters: §9.1 of T8 is not
   touched.
4. **Order of the alternate stack.** Pass 1 pushes suf_31 (= 1), suf_30, ..., suf_1 in its loop and suf_0 after it,
   three lanes each; pass 2 pops three lanes per step for r = 0, 1, ..., 31, so step r gets suf_r and computes
   N_r = pre_r·suf_r with pre_0 = 1, pre_{r+1} = pre_r·(y − ω^r). Nothing else touches the alternate stack between
   the passes (the loop counter is on the main stack).
5. **Packing.** Row r of w (only the columns up to the last non-zero one; `perOrder` fixes the column order) is
   unpacked into 17-byte slots, one 8-byte lane per slot, and multiplied by each lane of N_r, then added into pk_c.
   Each slot of pk_c is Σ_r N_r[c]·w_{k,r} < 32·p² < 2^133. A slot is read with the signed `BIN2NUM` and must stay
   below 2^135: it does, so slots do not overlap and none is negative. Each slot is then reduced with `P MOD`, so
   the result is canonical in [0, p). ∎

Evidence beyond the proof: every honest run checks CODE 1's range value against ACC_1, which the JS model computes
with the coefficient form; 24 + 16 B28 statements and 24 Z128 statements were accepted.

## 6. Lemma PER: the published periodic values (`pub`)

### 6.1 What changes

CODE 1's unlocking is BLOB ‖ PER ‖ ACC_1. PER is 264 B: the 33 lanes (3 extension lanes × 11 columns, lane-major,
columns in `perOrder`) of the periodic values at ζ, 8 bytes little-endian each. CODE 2 and HEAD (for its own range)
read PER instead of computing the periodic values.

### 6.2 Statement

**Lemma PER.** If every input of the transaction accepts, then the periodic values that CODE 2 and HEAD use are
the canonical lanes of g_k(ζ^(n/32)), k = 0..10, for the ζ of this transcript; that is, the values they would have
computed themselves.

### 6.3 Proof

1. **Input 1 runs CODE 1.** Every input runs R, which checks both blob hashes; the dispatch (in blob 2) requires 10
   inputs and every input's locking = R, and invokes role 1000 + input index. So input 1 runs CODE 1 (role 1001).
2. **The owner check.** CODE 1 requires DEPTH 3, then SIZE(ACC) = 24 and SIZE(PER) = 264 (`codeRole`, owner
   branch). It derives ζ from HEAD's and FIN's pushes (T8 Lemma 9: exact parse, same bytes as HEAD's own items),
   computes the periodic values in `AIRPRE` (Lemma L: canonical lanes of g_k(y)), writes each value v as
   `v 9 NUM2BIN 8 SPLIT DROP` (8 bytes LE; v ∈ [0, p) so the 9th byte is 0) and requires the concatenation to
   equal PER (`EQUALVERIFY`). Only the canonical encoding of the true values passes.
3. **The readers read exactly PER.** BCH consensus requires the unlocking bytecode to be push-only with minimal push
   encodings. With DEPTH 3 and those two sizes, input 1's unlocking ends with `4d 08 01` ‖ PER ‖ `18` ‖ ACC_1
   (264 B needs PUSHDATA2; 24 B a direct push). `PARSE_P` takes the last 3 + 264 + 25 = 292 bytes of input 1's
   unlocking (OP_INPUTBYTECODE), requires the first 3 to be `4d 08 01` and the byte after the next 264 to be `18`, and returns
   those 264 bytes. The remainder is then exactly 24 bytes, so no other split is possible.
4. **Same ζ.** HEAD uses its own items; CODE 1 and CODE 2 parse input 0's and FIN's unlocking with exact push
   headers and nothing left over; all derive ζ with the same TRN function (fact 4 of Lemma C). So the three
   inputs work with one ζ (T8 Lemma 9, "values cross inputs only as pushes their owner checks").
5. **Use.** The readers convert PER with `RDV` (8-byte lanes to numbers); the lanes are canonical by step 2, so the
   numbers are in [0, p) and equal the values of step 2. ∎

PER is the second value that crosses inputs into a constraint check (after ACC_j); it follows the same pattern:
one owner that recomputes and compares bytes, fixed-length parsing by the readers, and acceptance of every input.

Tests (layout-x `test-x.mjs`, family `xopt` with the owner check, and family `mix`): PER flipped at bytes 0, 100
and the last, lanes swapped, a lane set to 2^64 − 1, zeros, one byte short and long, PER missing, PER and ACC in the
other order, an extra PER push on CODE 2, PER of another proof and of another statement. On B28 the 1-transaction
sweep gave 1,007 cases, 0 unexpected, 150 `xopt` cases and 70 owner checks (`results/candidate/
test-x-1tx-b28-p1.json`); on Z128, 4,571 production cases (NOTES §3).

## 7. Lemma 9′: the candidate's transaction (replaces T8 Lemma 9 for B28 + P1)

**Lemma 9′.** If every input of the 10-input transaction accepts, the checks performed together are exactly those
of the single-input verifier on one proof, for the statement (ROOT, NF, CTX of this transaction's outputs).

- **Code and graph.** As T8 Lemma 9: every input's locking is R (P2S, 118 B); R reads the two blobs from inputs 1
  and 2 (header checked), checks their SHA-256 against its constants, defines and invokes them. Blob 2's dispatch
  requires exactly 10 inputs and every locking = R, and runs role 1000 + input index. The function table is T′
  (Lemma C reduces it to T). The transaction kind is the constant 0; no token is read (a statement token on input
  0's coin is not inspected; CTX covers output tokens).
- **HEAD's pushes** (ROOTS 3,072 B, OOD 2,256, BPOW 8, FROOTS 1,024, CPOW 8, QPOW 8, NF 32, CTXW 32): HEAD checks
  DEPTH 8 and every size, NF lanes < p, CTXW = `ctxCode` of the outputs, and the transcript with every PoW (§3).
  CODE 1, CODE 2 and FIN parse the same bytes from input 0 and re-run TRN.
- **Three constraint ranges.** C = 53. CODE 1 evaluates [0, 16), CODE 2 [16, 23), HEAD [23, 53). The ranges are
  constants of the roles; `buildA` throws unless they are integers that partition [0, 53) in order (guards-x B: six
  bad cuts refused). For a range [lo, hi), the DAG program leaves A_[lo,hi) = Σ_{i∈[lo,hi)} α^(hi−1−i)·c_i
  (Horner over the range, as in T8 Lemma 9).
  - ACC_1 = A_[0,16): CODE 1 computes it and compares `ENC` of its result with its ACC push (canonical, T8
    Lemma 9 "ACC canonicity"). ACC_2 = A_[16,23): CODE 2 likewise.
  - acc_H = A_[23,53): HEAD computes it on copies of OOD, α, ζ and NF, with PER for the periodic values (Lemma
    PER), and it never leaves HEAD.
  - HEAD reads ACC_j as the last 25 bytes of input j's unlocking (`18` ‖ 24 bytes). CODE 1 pins DEPTH 3 and CODE 2
    DEPTH 2, and ACC is each one's last push, so HEAD reads exactly ACC_j.
  - HEAD checks ACC_1·α^37 + ACC_2·α^30 + acc_H = q(ζ)·Z_H(ζ)·Dd^maxScale. Since
    α^(53−16)·Σ_{i<16} α^(15−i)c_i = Σ_{i<16} α^(52−i)c_i, α^(53−23)·Σ_{16≤i<23} α^(22−i)c_i = Σ α^(52−i)c_i and
    acc_H = Σ_{23≤i<53} α^(52−i)c_i, the left side is Σ_{i<53} α^(52−i)·c_i, the full Horner fold of T8 S4's
    single-input AIR check. HEAD also checks Z_H(ζ) ≠ 0 and ζ^n ≠ −1, as before.
  - The values in each range: OOD lanes (raw, congruent by T8 §9.1, same interpreter ops), α and ζ (transcript),
    NF (< p), ROOT and the program (constants), selectors and Dd (from ζ), periodic values (Lemma L for CODE 1,
    Lemma PER for CODE 2 and HEAD).
- **TBL** (294 B: 18 three-byte indices, α′, β, DEEP point constants, A sums): FIN recomputes every field and
  compares bytes, as before. QRY reads it.
- **Queries.** Six QRY roles with the constant ranges [0,3), ..., [15,18), which partition [0, 18) (checked when the
  plan is built). Each checks DEPTH = 2·(hi − lo), the blob size (944 B) and the path size (2,208 B) of each query,
  runs the S5 query function and climbs each tree to its cap entry in HEAD's caps.
  - `ptree`: after the size check the path item is cut at the fixed offsets 576, 1,152, 1,728 into four pieces;
    climb t consumes piece t, which is the same byte range that the baseline's single climb reads for tree t, and
    each piece must be empty after its climb. Same bytes, same order: T8 row Q7.
  - `dagChunk=75`: the constraint program is the same byte string, pushed in chunks of 75 bytes; D_RUN never splits
    an op across chunks. T8 row V.
- **No second transaction.** `pub` refuses plans with more than one transaction, so T8 Lemma 10 does not apply.

## 8. Bounds: size, hash iterations, op-cost

### 8.1 Size: closed

For any accepted spend every input's unlocking has a constant length:
- HEAD: DEPTH 8 and every item's size checked; FIN: DEPTH 2 and both sizes; CODE 1: DEPTH 3, PER and ACC sizes, and
  the blob's header, length and SHA-256 checked by R; CODE 2: DEPTH 2, ACC size, blob checked by R; QRY: DEPTH
  2·(hi − lo) and both sizes per query.
- With push-only, minimal pushes (consensus), each push header is determined by the item length.

So the unlockings are 6,454 (HEAD), 6,291 (CODE 1), 6,029 (CODE 2), 6,444 (FIN) and 9,474 B (each QRY), all below
10,000 B. With the fixed transaction fields the transaction is **82,502 B plus the serialized outputs**, which the
spender chooses: 82,536 B for one P2PKH output, at most 100,000 B if the outputs serialize to ≤ 17,498 B (with at most 252 outputs; from 253 the output-count
field takes 2 more bytes). The bench
found the size constant over all 40 runs (`sizeConstant: true`).

### 8.2 Hash iterations

The executed hash operations are fixed by the code, except HEAD's CTX serialization, which hashes the outputs.
Measured: QRY 656 per input (limit 4,757), CODE and FIN 407, HEAD 408–410 over the four output profiles. With
n P2PKH outputs `ctxCode` alone uses about 0.76·n iterations (`ctx-cost.mjs`: 76 at n = 100); the binding limit
for HEAD is op-cost (§8.3), not iterations.

### 8.3 Op-cost: OPEN (measured, not bounded)

Op-cost is proof-dependent, but only slightly, and it is not part of soundness: a run that exceeds its budget
rejects. It matters for completeness (an honest proof that does not fit).

- **The instruction sequence does not depend on the proof.** `trace-invariance.mjs` on the 24 B28 T0 statements:
  every input executes one instruction sequence (opcodes and code push data) for all statements with the same
  number of outputs. HEAD's sequence has 30,237 instructions with one output and 30,280 with two; the other inputs
  have 28,588 (CODE 1), 33,686 (CODE 2), 26,804 (FIN) and 37,485 (QRY) in both groups
  (`results/candidate/trace-invariance-b28-p1.txt`). From the code: the only conditionals are in `POP8` (whose
  branch follows the fixed sampling schedule), in the thread code (not used) and in the bottom-path code (not used
  by M1); every loop count is a constant or the size of a fixed-length item.
- **What varies is the byte length of values.** The same instructions act on numbers whose encoded lengths depend on
  the proof (a lane below 2^63 has 8 bytes, above 9; raw lanes may be up to 2^64 − 1). Over 40 scored runs the
  spread per input is 6,494 (CODE 2) to 25,174 (a QRY input) op-cost.
- **Measured, with OP_DEFINE body bytes charged (bench, 40 runs):** HEAD 80.10–80.28 %, CODE 1 80.03–80.26 %,
  **CODE 2 90.44–90.58 %** (headroom 457,645, about 70 times the spread), FIN 75.86–76.23 %, QRY 80.52–80.88 %.
- **What would bound it:** a static pass over the fixed instruction sequence that charges every instruction with the
  largest encoded length its operands can have (raw lanes ≤ 9 bytes, reduced values ≤ 9 bytes, packed slots of
  fixed width). Not done. Until then the honest-proof margin is an observation over 40 + 24 runs.
- **Statement dependence (new with `hpart`).** HEAD's CTX serialization costs grow with the outputs:
  `ctx-cost.mjs` measures 17,842 op-cost for 1 P2PKH output, 947,698 for 100 and 1,093,906 for 110. HEAD's headroom
  is about 1.02 M, so **HEAD fits up to about 105 P2PKH outputs** (estimate from these two measurements, not a run
  of HEAD). In the baseline, HEAD used about 25 % of its budget, and the 10,000 B stack-item limit for the
  serialization (about 207 P2PKH outputs) bound first. This is a completeness limit of the candidate, not a
  soundness issue. The bench's output profiles (1–2 outputs) are far below it.

## 9. Owner table for the candidate (addendum to T8 §7)

Rows not listed are as in T8 §7 for layout a′. "Changed" says what differs from T8's a′ column.

**V. VK constants** (in the blobs; R checks both blobs' SHA-256)

| value | owner (script, step) | changed |
|---|---|---|
| shape: log H 23, FRI tree height 20, final length 2^8, Q 18, 3-byte indices, path 2,208 B, blob 944 B, TBL 294 B | generator (`vkxN` / `vkxA`, strict height, hiding budget); compiled into QRY, FIN, TRN | numbers |
| PoW bits 28 / 13 / 23 | TRN constants (`powCheck`), run by HEAD, CODE 1, CODE 2, FIN; guards-x C | numbers |
| constraint DAG and program | D_RUN program, 75-byte chunks (`dagChunk`) | chunking only |
| constraint ranges [0,16) / [16,23) / [23,53) | CODE 1 role, CODE 2 role, HEAD role (`dagProgram` part); partition asserted by `buildA` | three ranges (was two) |
| periodic columns: Lagrange weights w, ω, ω^−1, ω^31, column order `perOrder` | AIRPRE / SUF5 / LAG5 bodies (CODE 1); identity checked at build at 64 points | new (was the coefficient rows) |
| function table: 139 functions, identifiers | R (blob hashes); `compactTable` expand check on every build; roles 1000..1009 and DAG ops 100..113 fixed | new |
| input count 10, every locking = R, role by input index | dispatch at the end of blob 2 | count 10 (was 12) |
| QRY ranges [3k, 3k + 3), k = 0..5 | role stubs `lo hi QROLE` (roles 1004..1009) | 6 inputs (was 8) |
| R (118 B) | P2S locking of every input | blob hashes |

**S. Statement**: unchanged (NF: HEAD checks lanes < p; CTX: HEAD `ctxCode`; ROOT: constant).

**P. Proof items before the queries**: unchanged owners (HEAD's pushes, sizes above; FIN's FIN). PoW witnesses BPOW,
CPOW, QPOW: size checked by HEAD, PoW checked in TRN by HEAD, CODE 1, CODE 2, FIN (§3).

**C. Challenges and derived values**

| value | owner (script, step) | changed |
|---|---|---|
| α, ζ, α′, β_0, 18 query indices (low 23 bits) | TRN (HEAD, CODE 1, CODE 2, FIN); each field sample < p checked (`POPB`); an index is a 64-bit word mod 2^23, no `< p` check (as T8) | numbers |
| periodic values at ζ | computed by **CODE 1** (AIRPRE, Lemma L); published as PER | new owner (each CODE input computed its own) |
| selectors, Dd, Z_H(ζ) ≠ 0, ζ^n ≠ −1 | AIRPRE / AIRPRE2 in CODE 1, CODE 2, HEAD; nonzero checks in HEAD | HEAD also runs AIRPRE2 |
| TBL fields | FIN (recompute, byte compare) | 294 B |

**L. Layout hand-overs**

| value | size | owner (script, step) | readers | changed |
|---|--:|---|---|---|
| ACC_1 = A_[0,16) | 24 B | CODE 1: DAG range, `ENC`, EQUALVERIFY with its last push; DEPTH 3 | HEAD (last 25 B of input 1) | range |
| ACC_2 = A_[16,23) | 24 B | CODE 2: same; DEPTH 2 | HEAD (last 25 B of input 2) | range |
| acc_H = A_[23,53) | – | HEAD only (own range, on copies) | none | **new**, never leaves HEAD |
| **PER** | 264 B | **CODE 1**: DEPTH 3, SIZE 264, byte equality with the canonical encoding of its computed values (Lemma PER) | CODE 2 and HEAD (`PARSE_P`: last 292 B of input 1, headers `4d0801` and `18`) | **new** |
| TBL | 294 B | FIN | QRY | size |
| HEAD's and FIN's pushes | – | HEAD / FIN (sizes, DEPTH, transcript) | others parse with exact headers, nothing left | unchanged |

**Q. Per-query data**

| value | owner | changed |
|---|---|---|
| Q1 blob length | QRY: SIZE = 944 | number |
| Q7 paths | QRY: SIZE = 2,208, cut at 576 / 1,152 / 1,728 (`ptree`), each piece consumed by its climb and empty after it, last digest = cap entry | pieces |
| Q2–Q5, Q8 | unchanged | – |

No new value without an owner. The two "no owner by design" items of T8 §7 (random-codeword openings, witness
encoding choices) are unchanged.

## 10. Tests and checks run for this addendum

All on the 24 B28 T0 statements of the bench (`stark-candidate-cache/t0-b28`), libauth 3.1.0-next.8 unpatched,
P1, unless stated.

| check | result | file (`onchain/layout-x/results/candidate/`) |
|---|---|---|
| `check-trace.mjs` (compaction, execution level) | 240/240 inputs execute the same sequence with and without `compact` | `check-trace-b28-p1.txt` |
| `trace-invariance.mjs` (new) | one instruction sequence per input and output count; op-cost ranges per input | `trace-invariance-b28-p1.txt` |
| `guards-x.mjs` (new): compaction facts A1–A8, hpart refusals B, PoW constants C | 18/18 (also 18/18 on the Z128 S7 vector, PoW [20, 2, 24]) | `guards-x-b28-p1.txt` |
| `ctx-cost.mjs` (new): ctxCode op-cost against the output count | 1 to 300 P2PKH outputs | `ctx-cost.txt` |
| `inline-check.mjs` (§14): compaction, static, on the deployed bytes | 14/14; 24/24 computed-call targets inline to the same bytes with and without `compact` | `inline-check-b28-p1.txt` |
| `owner-trace.mjs` (§14): the values the owners compare, on 24 statements | 768/768: HEAD multiplies ACC_1 by α^37 and ACC_2 by α^30 and compares the full fold; PoW words mod 2^28, 2^13, 2^23 in inputs 0..3; CODE 1 compares PER; CODE 1, 2 compare ACC | `owner-trace-b28-p1.txt` |
| `exp-params/round-terms.py` (§14): round terms from the printed formulas | as §2.2 | `round-terms.txt` |
| earlier: `test-x.mjs` 1-transaction sweep, B28 + P1 | 1,007 cases, 0 unexpected (875 on the four B28 files, 132 on a Z128 file built with the same options) | `test-x-1tx-b28-p1.json` |
| earlier: bench scorer | 40/40 honest accepted, 43,312/43,312 tampers rejected | bench `score.json` |

`check-trace.mjs` and the new scripts now keep a statement output's token (as `grade-x.mjs` does). Before this
fix the six T0 statements with output profile 3 failed in check-trace's HEAD for a CTX mismatch caused by the
missing token; that was a tool bug, not a verifier finding.

The guard checks are plain rejection tests and static reads of the built code. No proof was modified and no
accepting attack was searched for.

## 11. Open items

1. **Independent review** of §2–§7: done internally (§13). An external review is open, as for T8.
2. **A-PoW** (§3.2): ~~a published theorem read in full is still wanted~~ read in the second review: ethSTARK
   documentation 1.2, Theorems 6 and 8 (§3.2, §14). Still open: the full text of ePrint 2026/2326 (abstract only).
   B28's binding rounds have 0.52 / 0.56 bits of margin and use 23 / 13 bits of grinding.
3. **BCHN run** for OP_DEFINE / OP_INVOKE with 139 functions (§4.4).
4. **Op-cost bound** (§8.3): a static worst-case pass, or accept the measured margin as an observation. HEAD's
   output-count limit (about 105 P2PKH outputs, estimate) should be stated wherever the candidate is described.
5. **Powers batching**: still internally reviewed only (T8 §13 item 2). For B28 the batch site has no PoW left
   below the RULES cap (§2.3).
6. Not run for the candidate: the S3 harness sweep with 24 statements and the promotion set (CANDIDATE.md §4).
7. The entry's `ARGUMENT.md` is written from `layout-x/entry/ARGUMENT.md`; re-export the entry whenever this file
   changes the candidate's status.

## 12. Reproduce

```sh
# bench (zk-verifier-bench wip/stark-candidate)
S='Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28'
python3 stark/calc/stark_bits.py --vk "stark/statements/private-spend/vk/$S.json" --text
python3 stark/calc/crosscheck.py research/pq-stark/design-t8 "stark/statements/private-spend/vk/$S.json"
# verifier (this branch), in stark/plonky3-batch/onchain/layout-x; T0 = t0-vectors.mjs output (CANDIDATE.md §5)
P1=ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50
node check-trace.mjs     --opt $P1 $T0/*.json     # 240/240, a few seconds per statement
node trace-invariance.mjs --opt $P1 $T0/*.json
node guards-x.mjs        --opt $P1 $T0/t0-00-*.json
node ctx-cost.mjs
node inline-check.mjs    --opt $P1 $T0/t0-00-*.json     # §14, a few seconds
node owner-trace.mjs     $T0/*.json                      # §14, about 3 minutes
python3 ../../exp-params/round-terms.py                  # §14
```

## 13. Internal review (2026-12-09)

One reader who did not write this addendum or the code checked it against the generator source and the generated
bytes of b8d03e4 (no verifier byte has changed since). Constructive only: no proof was changed and no accepting
input was built or searched for. Verdict: **pass with minor fixes**; the candidate may carry the baseline's label
"reviewed (internally)".

**Numbers (own runs).** `stark_bits.py --vk` on the B28 vk and `crosscheck.py` against `params8.py`: λ_IOP 128.52,
λ 128, strict 127.21, no difference. The five raw round terms recomputed from the formulas by hand (not through the
calculator's functions): ALI 171.94, DEEP 149.17, batch 105.83, fold1 115.56, query 105.52; L = 20,580.49;
independent challenges 140.37; PoW needed 22.17 / 12.44 / 22.48; λ_IOP over m = 3, 4, 5, 6, 8: 127.00, 127.94,
128.52, 126.87, 124.17. All as §2. One text fix (fold1 gap 41.17 bits, not 46).

**Owners in the code.** Read in `genx.mjs`, `genn.mjs` and `compact.mjs`, and in the uncompacted bodies of a build
on T0 statement 0 (`programA`, `decode`):
- CODE 1 starts `DEPTH 3 NUMEQUALVERIFY`, `ACC SIZE 24 NUMEQUALVERIFY`, `PER SIZE 264 NUMEQUALVERIFY`; after
  AIRPRE it encodes the 33 values with `9 NUM2BIN 8 SPLIT DROP` in `perItems` order and ends the step with
  `PER EQUALVERIFY`; the ACC check (`ENC`, `EQUALVERIFY`) follows the DAG range [0, 16).
- CODE 2 starts `DEPTH 2 NUMEQUALVERIFY`, `SIZE 24`; reads PER through PARSE_P and AIRPRE2.
- PARSE_P is `1 INPUTBYTECODE SIZE 292 SUB SPLIT NIP 3 SPLIT SWAP 4d0801 EQUALVERIFY 264 SPLIT 1 SPLIT DROP 18
  EQUALVERIFY` (Lemma PER step 3).
- HEAD starts `DEPTH 8 NUMEQUALVERIFY` and size checks, checks CTXW = `ctxCode`, runs TRN, evaluates [23, 53) on
  copies with PER and AIRPRE2, reads ACC_1, ACC_2 as `18` ‖ 24 bytes from the tails of inputs 1 and 2, checks
  Z_H(ζ) ≠ 0, ζ^n ≠ −1 and ACC_1·α^37 + ACC_2·α^30 + acc_H = q·Z_H·Dd^maxScale (exponent C − hi_j; the HEAD range
  ends at C, enforced by the partition check in `buildA`).
- QRY: `hi lo SUB 2 MUL 3 ADD DEPTH NUMEQUALVERIFY` (DEPTH = 2·(hi − lo)), SIZE 944 per blob, SIZE 2,208 per path,
  `ptree` cuts at 576 / 1,152 / 1,728 with an empty check after each climb; role stubs push [0,3) .. [15,18).
- Dispatch: input count 10, every locking = own locking, role 1000 + index. R 118 B, blob hashes.
- Transcript: `powCheck` = `obs(w)`, `POP8`, `2^g MOD 0 NUMEQUALVERIFY` at batch / commit / query; guards-x C finds
  [28, 13, 23]. Indices are `POP8 2^23 MOD` and fit FIN's 3-byte `NUM2BIN` (idxB = ⌈(23 + 1)/8⌉ = 3).
- `dagChunk`: chunks are cut between whole DAG instructions (`genn.mjs` dagProgram), so no op crosses a chunk.
Every row of §9 matches. No acceptance-affecting value without an owner was found.

**Coverage of the differences.** `git diff wip/stark-bench-data` on the candidate: `genn.mjs`, `gena.mjs`,
`modela.mjs`, `modeln.mjs`, `ctx.mjs`, `gen.mjs`, `lib/` and the prover are unchanged. `diff gena.mjs genx.mjs`
shows only the six options of CANDIDATE.md §2.2 plus pricing (`HOT_RE`, `exec-profile.json`), the blob size limit
with PER (completeness) and returned fields. `layoutx.mjs` differs from `layouta.mjs` in plan building (ranges,
PER bytes, statement token on input 0's coin, cache key); these build witnesses, not checks. The baseline-path
changes (`layouta.mjs` cache key, `grade-a.mjs`, `profile-a.mjs`, `test-a.mjs` flags) are tooling. Every
difference is covered by §2–§7.

**Arguments.** Lemma L (identity, operand ranges, alternate-stack order, slot bound 32·p² < 2^133 < 2^135), Lemma
PER, Lemma 9′ and the size bound follow. Lemma P is the standard random-oracle argument for T8 §3's rule (§3.2).
Lemma C follows; two precision fixes were made (the comparison transaction is the candidate's with the T blobs,
and every cross-input read is independent of the blob length; helpers are whole decoded instructions).

**Measured again (own runs).** On 24 T0 vectors regenerated with `t0-vectors.mjs` from the bench files
(byte-identical to the author's cache): `check-trace.mjs` 240/240; `trace-invariance.mjs` one sequence per input
and output count, same instruction counts as §8.3; `guards-x.mjs` 18/18 (statement 7); `test-x.mjs` 1-transaction
sweep on the five B28 case files: 1,007 cases, 0 unexpected; `export-entry-x.mjs --check`: 16 files identical.
Bench scorer on the entry (`pnpm stark:score`, 6 threads, 16 fresh statements proved again, not from the cache):
every gate passed, score 83,932 B, worst input 90.58 %, λ_IOP 128.52; `score.json` identical to the committed one
apart from the harness commit.

**Fixes made in the review commit.** Label paragraph (§1); fold1 gap figure (§2.2); "no challenge from the
pre-PoW digest" bullet (§3.1); the A-PoW review note (§3.2); Lemma C statement and fact 1 (§4); index row of
table C (§9); output-count note (§8.1); open items (§11). No code changed.

**Still open** (none blocks the internal label; items 1, 2, 3, 5 and the promotion set are open for the baseline
as well): 1. external review
and a published grinding theorem; 2. BCHN node run (now 139 functions, about 19,300 calls per transaction, against
62 functions in the baseline); 3. an op-cost bound (worst 90.58 %, CODE 2) and HEAD's output-count limit (about 105
P2PKH outputs, estimate); 4. the S3 harness sweep and the promotion set for the candidate; 5. powers batching,
internally reviewed only, with no PoW left at the batch site.

## 14. Second internal review (2026-12-09)

A second reader, who wrote neither the code, the addendum nor §13, checked the candidate at 5f5e9ff with
independent tools (an own decoder and inliner, an instrumented VM run, an own recomputation of the round terms).
Constructive only: no proof was changed, no accepting input was built or searched for. The code under
review is byte-identical to the bench entry `b28-p1-1tx-cap5` (R, blob 1, blob 2 compared for statements 0, 7, 23).
Verdict: **pass with minor fixes**. The candidate may carry the baseline's label "reviewed (internally)".

**1. Parameter set (§2).** Every round term was recomputed from the printed theorems ([ADK] Thm 2 read from the
paper; [BCIKS20] revision 3 Thm 7.2, 7.4, Lemma 8.2), not through the calculator: `exp-params/round-terms.py`.
All figures of §2.2 and §2.3 are reproduced: m = 5 gives ALI 171.94, DEEP 149.17, batch 105.83 + 28, fold1
115.56 + 13, query 105.52 + 23, λ_IOP 128.52; m = 3, 4, 6, 8 give 127.00, 127.94, 126.87, 124.17.
- Only the batching round rests on the powers-batching proof (margin 5.83 bits). Fold1 is [ADK] item 4 and the
  query round is [ADK] item 5; both rest on grinding.
- The fold term has two printed forms (§2.2): 128.56 and 128.37. Both pass.
- Hiding conditions of the hiding PCS, read in `p3-fri` `hiding_pcs.rs` at the pin: mask height (LDE height
  shifted by the blowup, halved) = 1,024 ≥ 2·(Q + D·points) = 48 for the trace and 42 for the quotient and random
  matrices; random codewords 3 ≥ D = 3; salt 2 elements. None of them depends on the rate, and 18 queries need
  less than 24 did (60 and 54). The label stays "by construction; FRI-layer hiding open" (T8 §12).

**2. Proof of work (§3).** Lemma P follows. It is the published construction: ethSTARK documentation 1.2,
Theorem 6 (per-round grinding of an IOP) and Theorem 8 (after the BCS compilation), now read in full and cited in
§3.2. The as-built transcript matches it at the three sites (read in the TRN bytes and on 24 runs with
`owner-trace.mjs`): the witness is hashed with the chained state, the PoW word and the challenge are disjoint
bits of the same digest, nothing is drawn from the digest before the witness. So the "+g bits" on the batching
round (28), the commit round (13) and the query round (23) have a published statement behind them. The honest
label is "random-oracle model, counted in oracle queries, ethSTARK documentation (not venue-reviewed)". Without
the credit on the batching and commit rounds the figure would be 110.39; without any credit 105.52 (§2.2).

**3. Compaction (§4).** Lemma C follows. `inline-check.mjs` checks it on the deployed bytes without
`compact.mjs` (§4.4): 24/24 computed-call targets inline to the same bytes. The barred list of `compact.mjs` was
compared with the BCH 2026 opcode set (libauth 3.1.0-next.8, 2023 opcodes plus the 2026 additions): every opcode
whose effect depends on control flow, on the position in the code or on a signature is in it (IF, NOTIF, BEGIN,
UNTIL, ELSE, ENDIF, RETURN, DEFINE, CODESEPARATOR, the six signature checks, ACTIVEBYTECODE; a computed INVOKE is
barred by its token). The deployed code uses 51 opcodes besides pushes; one IF (in POP8), no other conditional.
libauth keys the function table by the identifier's bytes: the one-byte program values 0x64..0x71 and the minimal
numbers 1000..1009 are exactly the bytes the definitions push.

**4. `per` and `pub` (§5, §6).** Lemma L and Lemma PER follow. Read in the bytes: CODE 1 `DEPTH 3`, ACC size 24,
PER size 264, 33 values encoded `9 NUM2BIN 8 SPLIT DROP` and compared with PER; PARSE_P reads the last 292 bytes
of input 1 with both headers; CODE 2 and HEAD read PER only through PARSE_P. On 24 statements CODE 1's compared
string equals the periodic values of the reference model (coefficient form). Every value that crosses inputs
(HEAD's pushes, FIN, TBL, ACC_1, ACC_2, PER, the blobs) has an owner whose check was found in the bytes, and all
ten inputs run a role of the same table, so no reader can use a value its owner did not check.

**5. Lemma 9′ (§7).** Read in HEAD's bytes: α⁴, α⁵, α³², then ACC_1·α³⁷; α², α⁴, α⁶, α⁸, α¹⁴, α¹⁶, then
ACC_2·α³⁰; the sum with HEAD's own range is compared lane by lane with q·Z_H·Dd. On 24 statements HEAD multiplies
the ACC it reads from input 1 once, by α³⁷, and the one from input 2 once, by α³⁰, and the compared value equals
the full fold over [0, 53) computed by the model in one range (`owner-trace.mjs`, 768/768).

**6. Owner table (§9).** Checked row by row against a disassembly of the uncompacted bodies (equal to the
deployed ones by item 3) and against R and the dispatch read from the transaction. Every row matches. No
acceptance-affecting value without an owner was found.

**7. Bounds (§8).** Size: the DEPTH and SIZE checks found in the bytes fix every unlocking length (6,454 / 6,291 /
6,029 / 6,444 / 6 × 9,474), so the transaction is 82,502 B plus the outputs. Fixed by the verifying key and ROOT:
the code, every item length, the instruction sequence apart from HEAD's loop over the outputs. Dependent on the
proof: only the byte lengths of numbers, hence op-cost within a narrow band (measured, not bounded). Dependent on
the statement: the outputs (HEAD's CTX loop; about 105 P2PKH outputs, estimate).

**Measured again (own runs, 24 T0 vectors regenerated from the bench files, identical to the cache).**
`check-trace.mjs` 240/240, `trace-invariance.mjs`, `guards-x.mjs` 18/18 (statements 0 and 13), `grade-x.mjs`
24/24 (82,536 to 82,616 B, worst input 90.56 %), `test-x.mjs` 1-transaction sweep 1,007 cases, 0 unexpected. All
outputs equal the committed result files.

**Fixes made in this review.** §3.2 (published support for A-PoW; "assumption" becomes "rule"), §1 row 2, §2.2
(two forms of the fold term; figures without PoW credit), §4.4, §10, §11 item 2, §12; `CANDIDATE.md` and
`layout-x/entry/ARGUMENT.md` (PoW source, review record, the case-file count of the sweep). New files:
`layout-x/inline-check.mjs`, `layout-x/owner-trace.mjs`, `exp-params/round-terms.py` and their result files. No
verifier byte changed. The bench entry's `ARGUMENT.md` is a copy of `layout-x/entry/ARGUMENT.md` and has to be
exported again.

**Not done.** A BCHN node run; a worst-case op-cost bound; the S3 harness sweep with 24 statements and the
promotion set; the full text of ePrint 2026/2326; the preprint sensitivity figure (130.46) was not recomputed.

**Still open** (none blocks the internal label; 1, 2, 3 and 5 are open for the baseline too): 1. an external
review; 2. a BCHN node run (139 functions, about 19,300 calls per transaction); 3. an op-cost bound (worst 90.58 %,
CODE 2) and HEAD's output-count limit; 4. the S3 harness sweep and the promotion set for the candidate; 5. powers
batching, internally reviewed only, with the batch site at the 28-bit cap of RULES §7.

## 15. After the second review: the node run and the defective proofs (2026-12-09, fix phase)

Added by the fix phase that followed §14. It changes no lemma and no verifier byte. It records two
things that were open in §13 and §14 and are now measured, and one correction to SOUNDNESS-T8.

**15.1 BCHN node run (open item 2 of §14).** The bench has `pnpm stark:node-check` (zk-verifier-bench
`stark/DEVIATIONS.md` §22). Run on this candidate at its current score, on stock BCHN v29.1.0 in
regtest with mainnet relay policy: 40 of 40 scored runs accepted by relay policy and by block connect,
98 tampered transactions refused, libauth and the node agree on every verdict. 10 of the 40 runs pay a
token and were replayed as "token twins" (the same statement with the rig's token category and a
proof of its own); for those, sizes are compared and op-cost is not. BCHN reports no per-input
op-cost, so op-cost agrees by acceptance only. This answers the conformance question of §4.4 for the
transactions that were run (139 definitions, about 19,300 calls each). It is not a proof that the two
implementations agree on every script.

**15.2 Defective proofs (bench RULES §6).** The prover has a `defects` command
(`prover/BENCH.md`, "Defective proofs"): proofs of a true statement with one deviation of the prover
and an otherwise honest run, so that the transcript is consistent and exactly one check rejects each.
The bench scores every entry against eight of them per statement, for public statement 0 and for the
first fresh statement. The candidate rejects all 16:

| defective proof | the check that must reject it | owner in this layout (§9) |
|---|---|---|
| a changed trace cell (three cells per statement) | the constraint check at ζ | CODE 1, CODE 2 and HEAD: the three partial sums and their fold (Lemma 9′) |
| batch, commit and query PoW witness not ground | that PoW check | the transcript code of inputs 0 to 3 (§3.1) |
| the prover folds with β + 1 | folded value against the final polynomial | QRY, FIN |
| the prover batches the openings with α′ + 1 | the reduced opening against the committed codeword | QRY |

Before these vectors existed, every rejection test in this repository and in the bench was a blind
edit of a valid proof, which the transcript check rejects whether or not the algebra is there. So the
sweeps of §13 and §14 did not show that the constraint check, the PoW checks or the fold comparison
are in the deployed bytes; `owner-trace.mjs` showed it on accepting runs only. The defective proofs
show it on rejecting runs. They do not cover range checks or a single constraint among many, and they
are evidence, not an argument: the lemmas above are what a reviewer reads.

**15.3 Correction to SOUNDNESS-T8 §4.** It listed the FRI schedule among the things that are not in
the transcript. At this pin the FRI and PCS separators hold the round count, every PoW bit count, the
final length and the number of queries. No lemma of T8 or of this addendum used the claim: the scripts
hold the separators as VK constants. It explains a measurement of the bench review: a proof ground to
fewer bits is rejected by the transcript, so the `defects` command keeps the bit counts and weakens
the witness.

**15.4 Re-run in this phase.** `inline-check.mjs` 14/14 and `owner-trace.mjs` 768/768, both identical
to the committed result files. `exp-params/round-terms.py`: the figures of §2.2. The bench score is
unchanged at 83,932 B (rules `draft-v2`, with the defective proofs; worst input 90.56 % over the 40
runs, whose fresh statements were drawn again). `export-entry-x.mjs --check` against the bench entry:
identical.

**Still open** (as in §14, without the node run): 1. an external review; 2. an op-cost bound and
HEAD's output-count limit; 3. the S3 harness sweep and the promotion set, and with it a node run of
the promotion statements; 4. powers batching, internally reviewed only, with the batch site at the
28-bit cap.

**15.5 Correction to 15.2, from the re-review before the merge (2026-12-09).** The 16 rejections of
15.2 were measured through the entry's own encoder, and for ten of them that does not show which
check rejected. `encodeA` (`onchain/modela.mjs`) runs the model first. When the model's transcript
rejects (a PoW witness that is not ground) it writes zeroes for ACC, TBL, PER, the query indices and
the hints; when the model rejects a query (`fold`, `deep`) it builds the commit-phase paths from
empty leaf digests. Measured on public statement 0, the candidate and the baseline alike:

| defective proof | inputs that reject, entry's encoder | inputs that reject, proof values passed on unjudged |
|---|---|---|
| a changed trace cell (3) | HEAD only | HEAD only (same bytes from both encoders) |
| PoW witness not ground (batch, commit, query) | every input, the query inputs too | HEAD, CODE 1, CODE 2, FIN; no query input |
| fold with β + 1 | every query input | every query input (5 of 6 get other path bytes; baseline 8 of 8) |
| openings batched with α′ + 1 | every query input | every query input |

The right column is a copy of the entry with two lines of `lib/.../modeln.mjs` changed, so that the
model reads the PoW word and the folded value without judging them; the scripts are the entry's
committed bytes. It agrees with the owner table of §9: TRN runs in HEAD, CODE 1, CODE 2 and FIN and
each of them checks every PoW; the fold comparison and the reduced opening are in QRY; the constraint
check is HEAD's comparison. So the checks are in the deployed bytes. What does not hold is the reading
of 15.2 that the bench's gate tests them: with this encoder a script without a PoW check would be
rejected all the same, by the query inputs, whose witness the encoder had built for query index 0
with zero hints (reasoned from the measurement; no such script was built). Of the eight cases, only
the three trace-cell cases get the same bytes from both encoders, so only they are certain to test
the script through the gate. To do (bench RULES §11 item 7): `encodeA` writes the proof's values and
the hints computed from them whatever the model's verdict, and both entries are exported and scored
again.

**15.6 The encoder gives no verdict; the measurement of 15.5 through the bench's gate (2026-12-10).**
The to-do of 15.5 is done. It changes no lemma and no verifier byte.

- `encodeA` (`onchain/modela.mjs`) writes the proof's own values and the hints computed from them
  whatever the model's verdict. `transcriptN` and `runQueryN` (`onchain/modeln.mjs`) take
  `{unjudged: true}`: a failed check (a PoW word that is not zero, a sample that is not below p, a
  hint, the fold against the final polynomial) is recorded and the replay goes on. So ACC, TBL, PER,
  the query indices, the hints and the commit-phase paths of a rejected proof come from that proof.
  The model's verdict is the separate field `reject`, which `verifyModelA` and the test tools read.
  `encodeN`, the encoder of layout n, is unchanged; no bench entry uses it.
- Honest encodings are the same bytes. Compared, old encoder against new, on every honest proof on
  the machine for each entry's set (the 24 public statements and the fresh statements in the bench's
  cache: 77 proof files for the baseline, 73 for this candidate): every unlocking identical. Also
  `grade-x.mjs` without options and with the candidate's options on the three S7 statements (output
  equal to `results/grade-x-base.txt` and `results/grade-x-p1.txt`), `check-trace.mjs` 36 of 36
  inputs, and both exporters with `--check` against the bench entries (16 files identical each; the
  files that changed against the earlier export are `encode.mjs`, the two model files under `lib/`
  and `SOURCE.json`; `code/`, `plan.json`, `layout.json` and `vk.json` did not).
- The prover is untouched, so its source hash and every vector are the same.
- The bench scored both entries again (zk-verifier-bench `stark/DEVIATIONS.md` §26): 83,932 B for
  the candidate, 100,340 B for the baseline, unchanged. Its `score.json` now names every input that
  rejects each defective proof. For public statement 0 and for the first fresh statement, the
  candidate and the baseline alike:

| defective proof | inputs that reject, through the bench's gate | owner (§9) |
|---|---|---|
| a changed trace cell (3) | input 0 (HEAD) | HEAD's comparison of the constraint sum |
| PoW witness not ground (batch, commit, query) | inputs 0 to 3 (HEAD, CODE 1, CODE 2, FIN) | TRN, which runs in those four inputs |
| fold with β + 1 | every query input (4 to 9; baseline 4 to 11) | QRY |
| openings batched with α′ + 1 | every query input | QRY |

  This is the right column of 15.5, now measured with the entry's own encoder and by the scorer, and
  pinned by a test of the bench (`src/stark/defect-owners.test.ts`). No input that does not hold the
  check rejects. So the reading of 15.2 holds for the constraint check, the three PoW checks, the fold
  comparison and the reduced opening: a script that made none of the four PoW checks of a site would
  accept that case (reasoned; no such script was built). A script that lost the check in some of the
  four inputs would still be rejected by the others; the list in `score.json` would then be shorter,
  which a review can see and the gate does not test.
- The node run of 15.1 was made again for the new entry files: 40 of 40 runs accepted both ways, 98
  tampered transactions refused, no difference between libauth and BCHN.

The open list after 15.4 stands.
