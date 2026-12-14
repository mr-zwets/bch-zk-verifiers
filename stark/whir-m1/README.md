# `whir-m1`: Stacked-MLE WHIR + Multilinear Zerocheck Prototype for `private-spend` (M1) on BCH 2026

End-to-end executable prototype of **Stacked-MLE WHIR + Multilinear Zerocheck** over **Goldilocks³** ($\mathbb{F}_p[X]/(X^3 - 7)$, $p = 2^{64} - 2^{32} + 1$) and native **SHA-256** proving the exact `private-spend` M1 statement (`Poseidon2-Goldilocks-8`, depth-30 Merkle membership + nullifier + BCH output `CTX` binding, matching `zk-verifier-bench/stark/statements/private-spend/`), verified **both** by an independent pure-Rust reference verifier **and** by a **full single-transaction BCH-2026 CashVM verifier** passing `@bitauth/libauth` `bchStd`, `bchCons`, and whole-transaction `verify()`.

> **Status:** Executable research prototype on branch `wip/whir-m1`. Every number below is **directly measured** on the real generated proof and real `@bitauth/libauth` BCH-2026 VM execution — no extrapolated or stubbed checks.

---

## 1. Headline Measured Results (`public/00`, T0 note 318, `pow = ([27, 28], [28, 28])`)

| Metric | Baseline (`5fea24e`, 9 in) | **Current (`whir-m1`, 6 in)** | Model Target (`OPEN-SYSTEM-FEASIBILITY.md`) | Fixed-Proof Plonky3 Z128 |
|---|---:|---:|---:|---:|
| **Statement** | Exact M1 (`Poseidon2-Gl-8`, T0/T1) | **Exact M1 (`Poseidon2-Gl-8`, T0/T1)** | Exact M1 | Exact M1 |
| **Soundness ($\lambda_{\text{IOP}}$)** | 130.64 bits (Johnson) | **130.64 bits** (Johnson, `whir_bits.py`) | 130.64 bits | 128.06 bits |
| **Digest security** | 128.00 bits (32 B SHA-256) | **128.00 bits** (32 B SHA-256, strict 127.21) | 128.00 bits | 128.00 bits |
| **Zero Knowledge** | Degree-doubled $m_0=15$ + salts + Libra | **Degree-doubled $m_0=15$ + 128-bit salts + embedded Libra masks** | Same | Hiding LDE + salts |
| **Raw pruned proof (`public/00`)** | 33,460 B (`32.68 KiB`) | **33,460 B** (`32.68 KiB`, prover unchanged) | 33,331 B (expected) | 73,434 B (cap 0) |
| **Prover time (`--pow prod`)** | 46.43 s (`0.45 s` at `--pow 8`) | **46–73 s** (`0.41 s` at `--pow 8`) | < 600 s | ~5 s |
| **Prover peak RSS** | 105.0 MB | **104.5 MB** (streaming coset FFT) | ~1,300 MB | ~1,500 MB |
| **Rust independent verify time** | 0.43 ms | **0.43–0.81 ms** | — | ~3 ms |
| **BCH-2026 P2S locking bytecode `R`** | 140 B (`<= 201 B`) | **70 B** (`<= 201 B` standard P2S) | ~120–150 B | ~120 B |
| **Code blob(s)** | 13,304 B (2 blobs: `CODE0` + `CODE1`) | **9,829 B** (**1 single compacted blob**, static equiv verified) | ~7–9 KB | ~16 KB |
| **Inputs / Op-cost padding** | 9 inputs / 19,208 B pad | **6 inputs / 1,648 B pad** (`-91.4%` pad) | 5–6 inputs / 0 B pad | 12 inputs |
| **BCH-2026 verdict transaction** | 68,531 B (1 TX, 9 in) | **47,400 B** (**1 TX, 6 inputs**, **`-21,131 B` / `-30.8%`**) | ~43,090 B | ~100,340 B (12 in) |
| **Funding output bytes** | 1,341 B (`9 × 149 B`) | **480 B** (`6 × 80 B`) | ~600 B | ~1,500 B |
| **TOTAL SCORE (TX + funding)** | 69,872 B | **47,880 B** (**`-21,992 B` / `-31.5%`**) | ~43,700 B | ~101,800 B |
| **`libauth` `verifyTx('bchStd' / 'bchCons')`** | PASS / PASS | **PASS (`true`) / PASS (`true`)** | PASS | PASS |
| **Stock BCHN 29.1.0 (`bchStdPatched` / `bchConsPatched`)** | FAIL (5 inputs exceeded `OP_DEFINE` body-byte cost) | **PASS (`true`) / PASS (`true`)** | PASS | PASS |
| **Total CashVM op-cost (patched BCHN)** | 53,904,355 (unpatched) | **37,433,524** (patched BCHN 29.1.0) | ~21.8M | ~32–50M |
| **Total CashVM SHA-256 iterations** | 2,976 | **2,534** (max 14.68% of limit) | ~1,544 | ~4,000+ |
| **On-chain CashVM tamper rejections** | 11 / 11 REJECTED | **17 / 17 REJECTED** (`bchStd`, `bchCons`, patched) | — | — |
| **Rust single-cell M1 mutation check** | 16,384 / 16,384 CAUGHT | **16,384 / 16,384 CAUGHT** | — | 17,408 / 17,408 |

---

## 2. Protocol & Cryptographic Architecture

### 2.1 M1 Trace & Multilinear AIR (`prover/src/m1.rs`, `poseidon2.rs`)
- **Base field:** Goldilocks $p = 2^{64} - 2^{32} + 1$.
- **Extension field:** $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ (verified $7^{(p-1)/3} \not\equiv 1 \pmod p$).
- **Poseidon2-Goldilocks-8:** Exact Plonky3 `0d803737` constants (`RC_INIT`, `RC_FINAL`, `RC_INT`, `MATRIX_DIAG_8`, S-box $x^7$, verified against `test_default_goldilocks_poseidon2_width_8`).
- **Benchmark trees T0 & T1:** Built directly from `spec/TREE.md`; verified exact root agreement with `tree.json` (`3641507207672338212, 14608417632614513423, 15668533551871998608, 13199674436785279574`) and `other-tree.json`.
- **Analytic `z` elimination:** In binary row indexing $x = (x_0..x_4, x_5..x_9)$, slot 0's indicator $z(x) = \prod_{i=5}^9 (1 - x_i)$ is analytic, eliminating column 17 and constraints `F0`, `F1`. The trace is **16 columns × 1,024 rows** ($2^{14}$ base elements) with **51 multilinear AIR constraints** (max degree 4; 16,384 / 16,384 single-cell mutation completeness verified).
- **Stacked 15-variable base MLE ($\hat{f}_0$):** Half 0 ($X_{14} = 0$) holds the 16,384 witness cells; Half 1 ($X_{14} = 1$) holds 16,384 deterministic PRG randomizer elements, of which $51 \times 3 + 21 \times 3 = 216$ base elements directly serve as the **Libra ZK masking polynomials** $g_{\text{zc}}$ (degree 5 in each of 10 vars) and $g_{\text{sh}}$ (degree 2 in each of 10 vars) — requiring **zero extra commitment or Merkle tree**.

### 2.2 Outer Reduction + 2-Round WHIR (`prover/src/whir.rs`)
1. **Outer Zerocheck (10 rounds, univariate degree 5):** Reduces all 51 M1 AIR constraints (plus Libra mask $g_{\text{zc}}$) to 24 claimed evaluations ($s_{0..7}(r), u_{0..7}(r), s'_{0..7}(r)$) + $v_{g,\text{zc}}$. Sending $(c_0, c_2, c_3, c_4, c_5)$ per round eliminates Lagrange denominators ($c_1 = \text{claim} - 2 c_0 - c_2 - c_3 - c_4 - c_5$).
2. **Outer Shift Sumcheck (10 rounds, univariate degree 2):** Reduces $\sum_{j=0}^7 \beta^j s'_j(r)$ (plus Libra mask $g_{\text{sh}}$) via exact multilinear indicator $\text{next}(r, y)$ to a single claim $\sigma_{\text{shift}}$ with zero extension-field inversions.
3. **WHIR Round 0 (`m0 = 15, lb0 = 9, N0 = 2^24, k0 = 5, tree0_h = 19, q0 = 23`):**
   - 5-round degree-2 folding sumcheck (`fold_pow[0] = 27` bits per binary fold).
   - Commit folded 10-var polynomial $\hat{f}_1$ on disjoint coset $L_1 = 7 \cdot H_{23}$ (`N1 = 2^23, lb1 = 13, k1 = 3, tree1_h = 20`), 1 OOD sample $z_{\text{ood}}$, `query_pow[0] = 28` bits, 23 shift queries into Tree 0 (sorted pruned SHA-256 Merkle multiproof).
4. **WHIR Round 1 & Final Sumcheck (`k1 = 3, m_final = 7, q1 = 16`):**
   - 3-round degree-2 folding sumcheck (`fold_pow[1] = 28` bits per binary fold).
   - Send 128 monomial coefficients of $\hat{f}_{\text{final}}$ (`3,072 B`), run 7-round final sumcheck (`336 B`, no PoW needed) so $w_1$ is evaluated at only **one** point, then `query_pow[1] = 28` bits and 16 final queries into Tree 1 (sorted pruned SHA-256 Merkle multiproof).
5. **Streaming Coset FFT Prover:** Evaluates Tree 0 (512 cosets of size $2^{15}$) and Tree 1 (8,192 cosets of size $2^{10}$) in L1/L2 cache across all CPU cores, holding peak RSS to **105.0 MB** (vs ~1.3 GB for full-buffer FFT).

### 2.3 Exact Wire Byte Breakdown (`whir-m1-v1`, `public/00`, `prod` PoW)

| Section | Measured Bytes | Notes |
|---|---:|---|
| `rt0` + Outer Zerocheck + 24 Evals + Shift SC + Libra Masks | 2,408 B | `rt0(32) + h_zc(24) + zc(1200) + evals(576) + v_g_zc(24) + h_sh(24) + sh(480) + sh_val(24) + v_g_sh(24)` |
| WHIR Sumchecks + 10 PoW Nonces + `rt1` + OOD + Final 7-rd SC | 856 B | `r0_sc(240) + r0_pow(40) + rt1(32) + ood(24) + q0_pow(8) + r1_sc(144) + r1_pow(24) + fin_sc(336) + q1_pow(8)` |
| Final Polynomial (128 EFs) | 3,072 B | Monomial basis (`m_final = 7`) |
| Tree 0 Opening (`u0 = 23`, `sib0 = 310`) | 16,178 B | `23 × (256 B + 16 B salt) + 2 B count + 310 × 32 B` |
| Tree 1 Opening (`u1 = 16`, `sib1 = 238`) | 10,946 B | `16 × (192 B + 16 B salt) + 2 B count + 238 × 32 B` |
| **Total Raw Pruned Proof (`whir-m1-v1`)** | **33,460 B** | **+129 B (+0.39%) vs `whir_bits.py` expected `33,331 B`** |

### 2.4 Soundness Summary (`whir_bits.py`, Proven Johnson Regime, `pow = ([27,28],[28,28])`)

| Term | Bits | Theorem |
|---|---:|---|
| `outer_ali_batch` / `zerocheck` / `shift` / `eval_batch` | 173.05 – 177.75 | [ACFY25] Thm 5.1 + Schwartz–Zippel / Sumcheck |
| `r0_fold_pg` | 131.09 | [BCIKS20] Thm 7.4 + [ACFY25] Thm 4.8 / 5.1 |
| **`r0_query` (binding)** | **130.64** | [ACFY25] Thm 5.1 / 5.6 (`q0 = 23, qpow = 28`) |
| `r0_ood` / `r0_combine` | 150.61 / 171.22 | [ACFY25] Lemma 5.3 / 5.5 |
| `r1_fold_pg` / `r1_query` | 135.35 / 130.75 | [BCIKS20] Thm 7.4 + [ACFY25] Thm 5.1 / 5.6 (`q1 = 16, qpow = 28`) |
| **$\lambda_{\text{IOP}}$ / SHA-256 Digest** | **130.64 / 128.00** | Zero powers-batching lemma needed |

---

## 3. Full End-to-End BCH-2026 CashVM Verifier (`onchain/`)

All **6 inputs** of the single verdict transaction are locked by the **exact same 70-byte P2S locking bytecode `R`** (`<= 201 B` BCH-2026 standard limit). `R` pins `TXINPUTCOUNT == 6`, pins every input's `UTXOBYTECODE == ACTIVEBYTECODE`, hash-verifies and `OP_DEFINE`/`OP_INVOKE`s the **single compacted `9,829 B` `CODE` blob** (from Input 1), and dispatches by `OP_INPUTINDEX` (`0 → HEAD`, `1 → CODE`, `2–3 → TREE-0`, `4–5 → TREE-1`).

### 3.1 Measured Per-Input Stock BCHN 29.1.0 (`bchStdPatched`) Execution (`public/00`, `33,460 B` prod proof)

All inputs are verified against **both** unpatched `@bitauth/libauth` (`bchStd`, `bchCons`) **and** patched `@bitauth/libauth` (`bchStdPatched`, `bchConsPatched`, which charges `OP_DEFINE` body length to `stackPushedBytes` identically to stock BCHN 29.1.0):

| Input | Role | Unlock (B) | Op-Pad (B) | Patched BCHN Op-Cost / Budget (%) | SHA-256 Iters / Limit | Verified Checks |
|---:|---|---:|---:|---:|---:|---|
| 0 | `HEAD` | 7,663 | **0** | 6,005,300 / 6,163,200 (97.44%) | 379 / 3,852 (9.84%) | `NF`, `CTX` introspection, Transcript, 10 PoWs, ZC, Shift SC, `EVAL_NEXT`, WHIR R0/R1/Fin SC, `OOD_W`, `SHARED`, `O(1)` `SQZ_Q_VERIFY(Q0, Q1)`, terminal eq |
| 1 | `CODE` | 9,905 | **0** | 7,694,612 / 7,956,800 (96.70%) | 154 / 4,973 (3.10%) | Single compacted `9,829 B` `CODE` blob + `AUX72`: `EVAL_FINAL_MLE`, all 51 Poseidon2 M1 AIR constraints (`EVAL_AIR`), `EVAL_W0` + Libra masks |
| 2 | `TREE-0p0` | 8,924 | 485 | 7,166,191 / 7,172,000 (99.92%) | 556 / 4,482 (12.41%) | Left 12 Tree-0 queries: pruned SHA-256 Merkle (160 sibs) + base-field Level-1 shortcut `FOLD_T0_BASE` + inline `EQ_POW10` (`PV0 \|\| PW0`) |
| 3 | `TREE-0p1` | 8,446 | 279 | 6,784,841 / 6,789,600 (99.93%) | 549 / 4,243 (12.94%) | Right 11 Tree-0 queries: pruned SHA-256 Merkle (160 sibs) + `FOLD_T0_BASE` + inline `EQ_POW10` (`PV1 \|\| PW1`) |
| 4 | `TREE-1p0` | 6,070 | 464 | 4,883,399 / 4,888,800 (99.89%) | 446 / 3,055 (14.60%) | Left 8 Tree-1 queries: pruned SHA-256 Merkle (123 sibs) + `FOLD_T1_HOISTED` * $u^{127}$ == straight-line `FINAL_EVAL` ($u = y_{\text{bi}}^8$, zero `W20` pow!) |
| 5 | `TREE-1p1` | 6,090 | 420 | 4,899,181 / 4,904,800 (99.89%) | 450 / 3,065 (14.68%) | Right 8 Tree-1 queries: pruned SHA-256 Merkle (125 sibs) + `FOLD_T1_HOISTED` * $u^{127}$ == straight-line `FINAL_EVAL` |
| **Total** | **1 TX (6 in)** | **47,098** | **1,648** | **37,433,524** | **2,534** | **Verdict TX = `47,400 B`, Score = `47,880 B`, ALL 4 VMs `true`** |

### 3.2 Key CashVM Optimizations Implemented (`68,531 B → 47,400 B`)
1. **Unified 17-byte Kronecker slots (`SL = 17, SHL = 136`)** across `MULE`, `COLSK`, keep-R `PAIRK` (35 ops, 1 `MOD`/lane), `MUL_COL17_PK/CANON`, `EXPAND_EQ/POW`, `EVAL_AIR`, `EVAL_W0`, `EVAL_FINAL_MLE`, `FOLD_T0_BASE`, `FOLD_T1_HOISTED`, `EQ_POW10`, and `FINAL_EVAL` (proven max lane `< 64 P^2 < 2^{134} < 2^{135}`).
2. **Eliminated `AUX_W0`, `AUX_EQ`, and `CODE1` (9 → 6 inputs):**
   - `EVAL_W0` (`5.83M → 2.87M`): stack-resident 17B `eq6`, closed-form `sum_eq_zc`, `COLSK` Horner `dot_zc`/`dot_sh`, 1-`MULE` `lane` factor.
   - `EVAL_AIR` (`6.70M → 2.97M`): 17B `eq5`, packed `RC_INT`/`RC_FULL`, 17B `M4_PK`/`ME_PK` Poseidon2 butterfly, Horner selector factoring, collapsed `D_0..7`, single-unpack `mi`.
   - `EVAL_FINAL_MLE` (`3.15M → 1.41M`): 17B `COLSK` 7-round fold with canonical `< P` check on all 384 lanes.
   - `EQ_POW10` (`5.38M → 1.44M` per shard): `3+3+2+2` polynomial precomp + inline evaluation inside `TREE-0p0`/`TREE-0p1` with `CANON17`-proven positive bounds (`c <= 3P+1`) and direct 17B Horner accumulation.
   - `FOLD_T0_BASE`: base-field Level-1 shortcut (`s + d * CANON17(A0 * ybi0)` with `MAX < P` check, zero `PAIRK` on 16 pairs) + shared 3-level keep-R `T0_FOLD3` + hoisted `INV_32`.
   - **Shared `W24_INV` / `W19` radix-16 tables (`MK_POW(W24_INV, 6)` + `POW5`):** exploits $W_{19}^{\text{idx}} = W_{24}^{-32(2^{19}-\text{idx})} = W_{24,\text{inv}}^{16 \cdot 2((2^{19}-\text{idx}) \bmod 2^{19})}$ so one 6-table build computes both `ybi` (`T0..T4`) and `z` (`T1..T5`) with zero squarings and deletes all static power tables.
   - **Zero-`POW(W20)` `FINAL_EVAL`:** uses $u = y_{\text{bi}}^8 = z_p^{-1}$ so $u^{127} v_p = \sum_{k=0}^{127} a_{127-k} u^k$, with straight-line 6-op/term `GH=32, GG=4` evaluation.
   - **`MERKLE_PRUNED`:** branch-free `(idx0 >> 1) == (idx1 >> 1)` pair detection (sentinel `-2`), zero `cur_sib` altstack thrashing, dynamic `max_lvl_sib` refill chunks, and 8-op parent copy loop.
   - **`O(1)` `SQZ_Q_VERIFY`:** replaces `1.06M` insertion sort with prover-provided `pos_blob` + strict-increasing check + 4-byte bitmask (`225k` for 23q).
   - **Bytecode compactor (`lib/compact.mjs`):** exact CashVM tokenizer, frequency-optimal 1-byte ID assignment (`OP_0..OP_16`), balanced-control-flow greedy `OP_DEFINE` outliner with hot-function thresholds (`18 B / 7 tokens`) and automatic static round-trip equivalence verification — collapsing `13,304 B` across 2 blobs into **1 single `9,829 B` blob** and halving `R` from `140 B → 70 B`.

### 3.3 Multi-Profile & Tamper Verification
- **All 4 output profiles verified on ALL 4 VMs (`bchStd`, `bchCons`, `bchStdPatched`, `bchConsPatched`, `--pow 8`):**
  - `profile-0` (1 P2PKH, T0 note 318): proof `34,292 B`, verdict TX **`47,583 B`** (score `48,063 B`), all 4 VMs `true`.
  - `profile-1` (2 P2PKH, T0 note 959): proof `33,300 B`, verdict TX **`47,284 B`** (score `47,764 B`), all 4 VMs `true`.
  - `profile-2` (P2PKH + P2SH32, T1 note 570): proof `33,748 B`, verdict TX **`47,495 B`** (score `47,975 B`), all 4 VMs `true`.
  - `profile-3` (CashToken mutable NFT + FT + P2PKH, T0 note 42): proof `33,940 B`, verdict TX **`47,540 B`** (score `48,020 B`), all 4 VMs `true`.
- **On-chain CashVM tamper rejections (17 / 17):** Wrong output satoshis (CTX mismatch), tampered `NF`, Zerocheck coeff, Shift SC coeff, PoW nonce, final poly coeff, `F_FIN_V`, `AIR_V`, `W0_V`, `PV0`, `PW0`, Tree-0 leaf/sibling, Tree-1 leaf/sibling, `CODE` blob byte, and foreign locking bytecode — all rejected across `bchStd`, `bchCons`, `bchStdPatched`, and `bchConsPatched`.
- **Rust verifier tamper rejections (11 / 11):** Wrong `ROOT`, `NF`, `CTX`, bad ZC coeff, bad OOD, bad PoW, bad Merkle sibling, bad leaf, bad final poly, tampered witness cell, and valid `T1` proof against `T0` root.

### 3.4 Remaining Headroom Toward ~44–45 KB (`0 B` Pad)
Only **`1,648 B`** of op-cost padding remains across the 4 Tree inputs (`485 + 279 + 464 + 420 B`), with `In 0 (HEAD)` and `In 1 (CODE)` already at `0 B` pad (`97.4%` and `96.7%`). Further trimming ~250–350k op on `PACK_FP` / `FOLD_T0_BASE` / `MERKLE_PRUNED` and shrinking `EVAL_AIR`/`CODE` to ~8.8–9.2 KB will drive the score cleanly into the **~45 KB** range.

---

## 4. Reproduce Everything

```bash
# 1. Compile zero-dependency Rust prover & independent verifier (~1.5s)
rustc --edition 2021 -O stark/whir-m1/prover/src/main.rs -o /tmp/whir-m1

# 2. Run Rust self-test (field, SHA-256, Poseidon2 vector, T0/T1 roots, 16,384/16,384 mutation test, WHIR + 11 tampers)
/tmp/whir-m1 self-test

# 3. Generate & independently verify a real 130.64-bit production proof for public/00
/tmp/whir-m1 prove --tree 0 --note 318 \
  --ctx 4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a \
  --zk-seed 146965675547963 --pow prod \
  --out /tmp/whir-m1-prod-00.bin --json /tmp/whir-m1-prod-00.json
/tmp/whir-m1 verify --proof /tmp/whir-m1-prod-00.bin --tree 0 --note 318 \
  --ctx 4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a --pow prod

# 4. Run full 6-input single-blob BCH-2026 CashVM verification (bchStd + bchCons + patched BCHN + 17 tampers)
node stark/whir-m1/onchain/test-tx.mjs /tmp/whir-m1-prod-00.json
```
