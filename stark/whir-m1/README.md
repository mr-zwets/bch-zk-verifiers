# `whir-m1`: Stacked-MLE WHIR + Multilinear Zerocheck Prototype for `private-spend` (M1) on BCH 2026

End-to-end executable prototype of **Stacked-MLE WHIR + Multilinear Zerocheck** over **Goldilocks³** ($\mathbb{F}_p[X]/(X^3 - 7)$, $p = 2^{64} - 2^{32} + 1$) and native **SHA-256** proving the exact `private-spend` M1 statement (`Poseidon2-Goldilocks-8`, depth-30 Merkle membership + nullifier + BCH output `CTX` binding, matching `zk-verifier-bench/stark/statements/private-spend/`), verified **both** by an independent pure-Rust reference verifier **and** by a **full single-transaction BCH-2026 CashVM verifier** passing `@bitauth/libauth` `bchStd`, `bchCons`, and whole-transaction `verify()`.

> **Status:** Executable research prototype on branch `wip/whir-m1`. Every number below is **directly measured** on the real generated proof and real `@bitauth/libauth` BCH-2026 VM execution — no extrapolated or stubbed checks.

---

## 1. Headline Measured Results (`public/00`, T0 note 318, `pow = ([27, 28], [28, 28])`)

| Metric | Measured Prototype (`whir-m1`) | Model Target (`OPEN-SYSTEM-FEASIBILITY.md`) | Fixed-Proof Plonky3 Z128 Baseline |
|---|---:|---:|---:|
| **Statement** | Exact M1 (`Poseidon2-Gl-8`, T0/T1) | Exact M1 | Exact M1 |
| **Soundness ($\lambda_{\text{IOP}}$)** | **130.64 bits** (Johnson, `whir_bits.py`) | 130.64 bits | 128.06 bits |
| **Digest security** | **128.00 bits** (32 B SHA-256, strict 127.21) | 128.00 bits | 128.00 bits |
| **Zero Knowledge** | Degree-doubled $m_0=15$ + 128-bit salts + embedded Libra masks for both outer sumchecks | Same | Hiding LDE + salts |
| **Raw pruned proof (`public/00`)** | **33,460 B** (`32.68 KiB`) | 33,331 B (expected) | 73,434 B (cap 0) |
| **Prover time (`--pow prod`, 24-core)** | **46.43 s** (`0.45 s` at `--pow 8`) | < 600 s | ~5 s |
| **Prover peak RSS** | **105.0 MB** (streaming coset FFT) | ~1,300 MB | ~1,500 MB |
| **Rust independent verify time** | **0.43 ms** | — | ~3 ms |
| **BCH-2026 P2S locking bytecode `R`** | **140 B** (`<= 201 B` standard P2S) | ~120–150 B | ~120 B |
| **BCH-2026 verdict transaction** | **68,531 B** (**1 TX**, 9 inputs, `<= 100,000 B`) | ~43,090 B (5–6 inputs after SLP micro-opt) | ~100,340 B (12 in, 1–2 TX) |
| **`libauth` `verifyTx('bchStd')`** | **PASS (`true`)** | PASS | PASS |
| **`libauth` `verifyTx('bchCons')`** | **PASS (`true`)** | PASS | PASS |
| **Total CashVM op-cost (all 9 inputs)** | **53,904,355** | ~21.8M (with SLP) | ~32–50M |
| **Total CashVM SHA-256 iterations** | **2,976** | ~1,544 | ~4,000+ |
| **On-chain CashVM tamper rejections** | **11 / 11 REJECTED** | — | — |
| **Rust single-cell M1 mutation check** | **16,384 / 16,384 CAUGHT** | — | 17,408 / 17,408 (w/ col `z`) |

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

All 9 inputs of the single verdict transaction are locked by the **exact same 140-byte P2S locking bytecode `R`** (`<= 201 B` BCH-2026 standard limit). `R` pins `TXINPUTCOUNT == 9`, pins every input's `UTXOBYTECODE == ACTIVEBYTECODE`, hash-verifies and `OP_DEFINE`/`OP_INVOKE`s `CODE0` (Inputs 0–8) and conditionally `CODE1` (Inputs 0–3 only — Inputs 4–8 never load `CODE1`), and dispatches by `OP_INPUTINDEX`.

### 3.1 Measured Per-Input BCH-2026 `bchStd` Execution (`public/00`, `33,460 B` prod proof)

| Input | Role | Unlock (B) | Op-Pad (B) | Op-Cost / Budget (%) | SHA-256 Iters / Limit | Verified Checks |
|---:|---|---:|---:|---:|---:|---|
| 0 | `HEAD` | 7,648 | **0** | 5,769,438 / 6,151,200 (93.8%) | 429 / 3,844 (11.2%) | `NF`, `CTX` introspection, Transcript, 10 PoWs, ZC, Shift SC, `EVAL_NEXT`, WHIR R0/R1/Fin SC, `OOD_W`, `SHARED`, terminal eq |
| 1 | `CODE0` | 6,790 | **0** | 5,069,067 / 5,464,800 (92.8%) | 214 / 3,415 (6.3%) | `CORE_DEFS` + Tree roles + `SQZ_Q_SORTED(Q0, Q1)` + `EVAL_FINAL_MLE` |
| 2 | `CODE1` | 8,345 | 1,775 | 6,702,964 / 6,708,800 (99.9%) | 209 / 4,193 (5.0%) | `HEAD_DEFS` + Head roles + exact 51-constraint `EVAL_AIR` |
| 3 | `AUX_W0` | 7,283 | 7,258 | 5,831,656 / 5,859,200 (99.5%) | 209 / 3,662 (5.7%) | `EVAL_W0` (analytic weight + embedded Libra masks) |
| 4 | `AUX_EQ` | 6,729 | 6,704 | 5,384,969 / 5,416,000 (99.4%) | 106 / 3,385 (3.1%) | All 23 Tree-0 `EQ_POW10` shift weights (`PW_ALL`) |
| 5 | `TREE-0p0` | 8,773 | 358 | 7,045,492 / 7,051,200 (99.9%) | 508 / 4,407 (11.5%) | Left 12 Tree-0 queries: pruned SHA-256 Merkle (160 sibs) + $k_0=5$ `PAIRK` fold (`PV0`) |
| 6 | `TREE-0p1` | 8,297 | 154 | 6,666,438 / 6,670,400 (99.9%) | 501 / 4,169 (12.0%) | Right 11 Tree-0 queries: pruned SHA-256 Merkle (160 sibs) + $k_0=5$ `PAIRK` fold (`PV1`) |
| 7 | `TREE-1p0` | 7,102 | 1,496 | 5,704,727 / 5,714,400 (99.8%) | 398 / 3,571 (11.2%) | Left 8 Tree-1 queries: pruned SHA-256 Merkle (123 sibs) + $k_1=3$ `PAIRK` == Kronecker-16 `FINAL_EVAL` |
| 8 | `TREE-1p1` | 7,133 | 1,463 | 5,729,604 / 5,739,200 (99.8%) | 402 / 3,587 (11.2%) | Right 8 Tree-1 queries: pruned SHA-256 Merkle (125 sibs) + $k_1=3$ `PAIRK` == Kronecker-16 `FINAL_EVAL` |
| **Total** | **1 TX (9 in)** | **68,100** | **19,208** | **53,904,355** | **2,976** | **Verdict TX = `68,531 B`, `bchStd = true`, `bchCons = true`** |

### 3.2 Multi-Statement & Tamper Verification
- **Multi-profile BCH-2026 verification (`--pow 8`):**
  - `public/00` (profile 0, 1 P2PKH, note 318): proof `34,292 B`, verdict TX `68,809 B`, `bchStd=true`, `bchCons=true`.
  - `public/01` (profile 1, 2 P2PKH, note 959): proof `33,492 B`, verdict TX `68,530 B`, `bchStd=true`, `bchCons=true`.
  - `public/02` (profile 2, P2PKH + P2SH32, note 570): proof `33,556 B`, verdict TX `68,532 B`, `bchStd=true`, `bchCons=true`.
- **On-chain CashVM tamper rejections (11 / 11):** Wrong output satoshis (CTX mismatch), tampered `NF`, tampered Zerocheck coeff, tampered PoW nonce, tampered `AIR_V`, tampered `W0_V`, tampered `PW_ALL`, tampered Tree-0 leaf/sibling, tampered Tree-1 leaf/sibling — all rejected by `verifyTx('bchStd', ...)`.
- **Rust verifier tamper rejections (11 / 11):** Wrong `ROOT`, `NF`, `CTX`, bad ZC coeff, bad OOD, bad PoW, bad Merkle sibling, bad leaf, bad final poly, tampered witness cell, and valid `T1` proof against `T0` root.

### 3.3 Path from Working `68.5 KB` Prototype to `< 45 KB` (0 B Pad)
The working 9-input `68,531 B` transaction already beats fixed-proof Z128 (~100.3 KB, 1–2 TX) by **~32 KB**, and its `19,208 B` of op-cost padding comes strictly from 4 loop-based CashVM kernels that can be micro-optimized with straight-line SLP / Kronecker packing (same techniques as `stark/plonky3-batch/onchain/genn.mjs`):
1. `EVAL_W0` (`7,258 B` pad): replace `PK_EF`/`GET_EF` inside `eq6` with stack-resident Kronecker slots (~3× reduction → merges into `HEAD`/`CODE`).
2. `EQ_POW10` (`6,704 B` pad): inline Kronecker-packed `eq(pow_10(z), r1)` directly inside `TREE-0p0`/`TREE-0p1` (~2.5× reduction → eliminates `AUX_EQ` completely).
3. `EVAL_AIR` (`1,775 B` pad): compile Poseidon2 `M_E`/`M_I` linear layers via straight-line SLP instead of loop `GET_EF` splits (~2× reduction → 0 B pad in `CODE1`).
4. `MERKLE_PRUNED` + `PACK_FP` (`~3.4 KB` pad across Tree 0/1): stack-item K8 merging + compact `FINAL_EVAL` (~1.5× reduction → 0 B pad across all 4 Tree inputs, reaching the modeled **5–6 input ~43 KB** target).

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

# 4. Run core CashVM kernel unit tests & benchmarks on libauth
node stark/whir-m1/onchain/test-kernels.mjs /tmp/whir-m1-prod-00.json

# 5. Run full 9-input 1-TX BCH-2026 CashVM verification (bchStd + bchCons + 11 on-chain tamper tests)
node stark/whir-m1/onchain/test-tx.mjs /tmp/whir-m1-prod-00.json
```
