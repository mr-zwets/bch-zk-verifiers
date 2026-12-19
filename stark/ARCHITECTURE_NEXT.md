# Step-Back Architecture Strategy — `BCH-RecCPU` (v2, Critic-Reconciled): 1-Tx Universal RISC-V & IVC on Bitcoin Cash (`~90–96 KB`)

**Date:** 2026-12-19  
**Context:** Synthesized from 3 parallel research audits (2-Hop Universal Recursion Architect, Instrumented CashVM Superoptimization Analyst, Upstream Crypto/FV Scout) and **stress-tested + reconciled by 2 independent hostile critics** (Critic 1: ISA/AIR/Soundness Adversary; Critic 2: CashVM/GKR4/Prover Reality Checker) following live unmodified BCHN `v29.1.0` verification of Stage 1 (`minivm-v2`, `35.6 KB`), Stage 2 (`recursive-whir`, `99.9 KB`), and Stage 3 (`recursive-rv32im`, `225.4 KB` 3-tx standard / `222.1 KB` 1-tx nonstandard / `148.4 KB` `bch-spec`).

---

## 1. Executive Summary — Reconciled After Hostile Review

Taking a step back exposed **why** Stage 2 (`99.9 KB`, `78.1M` ops) and Stage 3 (`225.4 KB`, `172.5M` ops, 3 txs) hit the BCH-2026 `79.96M`-op single-tx conservation wall: **NOT** because of `[BCIKS20]` Johnson query counts (`~30M` ops), but because **hand-unrolling bespoke recursive schedule AIRs** (`770` constraints, `150` `SBOX7`s, `43 KB` CashVM blobs, `107.3M` AIR ops, `23.4 KB` precomp witness tables) explodes CashVM op-cost.

Both hostile critics **validated the core `BCH-RecCPU` breakthrough** and caught **6 real v1 bugs/underestimates before writing a single line of code**:
1. **`DEG_ZC = 9` is mandatory** (`eq_tau * is_full * (S_i + rc_i)^7`), plus round-constant selection must use **1-hot boolean columns** (avoiding a degree-49 Lagrange bomb) and handle Poseidon2's **initial `M_E`** before FR0.
2. **Naive `32,768 × 32` (`11`-row `DM-GL16`, 5-reg scalar CPU) overflows rows** (`~50.4k` for 1-Hop `L0a`, `~50.7k–65k` for 2-Hop `L1`).
3. **`4-ary GKR-LogUp` proof bytes & ops were underestimated** (`7,344 B` / `~6.7–7.1M` ops for `2 × 4^7 = 32,768` leaves, `6,408 B` / `~5.8M` ops for `4^7 = 16,384` leaves; cannot share an input with `a_final`).
4. **`BCH_RecCPU_AIR` bytecode & ops were underestimated** (`~5.8–6.6 KB` / `~5.5–6.3M` ops including incompressible `1.23 KB` RC tables, `APPLY_ME_INV_PK`, and Zerocheck-batched GKR leaf).
5. **RAM bus soundness & `N_NEXT = 32`:** Replaced 5-fraction RAM overflow with `T_U12`/`T_U11` + merged analytic `RAM_INIT/FINAL` on rows `0..1023` (closes duplicate-init attack), and set `N_NEXT = 32` (power-of-2 `EVAL_W0`).
6. **Hidden B2 ZK leak in inner `RV32IM` (`rv32im_air.rs` + `gkr4_logup.rs`):** `TAG_BLIND` only lived in the top half (`row_bit[MSB] == 1`), leaking Layer 0's `(pl0, ql0)` over `READ_WIT`. Fixed in `BCH-RecCPU`'s inner `L0a`/`L0b` prover by placing cancelling `TAG_BLIND` pairs in **both** halves + Libra-masking inner `Gkr4` sumchecks.

### The Reconciled Architecture: **`64`-Column `BCH-RecCPU`** (`6`-Row `DM-GL16` + `8` EF Regs + VLIW `BF_STEP`/`MAC`)

Moving from `32` columns (`11`-row `DM-GL16`) to **`64` columns (`N_NEXT = 32`, `DEG_ZC = 9`, `6`-row `M_E^{-1}`/`M_I^{-1}` `DM-GL16` with `R_P = 26` + `8` EF registers + VLIW `RAM + BF_STEP/MAC`)** solves BOTH Critic 1's row overflow AND Critic 2's `GKR4` op-cost wall simultaneously:
- **`4` full-round rows (`2` full rounds/row, `4` 1-hot cols `f_0..f_3`) + `1` single partial-round row (`25` cols `y_0..y_{24}` + `M_I^{-1}` eliminating `y_{25}`, all `R_P = 26` partial rounds in 1 row!) + `1` `PERM_START` row (`S_next = M_E(S)`)** = **`6` rows/perm** (`1.83×` faster than `11`-row, only `58` `SBOX7`s = `1.47M` ops in CashVM!).
- **Single-parameter scaling (`LOG_ROWS = 14` vs `15`):** Gate 0c's exact ISA simulator decides whether 1-Hop & 2-Hop fit inside **`16,384 × 64` (`M0 = 20`, `~90.8 KB`, `+9.2 KB` free)** or use **`32,768 × 64` (`M0 = 21`, `~97.1 KB` raw / `~95 KB` w/ `compact.mjs` v2, `+5 KB` free, `72,000+`-cycle equivalent capacity)** — using the **exact same `64`-column AIR**!

### Before vs. After (All Strict `>= 128.00`-Bit Conservative `[BCIKS20]` Johnson, `0 B` Padding, `0 B` Malleability)

| Architecture | Txs (Std Relay) | Inputs | Honest Total Size | Honest CashVM Ops | Live / Est. BCHN `v29.1.0` | Free Vault Room (`<= 100 KB`) | Prover Peak RSS (Streaming) | CashVM Code to Certify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Stage 2 (`recursive-whir`) | `1` | `12` | `99.9 KB` | `78.1M` (`97.9%`) | `24.1 ms` *(live)* | `< 120 B` | `1.65 GiB` | `36.6 KB` |
| Stage 3 (`recursive-rv32im`) | `3` (1 blk) | `29` | `225.4 KB` | `172.5M` (`96%`) | `45.3 ms` *(live)* | `30.7 KB` *(in `TX 3`)* | `1.65 GiB` | `69.2 KB` |
| **`BCH-RecCPU` `M0=20` (`16,384×64`)** | **`1`** | **`10`** | **`~90.8 KB`** *(~89 KB w/ `compact` v2)* | **`~54M` (`~75%`)** | **`~17–19 ms`** | **`~9.2 KB` FREE** *(~11 KB w/ `compact` v2)* | **`~1.65–2.4 GiB`** (`~0.9–1.4 GiB` w/ `drop0`) | **`~16 KB`** |
| **`BCH-RecCPU` `M0=21` (`32,768×64`)** | **`1`** | **`10`** | **`~97.1 KB`** *(~95 KB w/ `compact` v2)* | **`~57M` (`~78%`)** | **`~18–20 ms`** | **`~2.9–5.0 KB` FREE** | **`~3.0–4.2 GiB`** (`~1.8–2.4 GiB` w/ `drop0`) | **`~16 KB`** |

---

## 2. Exact Reconciled `64`-Column `BCH-RecCPU` Design

### 2.1 Column Layout (`64` Columns, `N_NEXT = 32`, `DEG_ZC = 9`)
- **`cols[0..16]` (shifted):** `DM-GL16` state `S[0..15]` = CPU EF register bank `R0..R4` (`15` F) + `idx` (`1` F).
- **`cols[16..20]` (shifted):** `pc`, `perm_step`, `is_full2`, `is_part` (`is_cpu = 1 - is_full2 - is_part`, all boolean & mutually exclusive; `is_cpu * perm_step == 0`).
- **`cols[20..32]` (shifted):** `R5..R7` (`9` F = `3` extra EF registers, giving **`8` EF registers total**) + `3` scalar loop/pointer registers (`loop_cnt, ptr0, ptr1`).
- **`cols[32..64]` (`32` unshifted scratch columns, reused by mode):**
  - **`is_full2 == 1` (`4` rows/perm, `2` full rounds/row):**
    - `cols[32..48]` (`16` cols): intermediate `T[i] = (S[i] + rcA[i])^7`.
    - `cols[48..52]` (`4` cols): 1-hot boolean `f_0..f_3` (mapping `perm_step ∈ {1, 2, 4, 5}`, so `rcA, rcB` are **degree `1`**, keeping `eq_tau * is_full2 * ((S + rcA)^7 - T) == 0` and `eq_tau * is_full2 * ((M_E(T) + rcB)^7 - M_E^{-1}(S_next)) == 0` strictly **`DEG_ZC = 9`**!).
    - Verified exact inverse: `175 * M_E^{-1} = (5 I_4 - J_4) ⊗ circ(-4, 3, -11, 17)` (`APPLY_ME_INV_PK` measured `230.5k` ops, `555 B` in 17-byte slots).
  - **`is_part == 1` (`1` row/perm, ALL `R_P = 26` partial rounds!):**
    - `cols[32..57]` (`25` cols): `y_0..y_{24}` (`y_k = (s0_k + RC_INT[k])^7`, hardcoded degree-0 constants!).
    - `y_{25}` eliminated via exact Sherman-Morrison `M_I^{-1}(S_next)`: `eq_tau * is_part * ((s0_{25} + RC_INT[25])^7 - (M_I^{-1}(S_next))_0) == 0` (deg `9`) + `15` linear equalities `(M_I^{-1}(S_next))_i == s_i^{(25)}`.
  - **`is_cpu == 1` (VLIW `RAM + ALU/BF_STEP/MAC` + `PERM_START`):**
    - Dedicated `PERM_START` opcode computes `S_next = M_E(S)` (linear, `0` S-boxes) and enters `perm_step_next = 1`.
    - Accumulator + 8-EF-reg VLIW ISA supports 1-cycle fused **`BF_STEP`** (`out = (a + b) + r * w_inv * (a - b)`, deg `3`), **`MAC`** (`R_acc += R_a * R_b`, deg `2`), **`DM_ADD`**, and parallel **`LOAD`/`STORE`**, plus `T_U12`/`T_U11` range checks (`36` bits/row in `3` cols).

### 2.2 Sound 4-ary GKR-LogUp Bus (`1` Leaf/Row, Zerocheck-Batched)
- **Exact `4` atomic fractions/row (`ROM`, `RAM_R`, `RAM_W`, `RANGE/PUB`)** with strictly **degree-`1` denominators `d_0..d_3`** (gating only in numerators `m_0..m_3` of deg `<= 2`, dummy `d_j = gamma` on inactive rows). Combined leaf `eq(r_leaf, x) * (P + lam * Q)` has degree `<= 6 <= DEG_ZC = 9` and is **batched directly into the outer Zerocheck sumcheck** (`+328k` ops for `EVAL_EQ`, saving `+768 B` vs a separate opening!).
- **Merged Analytic `RAM_INIT + RAM_FINAL`** on fixed rows `0..1023` (`addr = clk`, analytic — eliminates duplicate-init attacks with `0` extra shifted cols!).
- **Layer-0 Root Check & `PubStmtBytes` Binding:** CashVM computes `P_pub / Q_pub` from `PubStmtBytes` (with multiplicity `+1` per word) and checks `p_root * Q_pub + P_pub * q_root == 0` AND `(q_root * Q_pub) * inv_den == 1` (zero-denom guard); fixed boundary row enforces `S[0..5] == REC_CPU_ROM_HASH[0..5]` (`0 B` `INNER_CHAL`, `0 B` ROM on L1).

### 2.3 Verified `whir_bits.py` Parameters (`multifold_conservative = True`, `DEG_ZC = 9`, `N_NEXT = 32`)
- **L0a (`RV32IM M16`, Full ZK + Dual-Half `TAG_BLIND` + Libra GKR):** `LB=10, K=[5,5], ds=[1], Q=[23,17], fp=[21,25], qp=[22,17], mf=6` → **`131.88 b`**
- **L0b (`RV32IM M20`, Full ZK + Dual-Half `TAG_BLIND` + Libra GKR):** `LB=7, K=[5,4,4], ds=[1,1], Q=[33,21,17], fp=[21,21,24], qp=[22,21,17], mf=7` → **`131.53 b`**
- **L1 (`Hop 1 RecCPU M21`, Non-ZK, Tuned):** `LB=9, K=[5,4,4,3], ds=[2,2,1], Q=[26,19,16,13], fp=28, qp=24, mf=5` → **`131.61 b`** (or `K=[5,5,4], Q=[26,19,15], mf=7` → `131.98 b`)
- **L2 Option 1 (`M0=20, 16,384×64`, SHA256-WHIR, Non-ZK):**
  - `LB=9, K=[5,4,4], ds=[2,1], Q=[24,18,14], fp=[26,25,28], qp=[28,28,28], H=[24,23,22], mf=7` → `lam_iop = 129.03+ b`, **`~90.8 KB` (`+9.2 KB` free)**, `GKR4(4^7) = 6,408 B / 5.8M ops`, streaming trees `1.79 GiB` (`0.77 GiB` w/ `drop(tree0)`).
  - `LB=8` variant (`H=[23,23,22], Q=[27,18,14]`): **`~92.5 KB` (`+7.5 KB` free)**, `1.28 GiB` trees (`0.77 GiB` w/ `drop0`), `~6–8 s` outer prove!
- **L2 Option 2 (`M0=21, 32,768×64`, SHA256-WHIR, Non-ZK — 2× Row Capacity!):**
  - `LB=9, K=[5,4,4], ds=[2,1], Q=[24,18,14], fp=[27,26,28], qp=[28,28,28], H=[25,24,23], mf=8` → `lam_iop = 129.03+ b`, **`~97.1 KB` raw / `~95 KB` w/ `compact.mjs` v2 (`+3–5 KB` free)**, `GKR4(2×4^7) = 7,344 B / 6.7M ops`, streaming trees `3.58 GiB` (`1.54 GiB` w/ `drop(tree0)`).
- **E2E Conservative `[BCIKS20]` Johnson Union Bounds:** **1-Hop `>= 128.84 bits`**, **2-Hop `>= 128.61 bits`** (for $K$-step IVC, bump off-chain L0/L1 by $+\log_2(K)$ bits).

---

## 3. CashVM Superoptimization & Upstream Crypto/FV Triage (Unchanged Ground Truth)

- **CashVM cost physics (instrumented patched `libauth`):** Instruction-count dominated (`62.4%`), `stackPushedBytes` (`20.1%`), `arithmeticCost` (`17.1%`). `MULE_PK` (`4.3%`), `MULE_RAW` (`2.7%`), `CANON17` (`6.3%`), `SBOX7_PK` (`6.9%`) are already near optimal.
- **High-ROI tooling to ship alongside `BCH-RecCPU`:**
  1. **`compact.mjs` v2:** Hierarchical 1-byte ID allocator (`0..9` global + `10..16` local, saves `~1.5–2.0 KB` free), op-cost-aware outlining (`800 ops/B` density law), and `origId < 0` bug fix (`compact.mjs:280`).
  2. **AVX-512 8-lane Goldilocks `DM-GL16` PoW kernel** (`4–6×` faster off-chain proving on Ryzen 9 7900).
  3. **Poseidon2 `R_P = 22 → 26`** hardening against 2026 wide-state GSR subspace-skipping attacks.
  4. **Lean 4 `v4.20 → v4.35+` upgrade** (`grind` `x^p = x` Gröbner basis + `bv_decide`) for certifying the permanent `~16 KB` `BCH-RecCPU` verifier after live BCHN verification.
- **Confirmed Skips:** Beyond-Johnson RS capacity conjectures (disproved by `[CS25]`/`[KKH26]`/`[DKTZ26]`), Binius64 (`36×` binary-field penalty), LatticeFold+/Jolt (`2.5×` larger + Module-SIS risk).

---

## 4. Gate 0 Go/No-Go Plan (Immediate Execution Before Full Rust Prover)

De-risk all three critical unknowns in parallel inside `bch-zk-verifiers/stark/bch-reccpu/`:
1. **Gate 0a (`onchain/gate0-gkr4.mjs`):** Real CashVM `4-ary GKR-LogUp` verifier on `bchStdPatched` for **BOTH `16,384 = 4^7` (`6,408 B`) and `32,768 = 2 × 4^7` (`7,344 B`)** — unrolled `SC_DEG5`, Layer-0 zero-denom guard + `PubStmtBytes` binding, SHA-256 FS, 10/10 tampers rejected. **Pass:** `blob_gkr4 <= 950 B`, `opCost <= 6.8M` ops (`< 88%` on `<= 9,950 B` input).
2. **Gate 0b (`onchain/gate0-air.mjs`):** Exact `64`-column (`N_NEXT = 32`, `DEG_ZC = 9`, `R_P = 26`, `6`-row `DM-GL16`, `4` 1-hot FR cols, `8` EF regs + VLIW `BF_STEP`/`MAC`, `T_U12`, analytic `RAM_INIT/FINAL`, Zerocheck-batched 4-frac GKR leaf) algebraic spec + 10th finite-difference `DEG_ZC <= 9` proof + real CashVM skeleton benchmarked on `bchStdPatched`. **Pass:** `blob_reccpu_air <= 7,000 B`, `opCost <= 6.5M` ops (`< 84%` on `IN 3`).
3. **Gate 0c (`prover/gate0-sim/`):** Exact `RecCPU` ISA simulator + ROM cycle counter executing the real `L0a` (`RV32IM M16`) and `L1` (`Hop 1 RecCPU`) verifier programs to measure exact row counts (locking `16,384 × 64` `M0 = 20` vs `32,768 × 64` `M0 = 21`) and `REC_CPU_ROM_HASH`.

**After Gate 0 Passes:** Wave 1 (Full Rust `bch-reccpu` prover + dual-half `TAG_BLIND` / Libra GKR ZK fix in `L0a`/`L0b` + AVX-512 PoW) → Wave 2 (`compact.mjs` v2 + 10-input `<= 100 KB` CashVM verifier + 4-VM `test-tx.mjs` + `node-smoke.mjs`) → Live unmodified **BCHN `v29.1.0`** verification of `fibonacci.elf`, `rollup_transfer.elf`, and 2-hop `sha256_preimage.elf` (`4,810` cycles) in **ONE SINGLE `<= 100 KB` standard transaction**!
