# `M2` Feasibility Study: 100% Hash-Only (Zero Poseidon2) Post-Quantum Private-Spend STARK on Bitcoin Cash (BCH-2026)

> **Headline Answer: YES — a 100% hash-only, zero-Poseidon2, 128-bit provably sound, full zero-knowledge depth-20 Merkle private-spend STARK (`M2-BLAKE3`) fits comfortably inside ONE single standard Bitcoin Cash 2026 transaction (`78.8–82.6 KB <= 100,000 B`)!**
>
> Using **`M2-BLAKE3`** (22 standard single-chunk BLAKE3 compressions inside a `8,192 × 32` Quarter-`G` + `XOR4` AIR with **1-Phase GKR-LogUp (`[PH23]`)** and **3-Round `Goldilocks³` + SHA-256 WHIR**), we achieve **`128.31–129.03`-bit conservative Johnson soundness** (`whir_bits.py`, published theorems only), **full B1–B3 ZK**, **`2.3 GB` realistic Rust prover RAM** (`~2–4 s` 8-core prove time), and **`82,583 B` total measured BCH-2026 score** (`11` inputs, `maxUnl = 9,268 B <= 10,000 B`, `maxOp = 97.99%`, `800 B` total pad) — or **`78,839 B`** at `LB0 = 10` (`9.2 GB` RAM).
>
> By contrast, **`M2-SHA256-22`** (unpadded Davies-Meyer 22-compression SHA-256 via `Spread8` GKR-LogUp) barely clears the 1-TX cap at **`95,085 B`** (`12` inputs, `maxUnl = 9,631 B`), **full FIPS 180-4 2-block padded `M2-SHA256-44`** overflows 1-TX at `2.3 GB` RAM (`105.8 KB`, requiring `9.2 GB` RAM to squeeze into `94.0 KB`), and **`M2-Keccak-22` (FIPS 202 SHA3-256)** overflows both `HEAD` (`> 10 KB`) and 1-TX at `2.3 GB` RAM.

**Directory:** [research-m2-sha/](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-m2-sha/) (strictly isolated; zero edits outside this directory).  
**Verification Basis:** Every soundness bound is computed by [whir_bits.py](file:///home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc/whir_bits.py) (`[BCIKS20]` Thm 7.4 + `[ACFY25]` Thm 4.8/5.1/5.6 + `[BGKTTZ]` Cor. 5); every CashVM op-cost and shard byte measurement is executed on **patched `@bitauth/libauth`** (`looseStdPatched` & `bchConsPatched`, matching stock BCHN v29.1.0 exact op-cost accounting); and both `M2-BLAKE3` and `M2-SHA256-22` have working 22-compression AIR + LogUp constraint checkers verified against official test vectors and adversarial tamper suites.

---

## 1. Master Comparison Table (`M1` Poseidon2 vs `M2` 100% Hash-Only on BCH-2026)

All `M2` rows target the **exact same private-spend semantics** as `M1` (`20`-level Merkle inclusion proof + note commitment `cm` + nullifier `nf` + on-chain `CTX` binding = **22 hash compressions**), at **≥ 128-bit conservative Johnson soundness** (`multifold_conservative=True`, `fold_pow=27`, `query_pow=28`), **32 B SHA-256 digests**, and **full B1–B3 zero-knowledge**.

| Protocol / Architecture | Inside-Circuit Hash (22 calls) | Trace (`M0`) & WHIR Rounds | $\lambda_{\text{IOP}}$ (cons / std) | Raw Proof B *(WHIR + GKR/T0b)* | BCH-2026 Tx / **Score B** | Inputs | CashVM `EVAL_AIR` Op-Cost | Total Op-Cost | Peak Rust RAM / Est. 8c Prove | Fits 1-TX (`<=100 KB`)? |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| **`whir-m1-d13`** *(measured baseline)* | Poseidon2-Gl-8 (8+22 rds) | `M0=13`, 1-rd (`LB0=12, K=[6], Q=[18]`) | 129.94 / 131.21 b | `24,026 B` | `38,069` / **`38,464 B`** | **5** | `4.83M` *(40 S-boxes)* | `29.1M` *(9.75 ms)* | `~0.4 GB` / `~0.8 s` | **YES** *(deployed)* |
| **`whir-m1-d13-v2`** *(measured v2)* | Poseidon2-Gl-8 (8+22 rds) | `M0=13`, 1-rd (`LB0=12, K=[6], Q=[17]`) | 128.26 / 129.00 b | `23,266 B` | `35,573` / **`35,889 B`** | **4** | `4.48M` *(32 S-boxes)* | `26.8M` *(~8.9 ms)* | `~0.4 GB` / `~0.8 s` | **YES** *(deployed)* |
| **`M2-BLAKE3` [A2: 4-Frac GKR-LogUp, `LB0=10`]** *(patched-libauth)* | **BLAKE3** *(100% standard 64B)* | **`M0=19`**, 3-rd (`K=[5,4,3], Q=[21,15,13]`) | **129.03** / 130.1 b | `61,850 B` *(51.3 + 10.5 KB)* | `77,970` / **`78,839 B`** | **11** | **`1.27M`** *(3.8× cheaper!)* | `43.4M` *(~14 ms)* | `~9.2 GB` / `~6–10 s` | **YES (`78.8 KB`)** |
| **`M2-BLAKE3` [A2: 4-Frac GKR-LogUp, `LB0=8`]** ★ *(patched-libauth)* | **BLAKE3** *(100% standard 64B)* | **`M0=19`**, 3-rd (`K=[5,4,3], Q=[26,17,14]`) | **128.31** / **128.80 b** | `65,428 B` *(54.9 + 10.5 KB)* | `81,714` / **`82,583 B`** | **11** | **`1.27M`** *(3.8× cheaper!)* | `46.3M` *(~15 ms)* | **`~2.3 GB`** / **`~2–4 s`** | **YES (`82.6 KB`)** ★ |
| **`M2-BLAKE3` [A1: Pure Linear GKR-LogUp, `LB0=8`]** *(patched-libauth)* | **BLAKE3** *(100% standard 64B)* | **`M0=19`**, 3-rd (`K=[5,4,3], Q=[26,17,14]`) | **128.31** / **128.80 b** | `66,244 B` *(54.9 + 11.3 KB)* | `82,522` / **`83,391 B`** | **11** | **`1.27M`** | `46.9M` *(~15 ms)* | **`~2.3 GB`** / **`~2–4 s`** | **YES (`83.4 KB`)** |
| **`M2-BLAKE3` [B: 2-Phase LogUp `Tree 0a+0b`]** *(whir_bits)* | **BLAKE3** *(100% standard 64B)* | `M0=19+18`, 3-rd (`LB0=8, K=[5,4,3]`) | 128.31 / 128.80 b | `73,136 B` *(54.9 + 18.2 KB)* | `86,279` / **`86,774 B`** | 11 | `~1.8M` | `~44M` | `~2.3 GB` / `~3–5 s` | **YES** *(+4.2–7.7 KB vs GKR)* |
| **`M2-BLAKE3` [C: Zero-Lookup Bitwise QG]** *(whir_bits)* | **BLAKE3** *(100% standard 64B)* | `M0=21`, 3-rd (`LB0=6, K=[5,5,5], Q=[34,21,15]`) | 128.15 / 128.79 b | `81,456 B` *(single tree)* | `97,506` / **`98,091 B`** | 13 | `~4.9M` | `~50M` | `~2.3 GB` / `~3–5 s` | **BARELY** *(98.1 KB)* |
| **`M2-SHA256-22` [A2: Spread8 GKR-LogUp, `LB0=7`]** *(patched-libauth)* | **SHA-256 compress** *(unpadded DM)* | **`M0=20`**, 3-rd (`K=[5,4,4], Q=[30,19,15]`) | **129.89** / 130.5 b | `76,084 B` *(64.4 + 11.7 KB)* | `94,137` / **`95,085 B`** | **12** | **`3.31M`** *(1.46× cheaper!)* | `54.0M` *(~18 ms)* | **`~2.3 GB`** / `~2.5–4.5 s` | **YES (`95.1 KB`)** |
| **`M2-SHA256-22` [B: 2-Phase LogUp]** *(whir_bits)* | **SHA-256 compress** *(unpadded DM)* | `M0=20+19`, 3-rd (`LB0=7, K=[5,5,4]`) | 129.54 / 130.1 b | `89,756 B` | `104,392` / **`104,977 B`** | 13 | `~3.8M` | `~55M` | `~2.3 GB` / `~3–5 s` | **FAIL** *(> 100 KB at 2.3 GB RAM)* |
| **`M2-SHA256-44` [A2: FIPS 180-4 Padded, `LB0=6`]** *(whir_bits)* | **SHA-256 FIPS 180-4** *(44 comps!)* | `M0=21`, 3-rd (`LB0=6, K=[5,4,5], Q=[34,21,16]`) | 128.15 / 128.79 b | `88,919 B` *(75.9 + 13.1 KB)* | `105,136` / **`105,766 B`** | 14 | `3.31M` | `~62M` | `~2.3 GB` / `~3–5 s` | **FAIL** *(needs 9.2 GB -> 94.0 KB)* |
| **`M2-Keccak-22` [C: FIPS 202 SHA3-256]** *(whir_bits)* | **Keccak-f[1600]** *(FIPS 202)* | `M0=22`, 3-rd (`LB0=7, K=[5,5,5], Q=[30,19,15]`) | 128.48 b *(r2_fold)* | `82,932 B` *(single tree)* | `~97.6–104.5 KB`* | 12–13 | `~5.5M` | `~50–54M` | `~9.2 GB` / `~8–12 s` | **FAIL at 2.3 GB** *(HEAD > 10 KB)* |

*\*Note on funding outputs: `whir-m1-d13` and our patched-`libauth` rows count exact P2S funding outputs (`79 B × N_inputs`); `whir_bits.py` rows use `45 B × N_inputs` (a small `34 B × N_inputs ≈ 374–442 B` difference, accounted for accurately in the patched-`libauth` rows).*

**Headline Cost of Dropping Poseidon2 Completely (`M1 → M2-BLAKE3`):**
- **Transaction size:** **`35.9 KB → 82.6 KB`** (**`2.30×`** at `2.3 GB` RAM; **`2.20×`** at `78.8 KB` / `9.2 GB` RAM) — still **well inside 1 standard BCH-2026 transaction (`< 100 KB`)**!
- **Inputs:** **`4 → 11` inputs** (every input `<= 9,268 B`, `<= 98.0%` op-cost, `< 11%` hash iterations, only `800 B` total zero-pad!).
- **On-chain verification time:** **`~9–10 ms → ~15 ms`** on BCHN v29.1.0 (proportional to `46.3M / 29.1M ≈ 1.59×` total op-cost).
- **Prover cost:** **`~0.8 s / 0.4 GB → ~2–4 s / 2.3 GB`** on an 8-core laptop (still entirely practical for a desktop/mobile private-spend wallet!).

---

## 2. Exact Statement `M2` Cost Model: Why BLAKE3 Crushes SHA-256 & Keccak

Every `M2` proof binds the exact same 96-byte public statement (`ROOT` 32 B, `NF` 32 B, `CTX` 32 B) via 22 hash calls:
1. `cm = H_cm(sk || note_rand)` (1 call, 64-byte input → 32-byte digest)
2. `nf = H_nf(sk || cm)` (1 call, 64-byte input → 32-byte digest `== NF`)
3. `cur_0 = cm`; for `d = 0..19`: `cur_{d+1} = H_mt(dir_d ? sib_d || cur_d : cur_d || sib_d)` (20 calls; `cur_20 == ROOT`)

| Metric (for 22 Merkle/Note Hashes) | **BLAKE3** *(Winner)* | **SHA-256 (unpadded DM)** | **SHA-256 (FIPS 180-4 padded)** | **Keccak-f[1600] / SHA3-256** |
|---|---:|---:|---:|---:|
| Compressions / Permutations per 64 B node | **1** *(native 64B chunk!)* | 1 *(custom unpadded IV)* | **2** *(64B + 2nd padding block!)* | **1** *(rate = 136 B)* |
| Total Compressions for `M2` | **22** | 22 | **44** | 22 |
| Rounds per Compression | **7** *(56 `G`-calls)* | 64 *(+ 48 msg schedule)* | 64 *(+ 48 msg schedule)* | 24 *(1,600-bit state)* |
| 32-bit Bitwise Ops (total for `M2`) | **`5,104` XORs** | `~14,080` *(3-way XOR/Maj/Ch)* | `~28,160` | `844,800` state-bit rounds |
| 32-bit Modular Adds (total for `M2`) | **`4,928`** | `13,200` | `26,400` | `0` *(pure binary chi)* |
| Rotation Offsets | **`{16, 12, 8, 7}`** *(3/4 nibble-aligned!)* | `{2,6,7,11,13,17,18,19,22,25}` | `{2,6,7,11,13,17,18,19,22,25}` | 24 distinct offsets `1..62` |
| Optimal Lookup Table | **`T_XOR4` (256 entries!)** | `T_spread8` (256 entries) | `T_spread8` (256 entries) | None *(bit-sliced deg-3)* |
| Verified LogUp Terms (exact code count) | **`55,696` (`<= 2^{16}`)** | **`114,752` (`<= 2^{17}`)** | `229,504` (`<= 2^{18}`) | `0` |
| Minimum Witness Trace (`N_rows × W`) | **`8,192 × 32 = 2^{18}`** | `8,192 × 64 = 2^{19}` | `16,384 × 64 = 2^{20}` | `16,384 × 128 = 2^{21}` |
| Committed MLE Variables `M0` *(w/ B1+B2 ZK)* | **`M0 = 19`** | **`M0 = 20`** | **`M0 = 21`** | **`M0 = 22`** |

### Why BLAKE3 Wins So Decisively
1. **Standard, Unmodified Single-Block Compression:** BLAKE3's native chunk block size is 64 bytes (`flags = CHUNK_START | CHUNK_END | ROOT = 0x0B`, `block_len = 64`), so hashing `L || R` (64 B) is **100% standard unmodified BLAKE3** in **1 single compression**! Standard FIPS 180-4 `SHA256(L || R)` appends `0x80 || 0x00... || 0x200` which spills into a **2nd compression block** (`44` compressions total = `4.12×` more lookup terms than BLAKE3!). Even with unpadded Davies-Meyer `SHA256_COMPRESS`, SHA-256 still needs **`2.06×` more lookups** (`114,752` vs `55,696`) and **`2×` more trace cells** (`M0 = 20` vs `19`).
2. **Nibble-Aligned Rotations + Our 1-Bit `ROTR 7` Trick:** Three of BLAKE3's four rotations (`16, 12, 8`) are **exact multiples of 4 bits** — meaning in 4-bit nibble representation they are **zero-cost linear index permutations**! For the fourth rotation (`ROTR 7`), we only split **1 single bit** `b7 = z_1 >> 3` (`z_lo7 = z_0 + 16*(z_1 - 8*b7)`, `z_hi25 = b7 + 2*(z_2..z_7)`) and enforce `0 <= z_1 - 8*b7 <= 7` with **ZERO extra tables** by looking up `(z_1 - 8*b7, 8, z_1 - 8*b7 + 8)` in the **same `256`-entry `T_XOR4` table** (since for 4-bit `u`, `u ^ 8 == u + 8` iff `u ∈ [0..7]`)!
3. **Why Keccak-f[1600] / SHA3-256 Loses Despite Degree-2 `chi`:** Although Keccak has no modular additions, its 1,600-bit state × 24 rounds × 22 permutations = `844,800` state-bit evaluations, and its 24 irregular `rho` lane rotations prevent byte/nibble limb packing. That forces `M0 = 22` (`8×` more cells than BLAKE3!), hitting both the `Goldilocks³` Johnson `fold_pg` ceiling at `LB0 >= 8` and overflowing `HEAD` (`> 10 KB`) and 1-TX (`> 100 KB`) at `2.3 GB` RAM.

---

## 3. Core Architectural Discoveries (Goldilocks³ WHIR + GKR-LogUp on CashVM)

### 3.1 The 3-Way Lookup Triangle on BCH-2026: Why 1-Phase GKR-LogUp Wins
A naive Plonky3/Stwo port uses **2-Phase LogUp** (commit main trace `Tree 0a`, squeeze `(gamma, beta)`, commit auxiliary inverse/running-sum columns `Tree 0b`). On BCH-2026, adding a second base-layer Merkle tree `Tree 0b` costs **`+13–18 KB`** of pruned SHA-256 siblings + leaves!

Instead, using **1-Phase GKR-LogUp (`[PH23]`, ePrint 2023/1284)** over `Goldilocks³` eliminates **`Tree 0b`** completely:
- **Zero auxiliary commitment (`Tree 0b` = `0 B`)**, zero running-sum column `S`, zero inverse columns `h_i`!
- A depth-`d` layered binary fraction-addition tree $\frac{p_L}{q_L} + \frac{p_R}{q_R} = \frac{p_L q_R + p_R q_L}{q_L q_R}$ reduces the entire LogUp grand sum $\sum \frac{m_i}{q_i} = 0$ directly to linear evaluations of `f_main` (batched into the **same single-tree WHIR opening**!).
- **Honest Soundness Accounting (`MLE(f·g) ≠ MLE(f)·MLE(g)`):**
  - **Option A1 (Textbook Pure Linear-Leaf `[PH23]`, `d = 16` for BLAKE3's `55,696` terms):** Every leaf is a linear combination of `f_main` (zero extra leaf sumcheck!). Costs `136` degree-3 sumcheck rounds + `16` layer transitions = **`11,328 B`** (`9.06M` measured op-cost across 2 CashVM inputs).
  - **Option A2 (4-Fraction Leaf-Batched `d = 14` + Exact `13`-Round Deg-5 Leaf-Eval Sumcheck):** Combines 4 linear fractions at each GKR leaf (`105` deg-3 rounds + `14` layers = `8,904 B`) PLUS an explicit `13`-round degree-5 sumcheck (`1,608 B`) reducing leaf `(P, Q)` cleanly to `f_main(r_sc)`. Total **`10,512 B`** (**`-816 B`** smaller than A1, and **`-7.7 KB` smaller than 2-Phase `Tree 0a + Tree 0b`**!).
  - **Option C (Zero-Lookup Pure Bitwise):** Eliminates LogUp & GKR entirely, but blows up `M0` from `19 → 21` (`+15.5 KB` total score vs A2!).

### 3.2 Spread-Bit Wraparound Security Catch on `Goldilocks` (for `M2-SHA256`)
In `Goldilocks` ($p = 2^{64} - 2^{32} + 1 = \texttt{0xFFFFFFFF00000001}$), adding three 32-bit spread words has max value $3 \times \texttt{0x5555555555555555} = 2^{64} - 1 \ge p$, allowing a malicious prover to forge a spread identity via wraparound by $p$!
- **Our Fix (Verified in `ref/sha256_m2_air.mjs`):** Partition every SHA-256 word at the rotation boundaries **plus bit 16** (so all chunks are `<= 8` bits, using a single `256`-entry `T_spread8` table) and verify two separate **16-bit spread equations** (`lo16` and `hi16`). Because $\text{LHS}, \text{RHS} \le \texttt{0xFFFFFFFF} < 2^{32} \ll p$, modular wraparound is **mathematically impossible**.

### 3.3 Why `Goldilocks³` Still Dominates 31-Bit Fields and Binius for `M2`
Even though `M2` uses 32-bit bitwise hashes (not 64-bit Poseidon2), **`Goldilocks³` remains the global optimum on BCH-2026 CashVM** (grounded in [research-clean-sheet/REPORT.md](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/REPORT.md)):
1. **32-bit Modular Addition Native Fit:** In `Goldilocks` ($p \approx 2^{64}$), adding up to five 32-bit words (`h + S1 + Ch + K + W` in SHA-256, or `a + b + m` in BLAKE3) NEVER overflows $p$, making 32-bit modular addition a **single degree-1 equation** with a tiny 2–3 bit carry. Over 31-bit fields (`KoalaBear`/`BabyBear`/`M31`), 32-bit words don't even fit in 1 field element (forcing 16-bit limb carries everywhere!) AND `128`-bit Johnson soundness requires degree-6 extensions (`~3.3×` higher CashVM `ext_mul` op-cost: `24.5k` vs `7.4k`).
2. **Binary Fields / Binius:** As proved in `research-clean-sheet`, `GF(2^{128})` **fails `[BCIKS20]` Johnson soundness** (max `65.7–71.7` bits), forcing **`GF(2^{192})`** whose fastest CashVM spaced-byte `OP_MUL` costs **`49,420` op-cost (`5.36×` `Goldilocks³`)**, exploding CashVM op-cost padding well beyond `100 KB`.

---

## 4. Real Patched-`@bitauth/libauth` CashVM Benchmarks & Reference Verifiers

All scripts below ran cleanly with zero errors on **stock BCHN v29.1.0-exact patched `@bitauth/libauth`** (`looseStdPatched` & `bchConsPatched`).

### 4.1 Working 22-Compression Reference AIR + LogUp Checkers
1. **[ref/blake3_m2_air.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-m2-sha/ref/blake3_m2_air.mjs):**
   - Official `BLAKE3("")` vector verified (`af1349b9...41f3262`).
   - Full 22-compression depth-20 Merkle private-spend trace (`5,104 / 8,192` rows × `32` cols, `M0 = 19`): **`airErrors = 0`**, **`logupZero = true`** over $\mathbb{F}_{p^3}$, exact **`totalLogupTerms = 55,696 <= 2^{16}`**.
   - **8 / 8 adversarial tampers CAUGHT** (bad `XOR4` nibble, bad carry, forged `ROTR7` bit `b7`, bad table multiplicity, bad State Bus word, forged Merkle sibling, non-boolean `dir`, mismatched `sk` between `cm` and `nf`).
2. **[ref/sha256_m2_air.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-m2-sha/ref/sha256_m2_air.mjs):**
   - Official FIPS 180-4 `SHA-256("")` vector verified (`e3b0c442...852b855`).
   - Full 22-compression 16-bit-split `Spread8` AIR + LogUp: **`airErrors = 0`**, **`logupZero = true`**, exact **`totalSpread8Lookups = 114,752 <= 2^{17}`**, tampered `Sigma0` round caught.

### 4.2 Patched-`@bitauth/libauth` CashVM Kernel & Input Measurements ([onchain/bench_m2_cashvm.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-m2-sha/onchain/bench_m2_cashvm.mjs))

| Measured CashVM Kernel / Input | Code / Raw B | Measured Op-Cost | Op% (Std Budget) | SHA Iters | Verification Status |
|---|---:|---:|---:|---:|---|
| **`EVAL_M2_BLAKE3_AIR`** *(25 constraints, 32 cols, `Goldilocks³`)* | `1,595 B` | **`1,268,414`** | *(inside `CODE`)* | `0` | **EXACT JS MATCH PASS** |
| **`EVAL_M2_SHA256_AIR`** *(54 constraints, 64 cols, `Goldilocks³`)* | `3,111 B` | **`3,310,055`** | *(inside `CODE`)* | `0` | **EXACT JS MATCH PASS** |
| **`SC_DEG3_STEP`** *(chunked `COLSK` + `MUL_COL17_PK`)* | `~180 B` | **`55,781` / rd** | — | `3` / rd | **EXACT JS MATCH PASS** |
| **`GKR_LAYER`** *(4-EF boundary verify + alpha/mu fold)* | `~170 B` | **`91,518` / layer** | — | `6` / layer | **EXACT JS MATCH PASS** |
| **GKR-LogUp `d=14` shard (`105` rds, direct `bchConsPatched`)** | `8,544 B` unl | **`5.85M`** | **`85.13%`** | `399` | **`bchConsPatched` + `stdBudget` PASS** |
| **GKR-LogUp `d=16` shard (`68` rds, direct `bchConsPatched`)** | `5,787 B` unl | **`3.80M`** | **`81.40%`** | `252` | **`bchConsPatched` + `stdBudget` PASS** |
| **GKR-LogUp `d=15` shard (`60` rds, direct `bchConsPatched`)** | `5,202 B` unl | **`3.35M`** | **`79.89%`** | `225` | **`bchConsPatched` + `stdBudget` PASS** |
| **3-rd WHIR `TREE-0` (`h=22, k0=5, 9q`, BLAKE3)** | `8,116 B` unl | **`4.71M`** | **`72.22%`** *(0 B pad)* | `399` *(9.8%)* | **PASS** |
| **3-rd WHIR `TREE-1` (`h=22, k1=4, 9q`, BLAKE3)** | `9,268 B` unl | **`3.68M`** | **`49.43%`** *(0 B pad)* | `417` *(9.0%)* | **PASS** |
| **3-rd WHIR `TREE-2` (`h=22, k2=3, 7q` + `FINAL_EVAL(128)`)** | `6,004 B` unl | **`3.59M`** | **`74.16%`** *(0 B pad)* | `308` *(10.2%)* | **PASS** |

*Crucial CashVM Micro-Architecture Finding:* Splitting the `9 KB` GKR sumcheck stream monolithically on every round cost `72,199` op/round due to $O(N^2)$ `OP_SPLIT` `pushedBytes`. Pre-chunking into 16-round (`1,152 B`) pushes + replacing `MULE_PK` with `COLSK` + `MUL_COL17_PK` cut `SC_DEG3_STEP` by **`-22.7%` down to `55,781` op/round** — fitting **all 105 rounds of `d = 14` GKR** inside 1 single `bchConsPatched` input at **`85.13%`** of the standard `800 op/B` budget!

### 4.3 Per-Input Breakdown of Winning `M2-BLAKE3` (`LB0 = 8`, `2.3 GB` RAM, `82,583 B` Score)
| Input | Role | Unlock B | Zero-Pad B | Measured Op-Cost | Op% (`<= 100%`) |
|---|---|---:|---:|---:|---:|
| `IN 0` | `HEAD` (`13`-rd deg-5 ZC + `13`-rd Shift + `19`-rd WHIR/Fin SC + `128`-EF `final_poly` + PoWs) | `7,844 B` | `0 B` | `5.85M` | `92.74%` |
| `IN 1` | `CODE` (shared CashVM bytecode + `EVAL_M2_BLAKE3_AIR` + `EVAL_W0`) | `8,115 B` | `0 B` | `3.22M` | `49.33%` |
| `IN 2` | `GKR-p0` (GKR-LogUp `d=14` shard 0 + deg-5 leaf SC shard 0) | `5,959 B` | `400 B` | `4.70M` | `97.99%` |
| `IN 3` | `GKR-p1` (GKR-LogUp `d=14` shard 1 + deg-5 leaf SC shard 1) | `5,959 B` | `400 B` | `4.70M` | `97.99%` |
| `IN 4–6` | `TREE-0p0/1/2` (`9q + 9q + 8q = 26q`, `h=22, k0=5`, base-field fold) | `8,116 / 8,116 / 7,300 B` | `0 B` | `4.71M / 4.71M / 4.26M` | `72.2–72.5%` |
| `IN 7–8` | `TREE-1p0/1` (`9q + 8q = 17q`, `h=22, k1=4`, ext-field fold) | `9,268 / 8,324 B` | `0 B` | `3.68M / 3.34M` | `49.4–49.9%` |
| `IN 9–10` | `TREE-2p0/1` (`7q + 7q = 14q`, `h=22, k2=3` + `FINAL_EVAL(128)`) | `6,004 / 6,004 B` | `0 B` | `3.59M / 3.59M` | `74.16%` |
| **Total** | **11 Inputs, 1 Standard BCH-2026 TX (+ `869 B` funding)** | **`81,714 B` tx** | **`800 B`** | **`46.27M` (~15 ms)** | **`97.99%` max** |

---

## 5. Concrete Strategic Recommendation for `verifier.cash`

1. **YES — `M2-BLAKE3` (`100%` hash-only, zero Poseidon2) SHOULD be the next post-quantum private-spend statement for `verifier.cash` as a dual-track "Ultra-Conservative / Zero-Algebraic-Hash" companion to `M1` (`whir-m1-d13-v2`)!**
   - **Keep `M1` (`whir-m1-d13-v2`, `35.9 KB`, `4` inputs, `~0.8 s` prove)** as the flagship low-fee daily private-spend verifier while full-round Poseidon2-Goldilocks-8 remains unbroken.
   - **Build `M2-BLAKE3` (`~78.8–82.6 KB`, `11` inputs, `~2–4 s` prove, `2.3 GB` RAM)** as the **zero-algebraic-hash insurance & flagship conservative benchmark**: if any future algebraic attack weakens Poseidon2 (following the Ethereum Foundation's Aug 2026 `leanVM` pivot toward SHA/BLAKE), BCH-2026 already has a **1-transaction, 128-bit provable, 100% hash-only (BLAKE3 + SHA-256) post-quantum private-spend verifier** ready to deploy!
2. **Choose BLAKE3 over SHA-256 (and Keccak) for `M2`:**
   - **BLAKE3 is `-12.5 KB` smaller** (`82.6 KB` vs `95.1 KB`), **`2.06×–4.12×` fewer lookups**, uses **100% unmodified standard BLAKE3** (whereas SHA-256 either requires non-standard unpadded Davies-Meyer or overflows `100 KB` at `2.3 GB` RAM under FIPS 180-4 2-block padding!), and has a **`2.6×` smaller `EVAL_AIR`** (`1.27M` vs `3.31M` op-cost).
   - **Implementation tip:** Between `M2-BLAKE3` **A2** (`82.6 KB`, `d=14` + deg-5 leaf SC) and **A1** (`83.4 KB`, textbook pure linear-leaf `d=16` GKR-LogUp), **start with A1 (`+808 B` only!)** — it eliminates the custom degree-5 leaf-eval sumcheck completely, making both the Rust prover and the Lean 4 formal verification certificate dramatically cleaner!

---

## 6. Reproducing All Measurements

```bash
# 1. Verify exact 128-bit Johnson soundness (conservative & standard) via whir_bits.py
python3 zk-verifier-bench/stark/calc/whir_bits.py --system bch-zk-verifiers/stark/research-m2-sha/calc/m2-blake3-lb8-cons.system.json --text
python3 zk-verifier-bench/stark/calc/whir_bits.py --system bch-zk-verifiers/stark/research-m2-sha/calc/m2-blake3-lb8-std.system.json --text
python3 zk-verifier-bench/stark/calc/whir_bits.py --system bch-zk-verifiers/stark/research-m2-sha/calc/m2-blake3-lb10-cons.system.json --text
python3 zk-verifier-bench/stark/calc/whir_bits.py --system bch-zk-verifiers/stark/research-m2-sha/calc/m2-sha256-lb7-cons.system.json --text

# 2. Run full 22-compression M2-BLAKE3 & M2-SHA256 AIR + LogUp reference verifiers & tamper suites
node bch-zk-verifiers/stark/research-m2-sha/ref/blake3_m2_air.mjs
node bch-zk-verifiers/stark/research-m2-sha/ref/sha256_m2_air.mjs

# 3. Run real patched-@bitauth/libauth CashVM EVAL_AIR, GKR-LogUp (bchConsPatched), & 3-rd WHIR benchmarks
node bch-zk-verifiers/stark/research-m2-sha/onchain/bench_m2_cashvm.mjs

# 4. Re-run full M2 design-space sweep (all paradigms: GKR-LogUp, 2-Phase LogUp, Zero-Lookup, BLAKE3/SHA256/Keccak)
python3 bch-zk-verifiers/stark/research-m2-sha/calc/sweep_m2.py
```
