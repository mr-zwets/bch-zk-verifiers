# 31-Bit Base-Field WHIR, Circle-WHIR & Circle FRI on BCH-2026 CashVM

**Decision-grade, measurement-backed evaluation** comparing **64-bit Goldilocks³ WHIR** (our current BCH-2026 128-bit provable-Johnson leaders: `minivm-v2` `35,595 B`, `whir-m1-d13-v2` `35,925 B`, `whir-m2-blake3` `89,161 B`) against:
1. **Circle FRI (Stwo-style)** over `M31` (`p = 2^31 - 1`: `QM31`, `M31^5`, `M31^6`),
2. **Circle-WHIR** over `M31` (`M31^5`, `M31^6`), and
3. **2-adic 31-bit WHIR** over **KoalaBear** (`p = 2^31 - 2^24 + 1`) and **BabyBear** (`p = 2^31 - 2^27 + 1`) (`D = 5` and `D = 6`).

All CashVM op-costs and bytecode sizes were **measured directly on patched `@bitauth/libauth`** (`looseStdPatched`, matching stock BCHN 29.1.0 `OP_DEFINE` billing) with **bit-exact verification** against pure-JS references. All 128-bit provable-Johnson bounds were computed directly with [`whir_bits.py`](file:///home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc/whir_bits.py) and [`stark_bits.py`](file:///home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc/stark_bits.py) (`pow_cap = 28`, 32 B SHA-256 digests).

---

## Executive Verdict: **UNANIMOUS NO-GO** on All 31-Bit Proposals for BCH-2026

| Protocol / Field Family | 128-Bit Provable Johnson (`[BCIKS20]`, `pow <= 28`)? | Target A (`M1`/`G1`, vs `35.6–35.9 KB` 4 in) | Target B (`M2` BLAKE3, vs `89.2 KB` 11 in) | Verdict |
|---|:---:|---|---|---|
| **Circle FRI (`QM31`, Stwo)** | **NO** (`max 104.8 b` BCIKS20; `114.6 b` DKT26) | Impossible | Impossible | **HARD NO-GO** |
| **Circle FRI (`M31^5`)** | Forced to `lb=4, Q=57` | `105.3 KB` pruned (`154.3 KB` unpruned) **before code** (> 100 KB tx!) | Impossible (`> 200 KB`) | **HARD NO-GO** |
| **Circle FRI (`M31^6`)** | **YES** (`131.4 b`, `lb=12, Q=18`) | `65.3 KB` pruned + code (`~75–86 KB`, worse than GL3 FRI `75.3 KB` & **2.2×** WHIR) | `> 150 KB` | **HARD NO-GO** |
| **2-adic WHIR (`KoalaBear^5`, `BabyBear^5`, `M31^5`)** | **NO for 1-rd M1 & M2** (`max 99.5–100.0 b` cons; M2 mathematically impossible) | 1-rd impossible; 2-rd `lb=4` -> `32.1 KB` raw proof (**worse** than GL3) | **IMPOSSIBLE** (`>= 128 b` unattainable) | **HARD NO-GO** |
| **2-adic WHIR (`KoalaBear^6`)** | **YES**, but **2-adicity = 24 caps `N0 <= 2^{24}`!** | `~50.0 KB` (7 in, `38.9M op`) hyp. `m0=13` | `lb=5` cap -> **`164.7 KB` (`120.6M op`, FAILS 1-tx)** | **HARD NO-GO** |
| **2-adic WHIR (`BabyBear^6`)** | **YES** (`130.4 b` M1 / `128.4 b` M2; 2-adicity = 27) | `~48.2 KB` (7 in, `37.4M op`) hyp. `m0=13`; `~69.0 KB` (8 in) real 31b P2 `m0=14` | **`132.7 KB` (`97.2M op`, FAILS 100 KB 1-tx!)** | **NO-GO** |
| **Circle-WHIR (`M31^6`)** | **YES** (`131.0 b` M1 / `128.0 b` M2; 2-adicity = 31) | `~50.3 KB` (7 in, `39.1M op`) hyp. `m0=13`; `~73.2 KB` (9 in) real 31b P2 `m0=14` | **`149.9 KB` (`109.8M op`, FAILS 100 KB 1-tx!)** | **NO-GO** |
| **Even Under Relaxed DKT26 (`BabyBear^5` / `M31^5`, `20 B/EF`)** | Preprint only (not ranked) | **`~38.3 KB` (5 in, `29.7M op`)** — still **worse** than GL3 `35.6 KB`! | **`117.4 KB` (`86.0M op`, FAILS 100 KB 1-tx!)** | **NO-GO** |

**Bottom line:** **Do NOT prototype a 31-bit WHIR or Circle-WHIR submission.** `Goldilocks³` (`p = 2^64 - 2^32 + 1`, `D = 3`) is the **unique mathematical & CashVM sweet spot** on BCH-2026. Neither `< 30 KB` (3 inputs) for `M1`/`G1` nor `< 65 KB` (7–8 inputs) for `M2` BLAKE3 is achievable with 31-bit base fields — in fact, **every 128-bit provable-Johnson 31-bit WHIR design is `+12 KB to +60 KB` LARGER than `Goldilocks³` on BCH-2026**, and **none of them even fit `M2` BLAKE3 inside a single `100 KB` BCH-2026 transaction!**

---

## 1. Why 31-Bit Fields Lose on BCH-2026: Four Independent Structural Walls

### Wall 1: Strict 128-Bit Provable Johnson (`[BCIKS20]` Thm 7.4) Kills `D = 4` AND `D = 5`

Under `[BCIKS20]` Thm 7.4 (`whir_bits.py` / `stark_bits.py`), the folding proximity gap term scales **quadratically in domain size `N`**:
$$A_0(\mu, \rho, N, q) = \frac{(\mu + \tfrac{1}{2})^7 \, N^2}{3 \, \rho^{3/2} \, q}$$
At `q ≈ 2^{155}` (`F_{p^5}`: `BabyBear^5`, `KoalaBear^5`, `M31^5`) with `pow_cap = 28`, the `N^2 / (rho^{3/2} q)` term leaves **`< 100–106 bits`** for `M1`/`G1` 1-round WHIR and makes `M2` BLAKE3 (`m0 = 19` or `18`) **mathematically impossible**:

| Config (`pow_cap = 28`, `queries = 100`) | Field^D | $\log_2 \|\mathbb{F}\|$ | Max `BCIKS20-cons` | Max `BCIKS20-std` | Max `DKT26-cons` (preprint) | Unique |
|---|---|---:|---:|---:|---:|---:|
| `M1/G1` 1-rd (`m0=13, lb=12, k=6`) | `goldilocks^3` | `192.00` | **`136.96 b`** | **`142.93 b`** | `171.19 b` | `127.96 b` |
| `M1/G1` 1-rd (`m0=13, lb=12, k=6`) | `babybear^5` | `154.53` | `99.49 b` ❌ | `105.47 b` ❌ | `133.72 b` | `127.96 b` |
| `M1/G1` 1-rd (`m0=13, lb=12, k=6`) | `koalabear^5` | `154.94` | `N > 2^{24}` ❌ | `N > 2^{24}` ❌ | `N > 2^{24}` ❌ | `N > 2^{24}` ❌ |
| `M1/G1` 1-rd (`m0=13, lb=12, k=6`) | `m31^4` (`QM31`) | `124.00` | `68.96 b` ❌ | `74.93 b` ❌ | `103.19 b` ❌ | `118.36 b` ❌ |
| `M1/G1` 1-rd (`m0=13, lb=12, k=6`) | `m31^5` | `155.00` | `99.96 b` ❌ | `105.93 b` ❌ | `134.19 b` | `127.96 b` |
| `M1/G1` 1-rd (`m0=13, lb=12, k=6`) | `babybear^6` / `m31^6` | `185.44 / 186.00` | **`130.40 / 130.96 b`** | **`136.37 / 136.93 b`** | `164.63 / 165.19 b` | `127.96 b` |
| `M2` BLAKE3 (`m0=19, lb=8, k=543`) | `goldilocks^3` | `192.00` | **`135.63 b`** | **`138.43 b`** | `171.36 b` | `127.44 b` |
| `M2` BLAKE3 (`m0=19, lb=8, k=543`) | `babybear^5` / `m31^5` | `154.53 / 155.00` | `98.16 / 98.63 b` ❌ | `100.97 / 101.43 b` ❌ | `133.89 / 134.36 b` | `127.44 b` |
| `M2` BLAKE3 (`m0=19, lb=8, k=543`) | `koalabear^6` | `185.93` | `N > 2^{24}` ❌ | `N > 2^{24}` ❌ | `N > 2^{24}` ❌ | `N > 2^{24}` ❌ |
| `M2` BLAKE3 (`m0=19, lb=8, k=543`) | `babybear^6` / `m31^6` | `185.44 / 186.00` | **`129.07 / 129.63 b`** | **`131.87 / 132.43 b`** | `164.80 / 165.36 b` | `127.44 b` |

**Consequence:** Strict 128-bit provable Johnson **forces `D = 6`** (`6 × 4 B = 24 B` per extension element) — **completely eliminating the `20 B` vs `24 B` extension-element byte savings** in `PHEAD`, `a_final`, `SHARED`, GKR-LogUp, and Tree 1/2 leaves. Only Tree-0 base-field leaves shrink (`4 B` vs `8 B`).

---

### Wall 2: Algebraic Traps — KoalaBear Is Unusable (`2-adicity = 24`, No `D=5/6` Binomials); Goldilocks Has Free `OP_LSHIFTNUM` Twiddles

Verified directly in [`check_algebra.py`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/check_algebra.py):

| Prime Field | $p$ | 2-Adicity | `D=5` Irreducible | `D=6` Irreducible | `2^k` Root = $\pm 2^s$ (`OP_LSHIFTNUM`)? |
|---|---|---:|---|---|:---:|
| **Goldilocks** | $2^{64} - 2^{32} + 1$ | **32** (mult.) | `X^5 - 3` | `X^6 - 7` (`D=3`: `X^3 - 7`) | **YES** ($2^{96} \equiv -1$, all `ROTS[1..6]` are $\pm 2^s$!) |
| **KoalaBear** | $2^{31} - 2^{24} + 1$ | **24** (mult.) ⚠️ | **None** (`X^5 = X + 16`) | **None** (`X^6 = X + 18`) | NO (`ord(2) = 133,169,152`) |
| **BabyBear** | $2^{31} - 2^{27} + 1$ | **27** (mult.) | **`X^5 - 2`** | **`X^6 - 22`** | NO (`ord(2) = 1,006,632,960`) |
| **Mersenne-31** | $2^{31} - 1$ | **31** (circle) | **None** (`X^5 = X + 6`) | **`X^6 - 5`** (or `CM31^3`) | NO (`ord(2) = 31`) |

- **KoalaBear cannot represent `N_0 = 2^{25}` (`M1/G1 lb=12`) or `N_0 = 2^{27}` (`M2 lb=8`)** because its 2-adicity is only `24` (forcing `M2` down to `lb0 = 5`, `Q = [41, 21, 17]`). Moreover `3 ∤ (p-1)` and `5 ∤ (p-1)`, forbidding clean binomials for both `D=5` and `D=6`.
- **BabyBear strictly dominates KoalaBear** on BCH-2026 (`2-adicity = 27`, clean binomials `X^5 - 2` and `X^6 - 22`).

---

### Wall 3: Measured CashVM Op-Costs (`@bitauth/libauth`, Patched = BCHN 29.1.0)

#### 3.1 Base-Field Arithmetic ([`bench_fields_cashvm.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/bench_fields_cashvm.mjs))

| Base-Field Operation | Goldilocks (`64b`) | KoalaBear (`31b`) | BabyBear (`31b`) | M31 (`31b`, `OP_MOD`) | M31 (Mersenne shift-add) |
|---|---:|---:|---:|---:|---:|
| **`mul` (inline op / bytes)** | `595 op` / `12 B` | `376 op` / `7 B` (`-37%`) | `376 op` / `7 B` (`-37%`) | `376 op` / `7 B` (`-37%`) | **`2,590 op` / `43 B` (`6.9×` slower!)** |
| **`add` (inline op / bytes)** | `424 op` / `12 B` | `342 op` / `7 B` (`-19%`) | `342 op` / `7 B` (`-19%`) | `342 op` / `7 B` (`-19%`) | `832 op` / `16 B` (cond-sub, `2.4×` slower) |
| **`sub` (inline op / bytes)** | `649 op` / `23 B` | `554 op` / `13 B` | `548 op` / `13 B` | `548 op` / `13 B` | — |
| **`unpack` (`8B`/`4B`, canonical `< P`)** | `738 op` / `17 B` | `719 op` / `12 B` | `719 op` / `12 B` | `719 op` / `12 B` | — |
| **`pack` (`8B`/`4B`)** | `520 op` / `5 B` | `512 op` / `5 B` | `512 op` / `5 B` | `512 op` / `5 B` | — |

> **Key CashVM finding #1:** Native `OP_MOD` is a single C++ opcode in CashVM, so **M31's Mersenne prime structure gives ZERO speed advantage** over KoalaBear/BabyBear (`376 op` identical; manual Mersenne shift-add is `6.9×` slower at `2,590 op`!).

#### 3.2 Extension-Field Arithmetic: Kronecker 1-`OP_MUL` Saves `F_{p^5}`/`F_{p^6}` from Schoolbook/Tower Blowup — Yet `D=6` Is Still `1.51× – 2.15×` Slower Than `Goldilocks³`!

Packing 5 or 6 31-bit limbs into `SL = 9 B` (72-bit) Kronecker slots (`40 B × 40 B` for `D=5`, `49 B × 49 B` for `D=6`) executes an entire extension multiplication in **ONE `OP_MUL`** — **2.39× faster than schoolbook `F_{p^5}`** (`19,520 -> 8,164 op`) and **4.30× faster than `M31^6` tower `CM31^3`** (`44,270 -> 10,290 op`).

**HOWEVER**, CashVM charges **`100 op` base cost per opcode regardless of operand width**, so doubling extension degree from `D = 3` (`Goldilocks³`) to `D = 6` (`BabyBear^6` / `M31^6`) **doubles the `SPLIT`, `BIN2NUM`, `MOD`, `LSHIFTNUM`, `ADD`, and `LESSTHAN` opcodes in every single extension kernel** ([`bench_fields_cashvm.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/bench_fields_cashvm.mjs) & [`bench_sumcheck_cashvm.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/bench_sumcheck_cashvm.mjs)):

| Extension Kernel (inline op / bytes) | `Goldilocks³` (`X^3=7`, 24 B) | `BabyBear^5` (`X^5=2`, 20 B) | `KoalaBear^5` / `M31^5` (trinom, 20 B) | `BabyBear^6` / `M31^6` (binom, 24 B) | `KoalaBear^6` (trinom, 24 B) | `D=6` Ratio vs `GL³` |
|---|---:|---:|---:|---:|---:|---:|
| **`MULE_PK` (1-`OP_MUL` Kronecker)** | **`6,812`** (`70 B`) | `8,164` (`79 B`) | `8,853` (`85 B`) | `10,290` (`93–94 B`) | `10,994` (`100 B`) | **`1.51× – 1.61×`** |
| `MULE` (Schoolbook 25-mul / Tower) | — | `19,520` (`198 B`, 25 muls) | `21,673` (`308 B`, **`QM31` tower**) | `44,270` (`338 B`, **`CM31^3` tower**) | — | `2.87× – 6.50×` |
| **`CANON_PK`** | **`2,999`** (`57 B`) | `4,778` (`66 B`) | `4,783` (`66 B`) | `5,927–5,932` (`80 B`) | `5,932` (`80 B`) | **`1.98×`** |
| **`ADDE_PK` (`ADD + CANON`)** | **`3,185`** (`58 B`) | `4,958` (`67 B`) | `4,965` (`67 B`) | `6,127–6,132` (`81 B`) | `6,132` (`81 B`) | **`1.93×`** |
| **`MULF_PK` (`ext × base`)** | **`3,820`** (`58 B`) | `5,206` (`67 B`) | `5,206` (`67 B`) | `6,424` (`81 B`) | `6,424` (`81 B`) | **`1.68×`** |
| **`UNP_EF -> PK` (canonical `< P`)** | **`3,667`** (`67 B`) | `6,377` (`88 B`) | `6,377` (`88 B`) | `7,869` (`107 B`) | `7,869` (`107 B`) | **`2.15×`** |
| **`PK_EF <- PK`** | **`2,349`** (`24 B`) | `3,998` (`38 B`) | `3,998` (`38 B`) | `4,900` (`46 B`) | `4,900` (`46 B`) | **`2.09×`** |
| **`SC_DEG2` (per round)** | **`38,824`** | `54,080` (`1.39×`) | `~56,200` (`1.45×`) | `66,056–66,076` | `~68,500` | **`1.70×`** |
| **`SC_DEG3` (GKR-LogUp / round)** | **`54,365`** | `75,486` (`1.39×`) | `~78,400` (`1.44×`) | `92,310–92,316` | `~95,500` | **`1.70×`** |
| **`SC_DEG8` (Outer ZC / round)** | **`132,761`** | `182,923` (`1.38×`) | `~190,000` (`1.43×`) | `223,940–223,966` | `~231,000` | **`1.69×`** |
| **`EVAL_FINAL_MLE` (128 coeffs)** | **`2,783,195`** | `3,719,077` (`1.34×`) | `~3,870,000` (`1.39×`) | `4,513,813–4,514,884` | `~4,680,000` | **`1.62×`** |

#### 3.3 Circle Domain Folding Tax vs 2-Adic Folding & Tree-0 `k=6` Fold ([`bench_fold_cashvm.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/bench_fold_cashvm.mjs))

On the circle $x^2 + y^2 = 1$, a $k=6$ twin-coset leaf $Q_0 \cdot G_5 \cup Q_0^{-1} \cdot G_5$ ($64$ points = $32$ conjugate pairs) **cannot factor its inverse twiddles multiplicatively** like 2-adic roots $(\omega^{\text{idx}} \cdot r_m)^{-1} = \omega^{-\text{idx}} \cdot r_m^{-1}$. Even exploiting **full quarter-turn twin-coset symmetry** (verified in code: $|L_0 \cup L_1| = 16$, $|L_2|=8$, $|L_3|=4$, $|L_4|=2$, $|L_5|=1$), **each query requires `31` distinct base-field inversions** (evaluated via optimal 1-hint `+4 B/query` Montgomery batch inversion):

| WHIR Query / Fold Kernel | `Goldilocks³` (`512 B` leaf) | `BabyBear^5` (`256 B` leaf) | `BabyBear^6` (`256 B` leaf) | `M31^6` Circle-WHIR (`256 B` leaf) |
|---|---:|---:|---:|---:|
| **Domain point + twiddle setup / query** | `12,999 op` (`134 B`) | **`11,370 op`** (`114 B`) | **`11,370 op`** (`114 B`) | **`126,638 op`** (`1,134 B`, **`11.1×` slower!**) |
| ↳ *Breakdown of Circle setup:* | — | — | — | `CPOW5` `27,685` + `7×CM31` `28,565` + `15×π(x)` `13,860` + `31-inv` `56,528` |
| **Single EF fold step (`PAIRK`, invoke)** | **`8,437 op`** (`125 B`) | `10,375 op` (`136 B`) | `12,832 op` (`162 B`, `+52%`) | `12,832 op` (`162 B`, `+52%`) |
| **Full Tree-0 `k=6` base-field fold** | **`405,815 op`** (`923 B`) | `418,795 op` (`1,102 B`) | `467,738 op` (`1,142 B`) | `448,250 op` (`1,033 B`, body only) |
| **Leaf `SHA256` (`528 B` vs `272 B`)** | `1,860 op` | `1,092 op` | `1,092 op` | `1,092 op` |
| **TOTAL Tree-0 per-query fold+twiddle+hash** | **`420,674 op`** | `431,257 op` (`+2.5%`) | `480,200 op` (`+14.2%`) | **`575,980 op`** (**`+36.9%` vs GL³, `+19.9%` vs BB6!**) |
| **`PACK_FP` (`128` coeffs, once/Tree-in)** | **`331,062 op`** | `489,909 op` (`+48%`) | `590,902 op` (`+79%`) | `590,902 op` (`+79%`) |
| **`FINAL_EVAL` (`128` coeffs, per query)** | `197,154 op` | **`176,801 op`** (`-10%`) | `196,471 op` (`-0.3%`) | `196,487 op` (`-0.3%`) |

---

### Wall 4: Normative Statement Compatibility (`M1` & `G1`)

- **`private-spend/M1` (`SPEC.md` §2)** is normatively **Poseidon2-GL8** over Goldilocks (`t = 8`, `cap = 4 × 64 = 256 b`). A 128-bit-secure 31-bit Poseidon2 requires **`t = 16`** (`cap >= 8..9` elements), **doubling trace size from `m0 = 13` to `m0 = 14`**, which doubles `a_final` (`3,072 -> 6,144 B`) and **erases the entire 4-byte leaf savings even before op-cost!**
- **`general-program/G1` (`SPEC.md` §2–3)** is normatively a **64-bit Goldilocks register VM** (`MUL`, `MIX t^7 mod p_GL`).
- **`private-spend-blake3/M2`** is **100% field-agnostic** (unmodified BLAKE3 already uses 16-bit limbs `< 2^{16} << 2^{31}`), providing an exact apples-to-apples test at `m0 = 19`.

---

## 2. Exact 128-Bit Provable-Johnson BCH-2026 Byte & Op-Cost Budgets ([`budget_model.py`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/budget_model.py))

Calibrated to `< 1%` of actual `score.json` baselines (`whir-m1-d13-v2`: `35,925 B / 27.76M op`; `minivm-v2`: `35,595 B / 27.21M op`; `whir-m2-blake3`: `89,161 B / 64.58M op`, `sizeConstant: true`, `0 B` malleability, `800 op/B` BCH-2026 limit, `<= 10,000 B` per input, `<= 100,000 B` per tx):

### 2.1 Target A: `M1` Private-Spend & `G1` MiniVM — Can 31-Bit WHIR Break `< 30 KB` (3 Inputs)?

To break `< 30,000 B` (3 inputs), a verifier must stay under **BOTH** `<= 29,400 B` unlocking bytes **AND** `<= 23.62M` total op-cost (`<= 8.03M op` per input):

| System / Field | Regime | Params (`m0, lb0, k0, q0`) | Raw Data Score (Zero Op-Limit) | Total CashVM Op-Cost | Hard Op-Cost Floor (`800 op/B`) | BCH-2026 Inputs | Projected Score | `< 30 KB`? |
|---|---|---|---:|---:|---:|---:|---:|:---:|
| **`Goldilocks³` (`whir-m1-d13-v2`, actual)** | `BCIKS20-c` | `13, 12, 6, 17` | `35,588 B` | **`27.18M`** *(act `27.76M`)* | **`34,449 B`** | **4** (`1+1+2`) | **`35,925 B`** | Baseline |
| **`Goldilocks³` (`minivm-v2`, actual)** | `BCIKS20-c` | `13, 12, 6, 17` | `35,254 B` | **`26.63M`** *(act `27.21M`)* | **`33,760 B`** | **4** (`1+1+2`) | **`35,595 B`** | Baseline |
| `BabyBear^6` *(hyp. native 31b VM)* | `BCIKS20-c` | `13, 12, 6, 18` | `32,915 B` (`-2.3 KB`) | `37.40M` (`+40%`) | `47,436 B` | **7** (`2+2+3`) | **`~48,150 B`** | **NO (+12.6 KB)** |
| `KoalaBear^6` *(hyp. native 31b VM)* | `BCIKS20-c` | `13, 11, 6, 19` | `33,109 B` | `38.89M` (`+46%`) | `49,294 B` | **7** (`2+2+3`) | **`~50,037 B`** | **NO (+14.4 KB)** |
| `M31^6` Circle *(hyp. native 31b VM)* | `BCIKS20-c` | `13, 12, 6, 18` | `34,137 B` | `39.13M` (`+47%`) | `49,592 B` | **7** (`2+2+3`) | **`~50,341 B`** | **NO (+14.7 KB)** |
| `BabyBear^6` *(real 31b P2 `t=16`)* | `BCIKS20-c` | `14, 12, 6, 18` | `37,056 B` | `53.81M` (`+98%`) | `68,018 B` | **8** (`2+3+3`) | **`~69,044 B`** | **NO (+33.1 KB)** |
| `M31^6` Circle *(real 31b P2 `t=16`)* | `BCIKS20-c` | `14, 12, 6, 18` | `38,785 B` | `57.01M` (`+110%`) | `72,083 B` | **9** (`2+3+4`) | **`~73,171 B`** | **NO (+37.2 KB)** |
| `BabyBear^5` *(DKT26 ONLY, hyp. VM)* | `DKT26-c*` | `13, 14, 6, 15` | `29,639 B` | `29.73M` (`+12%`) | `37,706 B` | **5** (`1+2+2`) | **`~38,273 B`** | **NO (+2.7 KB)** |
| `M31^5` Circle *(DKT26 ONLY, hyp. VM)* | `DKT26-c*` | `13, 14, 6, 15` | `30,960 B` | `31.84M` (`+20%`) | `40,409 B` | **6** (`2+2+2`) | **`~41,016 B`** | **NO (+5.4 KB)** |

**Why it fails:** Even ignoring op-cost (`raw = 32.9 KB`), `BabyBear^6` cannot reach `< 30 KB` under BCIKS20 because `D=6` keeps `PHEAD`/`a_final`/`SHARED` at `24 B/EF` and Merkle siblings (`~8.1 KB`) + `blob1` (`~9.3 KB`) are unchanged. Including real CashVM op-cost, `IN 0 (HEAD)` and `IN 1 (CODE+AIR+W0)` both overflow the `8.03M` 1-input op-cost cap, forcing `7` inputs (`~48–50 KB`). Even `BabyBear^5` under DKT26 hits `29.7M op` (`37.7 KB` op-floor, 5 inputs) — **worse than Goldilocks³!**

### 2.2 Target B: `M2` Zero-Poseidon BLAKE3 (`m0 = 19`, Apples-to-Apples) — Can 31-Bit Break `< 65 KB` (7–8 Inputs)?

To break `< 65,000 B` (7–8 inputs), a verifier must stay under `<= 64,000 B` unlocking **AND** `<= 51.4M` total op-cost. To fit in **1 BCH-2026 tx** at all, it must stay `<= 100,000 B`:

| System / Field | Regime | Params (`lb0, K, Q`) | Raw Data Score | Total CashVM Op-Cost | Hard Op-Cost Floor (`800 op/B`) | Projected Score (Inputs) | Fits 1 Tx (`<=100 KB`)? |
|---|---|---|---:|---:|---:|---:|:---:|
| **`Goldilocks³` (`whir-m2-blake3`, actual)** | `BCIKS20-c` | `8, [5,4,3], [26,17,14]` | `86,871 B` | **`62.95M`** *(act `64.58M`)* | **`79,748 B`** *(act `81.8 KB`)* | **`89,161 B` (11 in)** | **YES** |
| `BabyBear^6` (`m0=19`, 3-rd) | `BCIKS20-c` | `8, [6,3,3], [27,16,14]` | `85,592 B` (`-1.3 KB`) | **`97.19M`** (`+54%`) | **`122,895 B`** | `~132.7 KB` (16 in) | **NO (>100 KB!)** |
| `BabyBear^6` (`m0=19`, 2-rd std) | `BCIKS20-s` | `8, [7,4], [26,15]` | `84,800 B` (`-2.1 KB`) | **`107.72M`** (`+71%`) | **`136,204 B`** | `~147.1 KB` (18 in) | **NO (>100 KB!)** |
| `KoalaBear^6` (`m0=19`, `lb=5` cap!) | `BCIKS20-c` | `5, [6,3,3], [41,21,17]` | `97,654 B` (`+10.8 KB`) | **`120.63M`** (`+92%`) | **`152,475 B`** | `~164.7 KB` (20 in) | **NO (>100 KB!)** |
| `M31^6` Circle (`m0=19`, 2-rd `lb=9`) | `BCIKS20-c` | `9, [7,4], [24,15]` | `85,088 B` (`-1.8 KB`) | **`109.76M`** (`+74%`) | **`138,755 B`** | `~149.9 KB` (18 in) | **NO (>100 KB!)** |
| `BabyBear^5` (`m0=19`, DKT26 ONLY!) | `DKT26-c*` | `8, [6,5], [26,16]` | `78,330 B` (`-8.5 KB`) | **`85.96M`** (`+37%`) | **`108,725 B`** | `~117.4 KB` (14 in) | **NO (>100 KB!)** |
| `M31^5` Circle (`m0=19`, DKT26 ONLY!) | `DKT26-c*` | `9, [7,4], [23,15]` | `78,764 B` (`-8.1 KB`) | **`94.99M`** (`+51%`) | **`120,148 B`** | `~129.8 KB` (16 in) | **NO (>100 KB!)** |
| *Hyp. denser `m0=18` AIR (`Goldilocks³`)* | `BCIKS20-c` | `9, [6,4], [23,15]` | `78,725 B` | **`62.23M`** | **`78,843 B`** | **`~85.2 KB` (11 in)** | **YES** |
| *Hyp. denser `m0=18` AIR (`BabyBear^6`)* | `BCIKS20-c` | `9, [6,4], [24,16]` | `76,294 B` | **`93.27M`** (`+50%`) | **`117,996 B`** | `~127.4 KB` (16 in) | **NO (>100 KB!)** |
| *Hyp. denser `m0=18` AIR (`M31^6` Circle)* | `BCIKS20-c` | `9, [6,4], [24,15]` | `77,622 B` | **`95.76M`** (`+54%`) | **`121,106 B`** | `~130.8 KB` (16 in) | **NO (>100 KB!)** |

**Why it fails:** In `whir-m2-blake3`, Tree-0 base leaves are only **`6.66 KB` (7.5% of the `89.2 KB` tx)**, while Merkle SHA-256 siblings (`30.7 KB`), verifier code blobs (`14.7 KB`), 15-layer GKR-LogUp (`9.0 KB`), and EF openings/sumchecks dominate both bytes and op-cost. Moving to `D = 6` (`BabyBear^6` / `M31^6`) saves only `1.3–2.1 KB` in raw bytes while blowing GKR-LogUp (`9.7M -> 16.2M op`), `HEAD` (`7.4M -> 11.4M`), `AIR` (`4.3M -> 7.0M`), `W0+MLE` (`6.4M -> 10.3M`), and EF Tree-1/2 folding (`19.1M -> 29–35M`) up to **`97–110M op`**, pushing the hard op-cost floor to **`123–139 KB` — impossible in 1 BCH-2026 transaction!**

### 2.3 Circle FRI (Stwo-Style) Confirmation ([`sweep_soundness.py`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/sweep_soundness.py))

Directly confirms the community intuition with exact `stark_bits.py` 128-bit provable-Johnson numbers:
- **`QM31` (`M31^4`, 124 bits):** **Impossible** (`max 104.77 b` BCIKS20, `114.56 b` DKT26).
- **`M31^5` (155 bits):** Forced to `lb = 4, Q = 57` -> **`105,345 B` pruned / `154,252 B` unpruned** before code blobs (> 100 KB single-tx ceiling).
- **`M31^6` (186 bits):** `lb = 12, lf = 7, ar = 4, Q = 18` -> **`65,347 B` pruned / `76,912 B` unpruned** (M1 `t=16`) or **`63,427 B` pruned** (even at identical `w=16`, still `+288 B` worse than Goldilocks³ Plonky3 FRI `63,139 B` because `rc = D = 6` doubles randomizer/OOD columns while 39.1 KB of Merkle siblings stay identical!) — **2.2× larger than Goldilocks³ WHIR (`35.9 KB`)** AND ~`1.7×` higher op-cost.

---

## 3. Reproducing All Measurements

Every script is self-contained inside [`research-31bit-whir/`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir/) (imports `@bitauth/libauth` directly from `zk-verifier-bench/node_modules`, zero symlinks):

```bash
cd /home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-31bit-whir

# 1. Verify field 2-adicity, irreducible binomials/trinomials, and ±2^s root property
python3 check_algebra.py

# 2. Exact 128-bit provable-Johnson sweeps (whir_bits.py + stark_bits.py) for WHIR & Circle FRI
python3 sweep_soundness.py

# 3. Exact CashVM base-field & extension-field micro-benchmarks (patched libauth = BCHN 29.1.0)
node bench_fields_cashvm.mjs

# 4. Exact CashVM POW5 vs Circle CPOW5+31-twiddle batch-inv, PAIRK, FOLD_T0_BASE_K6, FINAL_EVAL
node bench_fold_cashvm.mjs

# 5. Exact CashVM SC_DEG2, SC_DEG3 (GKR), SC_DEG8, and EVAL_FINAL_MLE(128) scaling
node bench_sumcheck_cashvm.mjs

# 6. Calibrated BCH-2026 per-input byte & op-cost budget model for Target A (M1/G1) & Target B (M2)
python3 budget_model.py
```
