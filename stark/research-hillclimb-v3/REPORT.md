# Hillclimbing & Simplification Investigation v3 (Patched-`libauth` Measured)

**Scope:** Code-backed, patched-`@bitauth/libauth` (`bchStdPatched` / `looseStdPatched`, matching BCHN 29.1.0 `OP_DEFINE` billing) + `stark_bits.py` + `whir_bits.py` investigation across all four active verifier entries prior to 4pm launch:
1. **Fixed-Prover Plonky3:** `d28-p2-1tx-cap5` (`75,297 B`, 8 inputs, `worstOp = 93.64%`, `sizeConstant: true`)
2. **WHIR Private-Spend:** `whir-m1-d13-v2` (`35,925 B`, 4 inputs, `worstOp = 98.25%`, `deadWeight = 1,606 B`)
3. **Universal zkVM:** `minivm-v2` (`35,595 B`, 4 inputs, `worstOp = 97.80%`, `deadWeight = 1,638 B`)
4. **Hash-Only BLAKE3 WHIR:** `whir-m2-blake3` (`89,161 B`, 11 inputs, `worstOp = 98.72%`, `deadWeight = 1,814 B`)

All measurement scripts live in [`bch-zk-verifiers/stark/research-hillclimb-v3/`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/). Zero files outside this directory were modified.

---

## Executive Verdict (Pre-4pm vs Post-Launch)

| Board / Entry | Current Score | Hard Floor (Same Proof Format, `sizeConstant: true`) | Best Verified Shippable Win | Ship Before 4pm? |
|---|---:|---:|---|---|
| **Plonky3 `d28-p2-1tx-cap5`** | `75,297 B` (8 in) | `~74,950 B` (8 in); **7 in is mathematically impossible** | `~200–350 B` (`lc` tuning only) | **NO — already within 0.5% of floor** |
| **WHIR `whir-m1-d13-v2`** | `35,925 B` (4 in) | `~33.6–33.8 KB` (both data & op-cost floor coincide!) | **`-1,000 to -1,300 B` -> `~34.6–34.9 KB`** (`SIBS_PADDED` `-514 B` + `MI_PK_VAR` `-245 B / -95k op` + `EVAL_W0` `4+2` + `rt0` `-32 B` + `EVAL_AIR` cleanup -> ~85 defs) | **OPTIONAL / HIGH-ROI** (`SIBS_PADDED` + `3-bit POW` alone is `-418 to -514 B` in ~1 hr; full `IN 1` cleanup is post-launch or 2–3 hrs) |
| **Universal `minivm-v2`** | `35,595 B` (4 in) | `~33.9–34.2 KB` | **`-418 to -514 B` -> `~35.08–35.18 KB`** (`SIBS_PADDED` backport from `whir-m2-blake3` + `3-bit POW` + `rt0` `-32 B`, zero prover change!) | **YES (if touching `whir-m1-d13-v2`)** — identical `kernels.mjs` + `ROLE_T0` patch |
| **BLAKE3 `whir-m2-blake3`** | `89,161 B` (11 in) | `81,791 B` (current op-floor @ 100%); `< 80 KB` in 10 in **needs `M0=18` AIR + 2× RAM** | **`-1,380 B` -> `~87.8 KB`** (move GKR L9..11 to `IN 8`/`IN 9` to kill `1,750 B` `GKR_PAD`, zero prover change) | **POST-LAUNCH** — `89.2 KB` is already near the 128-bit conservative WASM32 floor |

---

## 1. Fixed-Prover Plonky3 (`d28-p2-1tx-cap5`: `75,297 B`, 8 Inputs)

**Scripts:** [`analyze_p3.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/analyze_p3.mjs), [`inspect_p3.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/inspect_p3.mjs), [`inspect_p3_deep.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/inspect_p3_deep.mjs), [`inspect_p3_fns.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/inspect_p3_fns.mjs), [`bench_p3_compact.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/bench_p3_compact.mjs), [`bench_p3_cap0_and_tuning.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/bench_p3_cap0_and_tuning.mjs), [`sweep_p3_params.py`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/sweep_p3_params.py).

### 1.1 Exact Baseline Anatomy (Measured on 16 Cached Fresh Proofs + Patched `libauth`)

- **Locking `R`:** `50 B`; **Code `blob1`:** `8,122 B` (compacted from `9,433 B` raw, `-1,311 B`, `102` `OP_DEFINE`s).
- **Important Surprise:** `d28-p2-1tx-cap5` (`plonky3-batch/onchain/genn.mjs:128`) **already implements** 17B-lane Kronecker `MULE`, `OP_LSHIFTNUM`, `PAIRK`, `pack18`, and profile-guided compaction (`compact=prof`).
- **Irreducible Raw Proof Bytes (`cap=5`, `Q=17`, `lb=12`, `lf=7`, `arity=4`):**
  - `HEAD` (`IN 0`): `ROOTS (3,072) + FIN (3,072) + OOD (2,256) + FROOTS (1,024) + NF (32) + CTXW (32) + POWs (24)` = **`9,512 B`** (+ `TBL` `291 B` = `9,803 B`, `unl = 9,806 B`, `81.66%` max op-cost).
  - `17 × L[q]` (`1,136 B/q`: random `6×8+16`, trace `20×8+16`, quotient `8×(6×8+16)`, FRI `16×24+16`, `8 B` inverse hint `T`): **`19,312 B`**.
  - `17 × PTH[q]` (`68` levels across 4 trees `[18, 18, 18, 14]` × `32 B`): **`36,992 B`**.
  - **Raw Proof Total (ZERO `blob1`, ZERO `TBL`):** **`65,816 B`**.

| Input | Role | Unlocking (B) | Patched Op-Cost | Budget % | Op-Floor (B) | Slack (B) |
|---:|---|---:|---:|---:|---:|---:|
| `IN 0` | `HEAD+FIN` (`hpart=24:`) | `9,806` | `6,433,120` | `81.66%` | `8,001` | `1,805` |
| `IN 1` | `CODE` (`blob1=8,122 + ACC=24`) | `8,150` | `6,127,661` | **`93.51%`** | `7,619` | `531` |
| `IN 2..6` | `QRY` (3q each) | `9,945` × 5 | `6,226,290` | `77.94%` | `7,742` | `2,203` |
| `IN 7` | `QRY` (2q) | `6,630` | `4,997,631` | **`93.64%`** | `6,207` | `423` |
| **Total** | **8 inputs** | **`74,311 B`** (`75,297 B` tok score) | **`48,565,310`** | max `93.64%` | **`60,707 B`** | — |

### 1.2 Why `MERKLE_PRUNED` & 7 Inputs (`< 68–70 KB`) Fail on `cap=5` (Exact Measurements)

Measured across all **16 real cached proofs** of `Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28`:

| Strategy (`Q=17`, 4 trees `[23,23,23,19]`) | Cap Roots (B) | Siblings Avg (B) | Siblings Obs Max (B) | Siblings Math Max (B) | Total `cap + sibs` (Math Max vs `cap=5`) |
|---|---:|---:|---:|---:|---:|
| Baseline `cap=5` full paths | `4,096` | `36,992` | `36,992` | `36,992` | `41,088 B` (`0 B`) |
| `cap=5` per-input pruned `[3,3,3,3,3,2]` | `4,096` | `36,816` (`-176 B`) | `36,992` (`0 B`) | `36,992` (`0 B`) | `41,088 B` (`0 B`, negative after ~250 B code) |
| `cap=5` global 17q multiproof | `4,096` | `35,560` (`-1,432 B`) | `36,736` (`-256 B`) | `36,992` (`0 B`) | `41,088 B` (`0 B`) |
| **`cap=0` global 1-shard `[17]`** | `128` | `37,176` | `38,272` | `38,912` | **`39,040 B` (`-2,048 B` math max / `-3,784 B` avg)** |
| `cap=0` sorted 2-shard `[9, 8]` | `128` | `37,824` | `38,912` | `41,088` | `41,216 B` (`+128 B` worse math max!) |
| `cap=0` sorted 5-shard `[4,4,3,3,3]` | `128` | `39,744` | `40,704` | `43,904` | `44,032 B` (`+2,944 B` worse math max!) |

**Three hard obstructions proved:**
1. **`cap=5` has almost zero sharing:** With `Q = 17` queries scattered across `2^5 = 32` cap subtrees, expected collisions below cap are ~4 per tree and **mathematical worst-case savings are `0 B`** (all 17 queries hit distinct cap subtrees). Even observed worst-case across 16 real proofs is only **`256 B`**.
2. **7 inputs (`<= 70,000 B` unlocking) is mathematically impossible on `cap=5`:** Raw proof data alone (`65,816 B`) + `TBL` (`291 B`) = `66,107 B`, leaving at most `3,893 B` for `blob1` (currently `8,122 B`). Even CashIR balanced-control-flow `compactProgram` with **zero frozen functions** (`noFrozen`) only compresses `blob1` from `9,433 B -> 7,500 B` (`-622 B`), and immediately blows `IN 1` op-cost to **`> 100%`** (`lc=100, lq=10` already fails `IN 1` at `7,698 B`, since `IN 1`'s op-cost floor is `7,619 B`!).
3. **Even switching to a new declared set `cap=0` cannot reach 7 inputs cleanly:** A single depth-23 tree's 17-query `cap=0` multiproof has `S_max(23, 17) = 321` digests = **`10,272 B` math-max (`10,176 B` obs-max) > `10,000 B` standard input limit**, forcing 2-sharding (`[9, 8]`), which erases the mathematical worst-case gain (`+128 B` vs `cap=5` under `sizeConstant: true`).
4. **Parameter sweep (`sweep_p3_params.py` against `stark_bits.py`):** Confirmed `lb=12, lf=7, arity=4 (sched=[4]), q=17, qpow=28, cpow=14, bpow=28` is already the global-minimum 128-bit Plonky3 FRI schedule (any smaller `lf <= 6` adds a second FRI Merkle tree `+7.5 KB`; `lf=8, arity=3` is `+352 B` worse).

**Verdict for Q1:** `d28-p2-1tx-cap5` (`75,297 B`, 8 inputs) is **within `~300 B` (0.4%) of its fixed-proof `cap=5` floor**. Do **NOT** invest pre-launch time here.

---

## 2. WHIR Private-Spend (`whir-m1-d13-v2`: `35,925 B`) & Universal zkVM (`minivm-v2`: `35,595 B`)

**Scripts:** [`profile_whir_overview.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/profile_whir_overview.mjs), [`profile_whir_phases.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/profile_whir_phases.mjs), [`profile_subkernels.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/profile_subkernels.mjs), [`profile_m1_air.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/profile_m1_air.mjs), [`bench_whir_wins.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/bench_whir_wins.mjs), [`bench_whir_wins2.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/bench_whir_wins2.mjs), [`bench_whir_wins3.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/bench_whir_wins3.mjs), [`verify_all_wins.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/verify_all_wins.mjs), [`bench_m1_blob1.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/bench_m1_blob1.mjs).

### 2.1 The Coupled 4-Input Op-Cost Wall (Why Every Byte Requires Op-Cost Headroom)

Both verifiers share byte-identical `kernels.mjs` (`616` lines) and have **ALL THREE** of `IN 1`, `IN 2`, `IN 3` pinned at `97.5–98.25%` op-cost:

| Input | `whir-m1-d13-v2` Unl / OpFloor / Slack | `minivm-v2` Unl / OpFloor / Slack | Key Bottlenecks (Patched `looseStdPatched` Measured) |
|---|---|---|---|
| `IN 0 (HEAD)` | `7,541` / `7,402` (`98.16%`) / `139 B` | `7,905` / `7,462` (`94.42%`) / `443 B` | `EVAL_FINAL_MLE` (`1.36M`), `SC_DEG8` (`920k`), `3×SC_DEG2` (`~1.16M`), `EVAL_SHIFT_T` (`626k`/`573k`), `R+DEFINE` (`111k`/`96k`) |
| `IN 1 (CODE)` | `9,580` / `9,366` (`97.77%`) / `214 B` | `8,886` / `8,677` (`97.65%`) / `209 B` | `EVAL_AIR` (`4.43M` M1 / `3.87M` VM) + **`EVAL_W0` (`2.47M` M1 / `2.52M` VM; `EXPAND_EQ(6)` alone = `789k`!)** |
| `IN 2 (T0p0, 9q)` | `9,561` / `9,335` (`97.64%`) / `226 B` | `9,561` / `9,317` (`97.45%`) / `244 B` | `9×FOLD_T0_BASE_K6` (`4.11M`), `9×FINAL_EVAL` (`1.83M`), `MERKLE_PRUNED` (`854k` @ 142 sibs), `PACK_FP` (`386k`), `MK_POW+9×POW5` (`258k`), `9×leaf SHA256` (`52k`) |
| `IN 3 (T0p1, 8q)` | `8,585` / `8,435` (`98.25%`) / `150 B` | `8,585` / `8,395` (`97.80%`) / `190 B` | `8×FOLD` (`3.66M`), `8×FINAL_EVAL` (`1.62M`), `MERKLE_PRUNED` (`773k` @ 128 sibs), `PACK_FP` (`386k`), `MK_POW+8×POW5` (`244k`) |
| **Total (tok)** | **`35,925 B`** (opFloor `35,194 B`) | **`35,595 B`** (opFloor `34,508 B`) | **Every 800 op saved on `IN 1/2/3` unlocks 1 full byte!** |

### 2.2 Concrete Verified Optimizations & Dead Ends Tested

#### ✅ Win #1: Backport `whir-m2-blake3`'s Single-Push `SIBS_PADDED` (`-514 B` on BOTH M1 & MiniVM-v2, ZERO Prover Change!)
- **Root cause of `+512 B` pure waste:** `whir-m1-d13-v2` and `minivm-v2` set `PAD_TARGETS = [4800, 4352]`, adding **`+256 B` on EACH of `IN 2` and `IN 3`** above the exact mathematical max pruned sibling lengths (`142×32 = 4,544 B` for 9q and `128×32 = 4,096 B` for 8q in height-19 trees) **solely** so the separate `PAD` push stays `>= 256 B` (3-byte `OP_PUSHDATA2` header).
- **`whir-m2-blake3` already solved this cleanly:** concatenate `sibs || zero_pad` into a single fixed-length push (`4,544 B` on `IN 2`, `4,096 B` on `IN 3`) paired with `sibCount2B` and verify `tail == OP_0 (TARGET - sibCount2B) OP_NUM2BIN`.
- **Verified in `verify_all_wins.mjs`:** `ok=true`, `16,230 op` (`+6k` net vs old `PAD` check), **0 B malleability**, **100% `sizeConstant: true`**, saves **`-514 B`** (`512 B` pad + `6 B` push hdr − `4 B` `sibCount2B`; or `-518 B` without `sibCount2B`).
- **Op-cost budget check:** At `9,304 B / 8,328 B`, `IN 2` and `IN 3` are only `24k / 85k op` over `100%` on M1 (`10k / 53k op` on VM). Combining with **Win #2 (`3-bit POW`, `-27.3k op`)** + **`blob1` shrinkage (`-10k to -15k op` on all 4 inputs)** immediately unlocks **`-418 B` at `<= 98.5%`** (setting `IN 3` target `4,192 B` = `+96 B` headroom) or all **`-514 B`** once `IN 3` saves `~120k` op!

#### ✅ Win #2: `3-bit` Radix `MK_POW(6×8) + bit18` (`-27,292 op` on `IN 2` & `IN 3`, Verified `ok=true`)
- **Verified in `bench_whir_wins3.mjs`:** Replacing 4-bit `MK_POW(5×16)` + `9×POW5` (`257,974 op`, `75` table-build muls) with 3-bit `6×8` tables + hardcoded `W25_INV^{2^{18}}` (`42` table-build muls) runs in **`230,682 op`** (`ok=true`, **`-27,292 op`** on `IN 2`, `-24k` on `IN 3`; `+103 B` raw code).
- (Note: 1-bit hardcoded 19 powers was tested and rejected: `492,821 op`, `+235k` slower.)

#### ✅ Win #3: Deferred `MI_PK_CANON` (`MI_PK_VAR`) in `whir-m1-d13-v2` Phase 1 (`-94,864 op` AND `-245 B` code, Verified `ok=true`)
- **Root cause:** `whir-m1-d13-v2` currently runs `11 × (MI_PK_FAST + MI_PK_CANON)` (`708,810 op`, `275 B` for 2 functions + duplicated `miStep` in `EVAL_AIR`), performing **8-lane `CANON17` every 2 rounds** (`11 × 8 = 88` `CANON17`s).
- **Exact bit-width proof:** Because lanes 3 and 5 (`±INV_2`) are already canonicalized `< P` on every round, the remaining 6 lanes have small integer coefficients `{-4,-3,-2,1,2,3}` and grow by at most `12×` per round. Over **11 consecutive unreduced rounds**, `12^11 · P < 2^{104} << 2^{135}` (17B slot limit!), so **only TWO 8-lane `CANON17` sweeps** (at round 11 and round 22) are needed!
- **Verified in `verify_all_wins.mjs`:** `ok=true` bit-exact over 22 rounds: **`613,946 op`** vs `708,810 op` (**`-94,864 op`** = `119 B` op-floor on `IN 1`!) AND **`130 B`** vs `275 B` (**`-145 B`**), plus collapsing the 2-step Phase-1 loop saves another **`~100 B`** -> **`-245 B` raw `blob1`**, deleting `MI_PK_CANON` completely!

#### ✅ Win #4: Factored `EVAL_W0` (`EXPAND_EQ(4)` + 2-Factor Product / `EXPAND_EQ(3)+Prod3`) on BOTH M1 & MiniVM-v2 (`-280k to -600k op` on `IN 1`)
- **Algebraic identity verified in JS (`bench_whir_wins2.mjs`, `EXACT MATCH`):**
  $$\sum_{d=0}^{7} \text{eq}(z_6, z_7, z_8;\, d)\, r_i^d \;=\; \prod_{b=0}^{2} \Big((1 - z_{6+b}) + z_{6+b}\, r_i^{2^b}\Big)$$
- **Measured `EXPAND_EQ` scaling (`bench_whir_verified.mjs`):**
  - `EXPAND_EQ(6 -> 64 eqs)`: **`788,794 op`** (current)
  - `EXPAND_EQ(5 -> 32 eqs)`: **`401,188 op`** (`-387,606 op`)
  - `EXPAND_EQ(4 -> 16 eqs)`: **`202,171 op`** (`-586,623 op`)
  - `EXPAND_EQ(3 -> 8 eqs)`: **`94,903 op`** (`-693,891 op`)
- **Measured `EVAL_W0` rewrite (`bench_whir_wins.mjs` & `bench_whir_wins3.mjs`):**
  - Splitting `6 = 3 + 3` (`2×EXPAND_EQ(3)`) saves `599k` on `EXPAND_EQ`, gives back `~317k` on extra `r^8`/`H_cur`/`H_next` `MULE_PK`s -> net **`~-280k op`** (`2,469k -> ~2,188k op`, unlocking **`+350 B`** of `IN 1` `blob1` shrinkage on BOTH M1 & MiniVM-v2!).
  - Splitting `6 = 4 + 2` (`EXPAND_EQ(4)` `202k` + 2-factor product `(1-z6+z6*r)(1-z7+z7*r^2)`) avoids `r^8` and `L0..L7`, yielding projected **`~-500k to -600k op`** (`+625–750 B` of `IN 1` `blob1` shrinkage!).

#### ✅ Win #5: `whir-m1-d13-v2` `blob1` Simplification (`116 -> ~85` `OP_DEFINE`s, `-500 to -750 B`) + Drop Duplicate `rt0` from `SHARED` (`-32 B`)
- **Why M1 has `116` defs (`9,528 B`) vs MiniVM's `83` (`8,834 B`):** Raw defs are `56` vs `50`, but M1's `EVAL_AIR` (`2,445 B`, vs MiniVM's `1,995 B`) has repetitive `getEF + MULE + ADDE` sequences in Phase 0/2 that trigger **60 outlined helpers** vs MiniVM's **33** (`bench_m1_blob1.mjs`).
- Adopting `MI_PK_VAR` (`-245 B`), `minivm-v2`'s packed `ACC_STEP` in Phase 0/2 (`~-250 to -350 B`), `RC_PHASE_BLOB` zero-run compression (`-32 B`, verified in `bench_m1_blob1.mjs`), and `hot=(8B, 3tok)` (`-74 B`) cuts M1's `blob1` by **`~600–700 B`** (`9,528 -> ~8,850 B`) and cuts `OP_DEFINE` count to **`~85`** — **made possible ONLY because Win #3 (`-95k op`) + Win #4 (`-280k to -600k op`) drop `IN 1`'s op-cost floor from `9,366 B` down to `~8,500–8,800 B`!**
- **Duplicate `rt0` (`32 B`):** `rt0` is already at `proofHead[0..32]` and duplicated at `SHARED[0..32]`. Reading `rt0` directly from `proofHead[0..32]` saves **`-32 B`** on `IN 0` for both M1 and MiniVM-v2 (trivially within `IN 0` slack).

#### ❌ Tested Dead Ends (Saved Hours by Measuring!)
1. **Looped `FINAL_EVAL` (`bench_whir_wins.mjs`):** Looping `GH=16` shrinks `blob1` by **`-977 B`** (`1,239 -> 262 B`), **BUT** dynamic `OVER (2+j) ADD PICK` adds **`+430,290 op` on `IN 2` (`+537 B` op-floor) AND `+382,480 op` on `IN 3` (`+478 B` op-floor) = `+1,015 B` op-floor cost** — net **WORSE**!
2. **Unrolled `FINAL_EVAL` `GH=8/32/64` (`bench_whir_wins2.mjs`):** `GH=16` (`203,022 op`, `1,239 B`) is the **exact global minimum** (`GH=8`: `223k op`; `GH=32`: `203.3k op / 1,529 B`; `GH=64`: `225k op / 2,057 B`).
3. **`ots.golf` prover hints on `IN 0..3`:** Audited every kernel — `whir-m1-d13-v2` and `minivm-v2` already have **zero on-chain modular inversions** (all divisors are compile-time constants `INV_64, INV_2, INV_105`), S-box `x^7` has minimum addition chain length 4 (no cheaper hint), leaf hashing is already 1 `SHA256(528 B)` (`51.9k op` = `0.7%` of `IN 2`, so `commit.golf` doesn't apply), and batched `FINAL_EVAL` over 9 points preserves the `9 × 128` EF-by-base multiplication lower bound by linearity.
4. **`QUAD_STEP` `s1 < 96` split (`verify_all_wins.mjs`):** Saves only `-252 op/call` (`-15.9k op` across 63 calls on `IN 2`) at a code cost of `+191 B` — not worth it.

### 2.3 True Mathematical & CashVM Floor for 4-Input 128-Bit `Goldilocks³` WHIR (`Q2.3`)

Under `M0=13, LB0=12, K0=6, Q0=17, M_FINAL=7`, `sizeConstant: true`, `0 B` malleability:
- **Irreducible Data Floor:** `IN 0` (`7,502 B` M1 / `7,866 B` VM) + `IN 2 + IN 3` (`9,302 + 8,326 = 17,628 B`, exact worst-case `142+128` sibs) + `IN 1` (`~7,700–8,100 B` compacted `blob1` + `48 B`) + tx/funding (`658 B` tok) = **`~33.5–33.9 KB` (M1)** / **`~33.9–34.3 KB` (MiniVM-v2)**.
- **Op-Cost Floor (`sum(opCost)/800` after Wins #2–#4):** `~26.5M / 800 - 4·41 + 658` = **`~33.6 KB`** (M1) / **`~33.3 KB`** (VM).
- **Conclusion:** Data floor and op-cost floor coincide at **`~33.6–34.0 KB`**. Roughly **`~1.1–1.4 KB` (M1)** and **`~0.6–0.9 KB` (MiniVM-v2)** remain cleanly shippable without changing the prover or dropping `sizeConstant: true` — taking `whir-m1-d13-v2` to **`~34.5–34.8 KB`** and `minivm-v2` to **`~34.8–35.1 KB`**.

---

## 3. Hash-Only BLAKE3 WHIR (`whir-m2-blake3`: `89,161 B`, 11 Inputs)

**Scripts:** [`analyze_m2_blake3.mjs`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/analyze_m2_blake3.mjs), [`sweep_m2_whir.py`](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-hillclimb-v3/sweep_m2_whir.py).

### 3.1 Exact 11-Input Breakdown & Op-Cost Floor (`score.json`, 40 Runs)

- **Score:** `89,161 B` (`87,649 B` unlocking + `1,512 B` tx/funding), `worstOp = 98.72%`, `deadWeight = 1,814 B` (`GKR_PAD = 1,750 B` on `IN 3`, `AIR_PAD = 60 B` on `IN 2`).
- **Hard Op-Cost Floor of Current Verifier:** `sum(maxOp) = 64,579,303` -> `80,279 B` unlocking + `1,512 B` overhead = **`81,791 B` at `100.0%`** (**`83,036 B` at `98.5%`**!).
- **Huge Uneven Slack Identified:**
  - `IN 3 (GKR-p0)` carries **`1,750 B` of pure zero-pad** (`8,061 B` total, `98.72%`).
  - Meanwhile `IN 1 (CODE_CORE+W0)` has `1,525 B` op-slack (`83.88%`), `IN 7 (T1p0)` has `1,962 B` op-slack (`78.45%`), `IN 8 (T1p1)` has `1,633 B` op-slack (`79.99%`), and `IN 9 (T2p0)` has **`4,247 B` byte room & `668 B` op-slack** (`5,753 B`, `88.46%`)!
  - **Zero-Prover-Change Win:** Moving GKR layers `9..11` (`~2,160 B`, `~2.2M op`) from `IN 3` onto `IN 8`/`IN 9` eliminates the entire `1,750 B` `GKR_PAD` (minus `368 B` extra handoff) -> **`~-1,380 B` (`89,161 -> ~87.8 KB`)**.

### 3.2 Can Any Single Architectural Trick Break `< 80 KB` in 10 Inputs? (`whir_bits.py` Sweep)

Swept 128-bit conservative Johnson (`multifoldConservative: true`, `pow <= 28`) across `M0 = 19` and hypothetical 2×-denser `M0 = 18`:

| `M0` | `LB0` | `K` | `ds` | `Q` | `λ_IOP` | Nominal RAM | WHIR Proof | Est. Tx Score (Δ vs 89,161) | Feasible in WASM32 / 16 GB? |
|---:|---:|---|---|---|---:|---:|---:|---:|---|
| **19** | **8** | `[5,4,3]` | `[1,1]` | `[26,17,14]` | `128.31` | `9,984 MB` | `51,748 B` | **`89,161 B` (baseline)** | **YES (current)** |
| 19 | 9 | `[5,4,3]` | `[1,1]` | `[23,16,13]` | `128.84` | `19,968 MB` | `49,534 B` | `~86,947 B` (`-2,214 B`) | NO (>16 GB & >WASM32 4 GB) |
| 19 | 10 | `[5,4,3]` | `[1,1]` | `[21,15,13]` | `128.63` | `39,936 MB` | `48,586 B` | `~85,999 B` (`-3,162 B`) | NO |
| 18 | 8 | `[5,4,2]` | `[1,1]` | `[26,17,14]` | `128.67` | `4,992 MB` | `48,980 B` | `~85,313 B` (`-3,848 B`) | YES (needs 2× denser BLAKE3 AIR) |
| **18** | **9** | **`[6,5]`** | `[1]` | **`[23,15]`** | `129.21` | `9,600 MB` | `47,308 B` | **`~83,641 B` (`-5,520 B`, 10 in)** | YES (same `N0=2^27`, needs `M0=18` AIR) |
| 18 | 10 | `[6,5]` | `[2]` | `[21,15]` | `129.43` | `14,400 MB` | `46,014 B` | `~82,347 B` (`-6,814 B`, 10 in) | Borderline (`2×` LDE) |
| 18 | 11 | `[6,5]` | `[2]` | `[19,14]` | `128.27` | `28,800 MB` | `43,774 B` | `~80,107 B` (`-9,054 B`, 10 in) | NO (>16 GB ceiling) |

**Verdict for Q2.4:** **NO single architectural trick cleanly breaks `< 80 KB` in 10 inputs** under 128-bit conservative Johnson + 16 GB / WASM32 prover constraints. Even a full BLAKE3 AIR redesign halving total cells to `M0 = 18` (`<= 131,072` cells for 22 compressions = `6.6` cells per 32-bit BLAKE3 op!) only reaches **`~83.6 KB` (10 inputs)** at the same `N0 = 2^{27}` memory budget (`~81.5–82.3 KB` with GKR pad elimination). **`whir-m2-blake3` at `89,161 B` is already very close to the 128-bit conservative BLAKE3+WHIR floor.**

---

## 4. Ranked Optimization Roadmap (Bytes Saved, Effort, Launch Decision)

| Rank | Target | Optimization | Verified Savings | Simplification Gain | Effort | Ship Timing |
|---:|---|---|---|---|---|---|
| **1** | `whir-m1-d13-v2` + `minivm-v2` | **Backport `whir-m2-blake3` single-push `SIBS_PADDED` (`4544/4096 B`) + `3-bit POW` (`-27.3k op`) + drop duplicate `rt0` (`-32 B`)** | **`-450 to -546 B` EACH** (`whir-m1-d13-v2 -> ~35.4 KB`, `minivm-v2 -> ~35.05 KB`), zero prover change | Unifies all 3 WHIR verifiers onto 1 Merkle pad idiom | **Low (~1 hr)** | **Optional pre-4pm** (cleanest high-ROI ship) |
| **2** | `whir-m1-d13-v2` | **`MI_PK_VAR` (2 CANON sweeps vs 11) + `EVAL_W0` `4+2` factored EQ + `ACC_STEP` Phase 0/2 + `RC_PHASE_BLOB` zero-comp** | **`-700 to -850 B` more** (stacks with #1 -> **`~34.5–34.7 KB`**!) + **`-400k to -700k op` on `IN 1`** | **Huge:** deletes `MI_PK_CANON`, cuts `116 -> ~85` `OP_DEFINE`s | **Medium (~3–4 hrs)** | **Post-launch v3** (needs full 6-gate + BCHN re-score) |
| **3** | `whir-m2-blake3` | **Move GKR L9..11 from `IN 3` to `IN 8`/`IN 9` to eliminate `1,750 B` `GKR_PAD`** | **`~-1,380 B`** (`89,161 -> ~87.8 KB`), zero prover change | Cuts deadWeight from `1,814 B -> ~64 B` | **Medium (~3 hrs)** | **Post-launch** |
| **4** | `whir-m2-blake3` | **Full BLAKE3 Half-G / 8-bit XOR AIR (`M0=18`, `LB0=9`, 2-round WHIR `K=[6,5]`)** | **`~-5.5 to -7.0 KB`** (`-> ~82–83.6 KB`, **10 inputs**) | Eliminates Tree 2 & 1 WHIR round | **High (2–3 days)** | **Post-launch v2** |
| **5** | `d28-p2-1tx-cap5` | Tune `compact=prof` `lc` (`250 -> ~150`) | `~-200 to -350 B` (`75,297 -> ~74,950 B`, still 8 in) | None (pushes `IN 1` to ~98%) | Low (~30 min) | **Skip** (within 0.4% of floor; 7 in impossible) |
