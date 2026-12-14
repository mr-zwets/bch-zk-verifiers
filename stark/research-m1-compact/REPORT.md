# Track 2A: Clean-Sheet Compressed `M1` Arithmetization (`M0 = 16 → 13`)

**Status:** Complete — parameter sweep, CashVM op-cost feasibility, and working standalone zero-dependency Rust prover & independent verifier implemented and measured on real `public/00` (`T0` note `318`).  
**Directory:** `bch-zk-verifiers/stark/research-m1-compact/` (strictly isolated; zero edits to `whir-m1/` or `zk-verifier-bench/`).

---

## 1. Executive Summary & Headline Results

Compressing the `private-spend/M1` Poseidon2-Goldilocks-8 AIR from **`M0 = 16`** (`65,536` MLE cells) down to **`M0 = 13`** (`8,192` MLE cells — **8× smaller**) unlocks a structural phase transition in Stacked-MLE WHIR:

> **At `M0 = 13` (`k0 = 6`, `m_final = 7`), WHIR collapses from 2 rounds (2 Merkle trees) into a 1-Round WHIR protocol with a single base-field Merkle tree (`Tree 0` ONLY) — completely eliminating `Tree 1`, OOD sampling, `gamma1` combination, `EQ_POW11`, and `FOLD_T1`.**

Measured end-to-end on real `public/00` (`T0` note `318`, `CTX = 4af56fe4...63616a`) with **100% exact M1 equivalence**, **3,072/3,072 single-cell mutation completeness**, **full `B1`–`B3` Zero-Knowledge**, and **$\ge 128$-bit Johnson soundness in both standard and conservative `whir_bits.py` regimes**:

| Metric | `whir-m1-v2` (measured baseline) | **`D13-d7-3ph` `FAST_LB11_Q19`** | **`D13-d7-3ph` `FAST_LB12_Q18`** | **`D13-d7-3ph` `PROD_LB12_Q17`** | Delta (`PROD` vs `v2`) |
|---|---:|---:|---:|---:|---:|
| **Committed MLE (`M0`)** | `16` (`65,536` cells) | `13` (`8,192` cells) | `13` (`8,192` cells) | **`13` (`8,192` cells)** | **8× smaller** |
| **Trace Geometry (`rows × cols`)** | `(1024+1024) × 16` | `(96+32) × 32` | `(96+32) × 32` | **`(96+32) × 32`** | **3+1 phases, integrated B2** |
| **WHIR Rounds / Trees** | `2` (`Tree 0` + `Tree 1`) | `1` (`Tree 0` only) | `1` (`Tree 0` only) | **`1` (`Tree 0` only)** | **Tree 1 eliminated** |
| **WHIR Params (`LB0, K0, Q0, PoW`)** | `lb10, k(5,4), q(21,15), (22/23, 26/26)` | `lb11, k6, q19, (24, 26)` | `lb12, k6, q18, (25, 25)` | **`lb12, k6, q17, (27, 28)`** | **7 PoW sites vs 11** |
| **Johnson $\lambda_{\text{IOP}}$ (`std` / `cons`)** | `128.94` / `128.11` bits | `129.38` / `128.84*` bits | `131.92` / `129.94` bits | **`129.00` / `128.26` bits** | **$\ge 128$ bits in both** |
| **Zero Knowledge (`B1`–`B3`)** | Full ZK | Full ZK | Full ZK | **Full ZK (`whir_bits` OK)** | **100% parity** |
| **Measured Raw Proof (`public/00`)** | `36,452 B` (`35.60 KiB`) | `24,738 B` (`24.16 KiB`) | `24,114 B` (`23.55 KiB`) | **`23,458 B` (`22.91 KiB`)** | **`-12,994 B` (`-35.6%`)** |
| **Measured Prove Time (native)** | `30.93 s` (`2.78 s` pow8) | **`2.48 s`** | **`5.51 s`** (`0.24 s` pow8) | **`15.42 s`** | **2.0×–5.6× faster** |
| **Measured Verify Time (Rust)** | `0.40–0.45 ms` | `0.25 ms` | `0.24 ms` | **`0.23 ms`** | **1.8× faster** |
| **Measured Prover Peak RSS** | `268.9 MB` | `< 53 MB` | `52.7 MB` | **`52.7 MB`** | **5.1× less RAM** |
| **Calibrated BCH-2026 Score** | `52,311 B` (6 in, const-pad) | `~40,593 B` (5 in) | `~39,743 B` (5 in) | **`~38,777 B` (5 in)** | **`-13.5 KB` (`-25.9%`)** |

*\*`FAST_LB11_Q19` reaches `128.84` bits conservative at `PoW=(26, 26)`.*

**Verdict:** Exceeds the `>= 5 KB` threshold by **2.7×** (`-13.5 KB` estimated BCH-2026 score, `-13.0 KB` measured raw proof), fits cleanly inside all BCH-2026 per-input unlocking (`<= 10,000 B`) and CashVM op-cost limits across **5 inputs**, and cuts prover time and peak RSS dramatically.

---

## 2. Algebraic Lower-Bound Analysis of `M1`

The `private-spend/M1` relation (`AIR-SPEC.md` §2–§3) consists of **32 Poseidon2-Goldilocks width-8 permutations**:
- Slot `0`: `NF = T(P(nk || IV_NF))`
- Slot `1`: `leaf = T(P(NF || r))`
- Slots `2..31`: 30 Merkle levels `node_i = T(P(swap_{b_i}(node_{i-1}, S_i)))`, ending at `ROOT = node_30`.

Each Poseidon2-Goldilocks-8 permutation contains:
- Initial linear layer $M_E$ (0 S-boxes)
- 4 initial full rounds: $4 \times 8 = 32$ S-boxes ($x \mapsto x^7$)
- 22 partial rounds: $22 \times 1 = 22$ S-boxes (lane 0 only; lanes `1..7` remain affine!)
- 4 final full rounds: $4 \times 8 = 32$ S-boxes
- **Total: 86 S-boxes per permutation** ($32 \times 86 = 2{,}752$ S-boxes total).

Why `whir-m1-v2` needed `M0 = 16` (`65,536` cells):
1. **32 rows per permutation** (one round per row, wasting 15 of 16 columns on all 22 partial rounds) $\implies 1{,}024 \times 16 = 16{,}384$ raw cells ($2^{14}$).
2. **Separate `B2` row-blinding doubling** (because all 1,024 rows were occupied) $\implies 2^{15}$.
3. **LSB witness/randomizer selector `X_0` (`B1`+`B3`)** $\implies 2^{16}$ (`M0 = 16`).

### Information-Theoretic Compression Bounds
- **Degree-3/4 (`u = x^3` cube registers):** Each S-box needs 2 cells (`x` and `u`), requiring $\ge 32 \times 172 = 5{,}504$ raw cells $\implies$ minimum power-of-2 witness+`B2` grid is $2^{13} = 8{,}192$ cells $\implies$ **`M0 = 14`** minimum (achieved by `D14-d4`: 15 witness phases + 1 blinding phase = 512 rows $\times$ 16 cols).
- **Degree-7 (direct $x \mapsto x^7$ S-boxes):** Each S-box needs 1 input cell (`86` S-boxes + `1` bit = `87` cells/perm minimum, $\ge 2{,}784$ cells total). This fits inside $2^{12} = 4{,}096$ cells **WITH 1,024 cells left over for `B2` row-blinding** — yielding **`M0 = 13`** (`8,192` total stacked MLE cells including `X_0`)!

---

## 3. Winning Architecture: `D13-d7-3ph` (`M0 = 13`, 3+1 Phases $\times$ 32 Slots $\times$ 32 Cols)

### 3.1 Trace Layout (`128 rows × 32 cols = 4,096 cells = 2^{12}`)
Index rows as `row = (phase << 5) | slot` (`x_0..x_4 = slot ∈ 0..31`, `x_5..x_6 = phase ∈ 0..3`):

| Phase `(x_5, x_6)` | Rows | Active Columns (`0..31`) | Rounds Computed | Transition `T(row)` |
|---|---:|---|---|---|
| **Phase 0** `(0,0)` | `0..31` | `s_in[0..7]`, `f1[0..7]`, `f2[0..7]`, `prev_out[0..3]`, `bit`, `0,0,0` | Initial `M_E` + full rounds 0, 1, 2 (outputs `f3 = s_in'`) + chaining & boundary pins | `(slot, 1)` |
| **Phase 1** `(1,0)` | `32..63` | `f3[0..7]`, `z_int[0..21]`, `0,0` | Initial full round 3 **fused directly into all 22 partial rounds** (eliminating `p0[1..7]`!) | `(slot, 2)` |
| **Phase 2** `(0,1)` | `64..95` | `pf0[0..7]`, `pf1[0..7]`, `pf2[0..7]`, `pf3[0..7]` | All 4 final full rounds (outputs `prev_out'[0..3]`) | `((slot+1)%32, 0)` |
| **Phase 3** `(1,1)` | `96..127` | **32 uniform random Goldilocks rows across all 32 cols** | **`B2` row-blinding** (gated to `0` by `sel0/sel1/sel2`) | `((slot+1)%32, 3)` |

Key algebraic tricks that make `D13-d7-3ph` tight and cheap in CashVM:
1. **Fused Full-Round-3 + 22 Partial Rounds (Phase 1):** Rather than storing the 8-lane state entering partial round 0, Phase 1 computes `st = M_E · (f3 + RC_INIT[3])^7` (degree 7), constrains `z_int[r] = st[0]` for `r = 0..21`, and updates `st ← M_I · ((z_int[r] + RC_INT[r])^7, st[1..7])` linearly — staying **strictly degree 7** while saving 7 columns (`p0[1..7]`).
2. **Wrap-Around `ROOT` Trick:** Phase 2 of slot `31` wraps via `T(31, 2) = (0, 0)` into `prev_out[0..3]` of Phase 0 of slot `0`. Thus Phase 2's output constraint `prev_out' - T(M_E·(pf3+rc)^7) = 0` is unconditional (degree 7, no `is_last_slot` multiplier!), while Phase 0 pins `is_slot0 * (prev_out - ROOT) = 0` and `is_slot1 * (prev_out - NF) = 0` at **degree 2**.
3. **Exact Degree-8 Zerocheck in All 7 Variables:** Using `eq_5(tau, x_0..4)` (independent of `x_5, x_6`) multiplied by `sel0·AIR_0 + α^{32}sel1·AIR_1 + α^{60}sel2·AIR_2` ensures:
   - In `x_0..x_4`: `deg(eq_5) + deg(AIR) = 1 + 7 = 8`.
   - In `x_5, x_6`: `deg(sel_p) + deg(AIR) = 1 + 7 = 8`.
   - Every Zerocheck round sends 8 EFs (`192 B`/round, `7 × 192 = 1,344 B` total — **15% smaller** than `whir-m1-v2`'s 11-round deg-5 Zerocheck!).
4. **40-S-Box Collapsed `EVAL_AIR`:** Interpolating round constants across phases (`rc_c(x_5, x_6) = sel0·RC0_c + sel1·RC1_c + sel2·RC2_c`, multilinear of degree 1 in `x_5, x_6`) collapses the 86 permutation S-boxes into **32 shared S-boxes + 8 Phase-0 initial S-boxes = 40 S-boxes** (`160` EF muls — **fewer than `whir-m1-v2`'s ~180 EF muls**!). Storing `M_E·s_in` on Phase 0 would reduce this further to 32 S-boxes (`128` EF muls).
5. **109 Constraints, 3,072/3,072 Single-Cell Mutation Completeness:** Verified exhaustively in Rust (`m1_compact::self_test`): mutating any single cell of all `96 × 32 = 3,072` witness cells breaks at least one constraint.

### 3.2 Full `B1`–`B3` Zero-Knowledge Verification
- **`B1` (Blinded `a_final[0..128]`):** `X_0` (bit 0, LSB) selects witness+`B2` (`X_0 = 0`, 4,096 cells) vs randomizer+Libra (`X_0 = 1`, 4,096 cells), folded at WHIR R0 step 0. All `57 + 15 = 72` Libra EF coefficients occupy 3 positions (`X_1..X_5 ∈ {0,1,2}`) inside `72` of the `128` R0 fold blocks (`blk = X_6..X_12`), leaving **$\ge 29$ untouched independent uniform random base elements** in every single one of the `128` coefficients of `a_final[0..128]` (nearly 10× the 3 needed for surjectivity onto $\mathbb{F}_{p^3}$).
- **`B2` (Blinded Outer Evals `col_eval[0..32]`, `next_eval[0..12]`, `sigma_shift`):** Phase 3 (`(x_5, x_6) = (1, 1)`) supplies 32 uniform random rows per column. Because `T(k, 3) = ((k+1)%32, 3)` is a non-identity cyclic shift on Phase 3, `col_eval` and `next_eval` receive linearly independent blinding combinations for every column.
- **`B3` (WHIR Sumcheck & Merkle Hiding):** `4,096 - 216 = 3,880` untouched base randomizers on `X_0 = 1` mask WHIR R0 & Final sumchecks; 16-byte salts blind every Tree 0 leaf; `whir_bits.py` `hiding_budget_ok` passes cleanly (`mask_dof = 4,096 >= 2*(17*64 + 128 + 64) = 2,560`, 1.6× margin).
- **Empirical Rust ZK Regression Test:** Verified `0/44` outer evaluations and `0/128` `a_final` coefficients match across independent seeds for the same note.

---

## 4. Systematic Parameter Sweep (`M0 = 16 → 13`, `whir_bits.py` + Calibrated CashVM)

Calibration check against measured `whir-m1-v2` (`score.json` worst run `public/03 = 52,311 B`):
- Our BCH-2026 model (`analyze_top.py`, enforcing constant-size checked zero-pad, `<= 9,950 B` unlock/input, `<= 97%` BCHN patched op-cost including `~110 B`-scaled `OP_DEFINE` overhead) predicts `whir-m1-v2` at **`52,747 B`** (`+0.8%` conservative error, matching every input's size and op-cost within ~1%).

### Best Feasible Configurations per Architecture (All Meet `>= 128`-bit Johnson Soundness & Full ZK)

| Architecture | `M0` | WHIR Config | `q` | Raw Proof | `FP` | In | `HEAD` | `CODE` | Est. Score (const-pad) | $\lambda_{\text{IOP}}$ (std / cons) | Est. RAM |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`whir-m1-v2` (actual)** | `16` | `2r lb10 k54 s1` | `21×15` | `36,452 B` | `3,072 B` | `6` | `7,944 B` | `9,987 B` | **`52,311 B`** | `128.94 / 128.11` | `269 MB` (meas.) |
| `V2-M0=16` (max PoW) | `16` | `2r lb12 k54 s1` | `17×13` | `33,945 B` | `3,072 B` | `6` | `7,940 B` | `9,987 B` | `~49,789 B` | `128.31 / <128` | `~19.9 GB` |
| `D15-d4` (`8r/perm`) | `15` | `2r lb12 k53 s1` | `18×13` | `31,618 B` | `3,072 B` | `6` | `~7,800 B` | `~9,900 B` | `~47,490 B` | `130.9 / 129.59` | `~10.4 GB` |
| `D14-d4` (`15+1 ph, d4`) | `14` | `2r lb11 k43 s1` | `19×15` | `29,488 B` | `1,536 B` | `6` | `7,391 B` | `9,714 B` | `~44,629 B` | `131.38 / —` | `~2.7 GB` |
| `D14-d4` (`15+1 ph, d4`) | `14` | `2r lb12 k52 s1` | `17×13` | `28,665 B` | `1,536 B` | `5` | `7,371 B` | `9,714 B` | **`~42,729 B`** | `128.91 / 128.28` | `~5.6 GB` |
| `D13-d7-3ph` (`2r`) | `13` | `2r lb12 k52 s1` | `17×13` | `26,769 B` | `1,536 B` | `5` | `7,742 B` | `9,576 B` | `~42,002 B` | `129.07 / 128.51` | `~2.8 GB` |
| **`D13-d7-3ph` (`1r fast`)** | **`13`** | **`1r lb11 k6`** | **`19`** | **`24,565 B`** | **`3,072 B`** | **`5`** | **`7,640 B`** | **`9,041 B`** | **`~40,593 B`** | **`129.38 / 128.84`** | **`< 53 MB` (meas.)** |
| **`D13-d7-3ph` (`1r fast`)** | **`13`** | **`1r lb12 k6`** | **`18`** | **`24,247 B`** | **`3,072 B`** | **`5`** | **`7,635 B`** | **`9,041 B`** | **`~39,743 B`** | **`131.92 / 129.94`** | **`52.7 MB` (meas.)** |
| **`D13-d7-3ph` (`1r prod`)** | **`13`** | **`1r lb12 k6`** | **`17`** | **`23,318 B`** | **`3,072 B`** | **`5`** | **`7,630 B`** | **`9,041 B`** | **`~38,777 B`** | **`129.00 / 128.26`** | **`52.7 MB` (meas.)** |
| **`D13-d7-3ph` (`1r cap3`)** | **`13`** | **`1r lb12 k6 c3`** | **`17`** | **`23,516 B`** | **`3,072 B`** | **`5`** | **`7,854 B`** | **`9,041 B`** | **`~38,686 B`** | **`129.00 / 128.26`** | **`52.7 MB` (meas.)** |

### Critical CashVM Design Finding: Why `k0 = 6 (m_final = 7)` Beats `k0 = 5 (m_final = 8)`
In raw proof bytes alone, `D13-d7-3ph` with `k0 = 5, m_final = 8` (`FINAL_LEN = 256` EFs = `6,144 B`) is `744 B` smaller (`22,574 B` raw). However, under BCH-2026 CashVM rules (`<= 10,000 B` unlock/input, `op-cost <= (41+unlock)*800`):
- `a_final = 6,144 B` pushes `HEAD` to `~10,700 B` (`> 10,000 B` limit!) and doubles `EVAL_FINAL_MLE` to `~3.80M` op-cost, pushing `IN 1 (CODE)` to `~8.97M` (`> 8.03M` max possible budget of a `10,000 B` input!).
- Choosing **`k0 = 6, m_final = 7`** keeps `a_final = 3,072 B` (identical to `whir-m1-v2`!), giving comfortable CashVM headroom on every single input:
  - **In 0 (`HEAD`)**: `~7,630 B` unlock, `~5.8M` op-cost (`< 95%`) — carries `NF`, `PHEAD`, `PTAIL` (`a_final` + 7-rd final SC + query PoW), `SHARED`; verifies `CTX`, 7-rd deg-8 Zerocheck, 7-rd deg-2 Shift SC, 6-rd R0 SC + 7-rd final SC, 7 PoWs, `SQZ_Q_VERIFY(17)`, and terminal equation.
  - **In 1 (`CODE`)**: `~9,041 B` unlock (`~8,100 B` single compacted blob without Tree 1 kernels + `AUX72` + small pad), `~7.02M` op-cost (`97%`) — verifies `EVAL_FINAL_MLE(128)` (`1.90M`) + `EVAL_AIR` (40 S-boxes, `~2.38M`) + `EVAL_W0` (`M0 = 13`, `~1.85M`) + `OP_DEFINE` (`~0.89M`).
  - **In 2–4 (`TREE-0p0/1/2`, 6q + 6q + 5q)**: `7,397 B / 7,397 B / 6,436 B` unlocks (all `<= 97%` op-cost, with constant-size checked zero-pad, `0` malleable bytes!) — pruned SHA-256 Merkle (`h = 19`) + 64-elem base-field fold + `FINAL_EVAL(128)`.

---

## 5. Standalone Rust Prover & Independent Verifier Measurements (`public/00`)

Implemented in zero-dependency pure Rust (`prover/src/*.rs`, WASM32-ready):
- `m1_compact.rs`: exact `T0`/`T1` trees, `128 × 32` 3+1-phase trace builder, 109-constraint 40-S-box `eval_air_compact`, exact `T` shift bijection MLE, and full `3,072 / 3,072` single-cell mutation completeness test.
- `whir_compact.rs`: full-ZK (`B1`–`B3`) 1-round WHIR prover & independent verifier, degree-8 Newton interpolation, `k0 = 6` base-field folding, `B1`/`B2`/`B3` ZK regression tests, and 16-case tamper suite.

### Measured Benchmarks on Real `public/00` (`T0` note `318`, `zk_seed = 146965675547963`)

```text
TEST_LB12_Q17 (pow8)   | proof= 23362 B (22.81 KiB) | outer=2888 B | meta=680 B | fp=3072 B | t0= 16722 B (u0=17, sib0=242) | prove=   239.8 ms | verify=0.237 ms (min 0.233 ms)
FAST_LB11_Q19 (24/26)  | proof= 24738 B (24.16 KiB) | outer=2888 B | meta=680 B | fp=3072 B | t0= 18098 B (u0=19, sib0=252) | prove=  2479.4 ms | verify=0.258 ms (min 0.248 ms)
FAST_LB12_Q18 (25/25)  | proof= 24114 B (23.55 KiB) | outer=2888 B | meta=680 B | fp=3072 B | t0= 17474 B (u0=18, sib0=249) | prove=  5512.0 ms | verify=0.245 ms (min 0.239 ms)
PROD_LB12_Q17 (27/28)  | proof= 23458 B (22.91 KiB) | outer=2888 B | meta=680 B | fp=3072 B | t0= 16818 B (u0=17, sib0=245) | prove= 15423.6 ms | verify=0.239 ms (min 0.233 ms)
Peak RSS (RUSAGE_CHILDREN): 52.7 MB
```

### Exact Measured Byte Breakdown (`PROD_LB12_Q17`, `23,458 B`)
- **Outer (`2,888 B`):** `rt0 (32) + h_zc (24) + 7 × 8-EF deg-8 ZC (1,344) + 45 outer evals (1,080) + h_sh (24) + 7 × 2-EF deg-2 SH (336) + sigma_shift & v_g_sh (48)`
- **WHIR Meta (`680 B`):** `6 × (48 + 8) R0 SC & PoW (336) + 7 × 48 Final SC (336) + Query PoW (8)`
- **Final Polynomial (`3,072 B`):** `128 × 24 B` monomial coefficients (`m_final = 7`, all 128 blinded by $\ge 29$ disjoint randomizers)
- **Tree 0 Opening (`16,818 B`):** `17 × (512 B leaf + 16 B salt) = 8,976 B + 2 B count + 245 × 32 B pruned siblings = 7,840 B`

---

## 6. Reproduction & Recommended Next Steps

```bash
# 1. Run parameter sweep & CashVM feasibility models (read-only import of whir_bits.py)
python3 bch-zk-verifiers/stark/research-m1-compact/analyze_top.py

# 2. Compile zero-dependency Rust prover & verifier (~1.5 s)
rustc --edition 2021 -O bch-zk-verifiers/stark/research-m1-compact/prover/src/main.rs -o /tmp/whir-m1-compact

# 3. Run full self-test (T0/T1 roots, 3072/3072 mutation check, B1/B2/B3 ZK, 16/16 tampers)
/tmp/whir-m1-compact self-test

# 4. Benchmark real public/00 across all 128-bit configs
/tmp/whir-m1-compact bench-prod
```

### Next Steps to Promote to a Scored BCH-2026 Entry (`~38.7 KB` Target)
1. **CashVM `SC_DEG8`, `EVAL_AIR_3PH`, `EVAL_SHIFT_T`, `FOLD_T0_BASE_K6`:** Port the 4 updated CashVM `OP_DEFINE` kernels from `whir-m1/onchain/` (removing all Tree-1 / OOD / `EQ_POW11` kernels to save ~1.8 KB of `CODE` blob).
2. **Optional `-160k` Op-Cost Optimization on `IN 1`:** Store `M_E · s_in` in Phase 0 `cols 0..7` and invert linearly via circulant `M_E^{-1}` on Phase 0 chaining to cut `EVAL_AIR` from 40 to **32 S-boxes** (`128` EF muls).
3. **Choose PoW Point (`FAST_LB12_Q18` vs `PROD_LB12_Q17`):** For WASM32 single-threaded scoring (40 statements under 60 min cap), `FAST_LB12_Q18` (`24,114 B` raw, `~39.7 KB` score, `131.92` std / `129.94` cons bits, `5.5 s` native / `~30–40 s` WASM) provides massive safety margin on both soundness and prover wall-time; `PROD_LB12_Q17` pushes down another `~1.0 KB` (`~38.7 KB` score) if `~2 min` WASM prove time is acceptable.
