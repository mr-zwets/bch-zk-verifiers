# Gate 0c Report — `BCH-RecCPU` Exact ISA Simulator & Empirical Row-Count Decision

**Date:** 2026-12-19  
**Executable Simulator:** [gate0-sim.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/bch-reccpu/sim/gate0-sim.mjs) (`node bch-zk-verifiers/stark/bch-reccpu/sim/gate0-sim.mjs`)  
**Security Calculator:** [whir_bits.py](file:///home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc/whir_bits.py) (`multifold_conservative = True`, strict `[BCIKS20]` Johnson regime)  
**Self-Test:** Real Goldilocks (`P = 2^64 - 2^32 + 1`), Goldilocks³ (`X^3 - 7`), Poseidon2 `DM-GL16` (`t = 16, r = 11, c = 5, R_F = 8, R_P = 26`), and 3-ary `MERKLE3_STEP` + leaf sponge verified **PASS** (`root[0] = 0x8657bf05fc24db73`, `ptr0 == leafIdx == 37`).

---

## 1. Executive Verdict — The Big Fork Decision (`16,384 × 64` vs `32,768 × 64`)

### **DECISION: LOCK ON-CHAIN `BCH-RecCPU` AT `32,768 × 64` (`M0 = 21`, `LOG_ROWS = 15`)**

| Metric | `16,384 × 64` (`M0 = 20`) | **`32,768 × 64` (`M0 = 21`) — LOCKED** |
|---|---:|---:|
| **Workload 1: 1-Hop `L0a` (`RV32IM M16`, full `320/320` ELF)** | **FAILS** (`20,888–24,508` rows, overflows by `+4,504..+8,124`) | **PASSES** (`+8,260..+11,880` rows free = `25–36%` headroom) |
| **Workload 1 (dynamic `rollup_transfer.elf`, `180/32` ELF)** | **FAILS** (`17,823` rows, overflows by `+1,439`) | **PASSES** (`+14,945` rows free = `46%` headroom) |
| **Workload 2: 2-Hop `L1` (`Hop 1 M21` → `Hop 2`)** | **FAILS** (`23,233–24,882` rows, overflows by `+6,849..+8,498`) | **PASSES** (`+7,886..+9,535` rows free = `24–29%` headroom) |
| **Workload 2 (even hypothetical `Hop 1 M20` → `Hop 2`)** | **FAILS** (`21,511–22,039` rows, overflows by `+5,127`) | **PASSES** (`+10,729..+11,257` rows free) |
| **Workload 2 (2-Hop IVC `Hop 1 M22` `65,536×64` → `Hop 2`)** | **FAILS** (`25,353–26,386` rows) | **PASSES** (`+6,382..+7,415` rows free = `20–23%` headroom!) |
| **On-Chain L2 Proof & Tx (`LB = 9, K = [5,4,4], Q = [24,18,14]`)** | `~90.8 KB` (`+9.2 KB` free) | **`~97.1 KB` raw / `~95 KB` w/ `compact.mjs` v2 (`+3–5 KB` free)** |
| **E2E Conservative `[BCIKS20]` Johnson Soundness** | `>= 129.39 b` | **`129.57 b` (1-Hop), `129.29 b` (2-Hop), `129.32 b` (2-Hop IVC)** |

**Why `16,384 × 64` (`M0 = 20`) is mathematically impossible (irrefutable lower bound):**
Even under the most aggressive hardware optimizations (`5`-row fused `DM-GL16` + `T_U11` `1,024`-row setup + `ROM_EMIT4` + 1-cycle fused `MERKLE3_STEP` + Layer-0 fused `BF_ADV_ABSORB` + 3-bit `POW3_STEP` + zero-overhead hardware loops):
- **2-Hop `L1` (`Hop 1 M21`, `>= 131.5 b`)** requires at minimum **`1,505–1,685` `DM-GL16` permutations** (`7,525–8,425` nonlinear `is_full2`/`is_part` rows alone), plus `1,890–1,946` setup rows, `1,100+` `MERKLE3_STEP` rows, `1,422+` `BF_STEP` rows, `~4,200` `GKR4 + Zerocheck + RecCPU-AIR + Shift` CPU rows, and `~4,000` `eq`/`a_final`/`POW`/`RAM` rows → **`23,233` rows minimum** (`+6,849` rows above `16,384`).
- **1-Hop `L0a` (`RV32IM M16`, `>= 131.5 b`, full `320/320` ELF)** requires at minimum **`1,092–1,287` `DM-GL16` permutations** (`5,460–6,435` nonlinear rows), plus `1,866–2,510` setup rows, `~4,100–5,160` ELF streaming CPU rows, `~3,650` `GKR4 + ZC + RV32IM-AIR + Shift` rows, and `~4,500` WHIR query CPU rows → **`20,888` rows minimum** (`+4,504` rows above `16,384`).

**AND equally critical — why the reconciled ISA optimizations are MANDATORY even for `32,768 × 64`:**
Look at the naive unfused baselines (`W1z = 37,704` rows, `W2z = 43,013` rows): **without** `MERKLE3_STEP` (fused `6`-row/level Merkle with folded Davies-Meyer feedforward), Layer-0 `BF_ADV_ABSORB`, `POW3_STEP`, and `ROM_EMIT4`, **even `32,768 × 64` overflows!** With those 4 clean ISA instructions, **all** single-proof 1-Hop, 2-Hop, and 2-Hop IVC final-wrap workloads fit comfortably in **`22,000–26,400` rows** inside `32,768 × 64` (`20–36%` spare capacity!).

---

## 2. Reconciled `64`-Column `BCH-RecCPU` ISA & Hardware Rules Verified

All simulations enforce the exact `64`-column (`N_NEXT = 32`, `DEG_ZC = 9`, `4`-fraction GKR-LogUp) hardware invariants at assembly & runtime:

1. **Shifted State (`cols[0..32]`):** `R0..R4` (`15` F) + `idx` (`1` F) aliasing `DM-GL16` state `S[0..15]`; `pc, perm_step, is_full2, is_part` (`4` F); `R5..R7` (`9` F → `8` EF registers total); `loop_cnt, ptr0, ptr1` (`3` F).
2. **Strict Single-RAM-Port VLIW Law:** Because each row has `4` atomic LogUp fractions (`ROM`, `RAM_R`, `RAM_W`, `RANGE/PUB`), a single `is_cpu` cycle executes **at most 1 EF RAM access (`LOAD` or `STORE`)** (using Fracs 1 & 2 for `(addr, v0, v1, v2, ts)` + Frac 3 for `T_U12`/`T_U11` timestamp delta `dt_lo`, with `dt_hi` checked via 3–4 boolean columns in `cols[32..64]`).
3. **Strict `RANGE_36` / `RANGE_33` Law:** `RANGE` instructions perform **0 RAM accesses**, freeing Fracs 1, 2, 3 for `3 × T_U12` (`36` bits/row) or `3 × T_U11` (`33` bits/row). Used for PoW checks (`1` row/PoW) and canonical `< P` + `mod 2^H` query index extraction (`2` rows/query index).
4. **Setup-Row Zero-Waste Packing (100% Sound Analytic Selectors):**
   - Peak RAM across every single workload (including 2-Hop IVC!) is **`708` EF slots** (`<= 1,024` EF slots = `24 KB`).
   - On rows `0..1023` (`1,024` rows): Fracs 1 & 2 emit merged analytic `RAM_INIT/FINAL` (`addr = r`), while Fracs 0 & 3 simultaneously emit `2` range-table entries/row (`2,048` entries).
   - With **`T_U12` (`4,096` entries)**: remaining `2,048` entries pack `4`/row on rows `1024..1535` (`512` rows) → **`1,536` rows total** (or `2,048` rows if `RAM_SLOTS = 2,048` with `0` extra table rows!).
   - With **`T_U11` (`2,048` entries)**: **ZERO extra table rows** → **`1,024` rows total** (`-512` setup rows, `0` extra runtime rows since `33 b >= 28 b` PoW and `2 × 33 = 66 b >= 64 b` `< P`!).
   - **`ROM_EMIT4` Boot-Hash:** `3` absorb+emit rows (`4 + 4 + 3 = 11` ROM LogUp emits via Fracs 0..3) + `6` (unfused) or `5` (fused) `DM-GL16` perm rows per `11` ROM words → **`~965–1,064` rows** for `ROM_LEN ≈ 1,170–1,296` instructions (vs `~1,850` naive `1`-emit/row).
5. **Key Row-Saving ISA Primitives (All `DEG_ZC <= 9`):**
   - **`MERKLE3_STEP` (`6` rows/level exact):** Reads `sib0[5], sib1[5], (t0, t1)` from advice, folds previous level's Davies-Meyer feedforward `cur = S[0..4] + R5_R6[0..4]` (with `R5_R6 = 0` on level 0!), muxes `(cur, sib0, sib1)` into `x[0..14] || DOMAIN_NODE_3`, saves `x[0..4]` into `R5_R6`, updates sound bottom-up index check `ptr0 += trit * ptr1; ptr1 *= 3` (zero divisions, zero wraparound!), and runs `S_next = M_E(x)` entering `perm_step = 1`! Saves **`~4,000–8,000` rows** vs unfused Merkle.
   - **`BF_ADV_ABSORB` (Layer-0 leaf fusion):** Reads `(v0, v1)` from advice, absorbs into `S`, evaluates `BF_STEP` with ROM-immediate `rot`, and stores output EF to `RAM[ptr0++]` in `1` cycle/pair; layers with `<= 4` pairs fold directly inside `R0..R7` with `0` RAM stores.
   - **`u_j` Inversion Trick:** After `K` fold layers, `y_base_inv^{2^K} == u_j^{-1}` identically, so `u_j` is verified via `1` `ADV_F` + `u_j * y_inv == 1` (`0` second exponentiation!).
   - **`5`-Row Fused `PERM_START` vs `6`-Row Unfused `DM-GL16`:** Fusing `M_E(S_abs)` into the final absorb row saves `1` row on non-Merkle perms (`~550–640` rows on `L0a`, `~350–400` rows on `L1`, `~1,175` rows on IVC Hop 1). Combined with `T_U11`, `5r+U11` saves **`~1,000–1,250` rows** over `6r+U12` — nice headroom, though **standard `6`-row `DM-GL16` + `T_U12` ALREADY fits every workload in `32,768 × 64` with `+6,382..+10,725` rows free**!

---

## 3. Complete Empirical Simulation Matrix (`gate0-sim.mjs`)

### 3.1 Workload 1 — 1-Hop `L0a` (`RV32IM M16`, Full ZK + Dual-Half `TAG_BLIND` + Libra GKR)

All `lam_iop` verified with `whir_bits.py` (`multifold_conservative = True`, `N_ROWS = 512`, `146` AIR constraints, `64` GKR fracs/row, `8,192 = 2 × 4^6` leaves).

| Config | WHIR Geometry | `lam_iop` | `ROM` | `RAM` | Perms | Setup | `is_cpu` | Perm (`F2+P`) | **TOTAL** | Verdict | Headroom (`32k`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| **`W1a` (Recommended Baseline)** | `LB=10 K=[5,5] ds=[1] Q=[23,17] mf=6`, 7F-ELF (`320/320`), `6r+U12` | **`131.88 b`** | `1,179` | `708` | `1,287` | `2,510` | `15,563` | `6,435` | **`24,508`** | **32K OK** | **`+8,260`** |
| `W1b` | Same as `W1a`, `5r+U11` | `131.88 b` | `1,179` | `708` | `1,287` | `1,890` | `14,918` | `6,435` | **`23,243`** | **32K OK** | `+9,525` |
| `W1c` | `LB=10 K=[5,5]`, packed 4F-ELF (`320/320`), `6r+U12` | `131.88 b` | `1,176` | `708` | `1,199` | `2,501` | `14,515` | `5,995` | **`23,011`** | **32K OK** | `+9,757` |
| `W1d` | Same as `W1c`, `5r+U11` | `131.88 b` | `1,176` | `708` | `1,199` | `1,882` | `13,958` | `5,995` | **`21,835`** | **32K OK** | `+10,933` |
| **`W1e` (Tuned `LB=11`)** | `LB=11 K=[5,5] ds=[2] Q=[20,16] mf=6`, 4F-ELF (`320/320`), `6r+U12` | **`131.55 b`** | `1,172` | `708` | `1,123` | `2,501` | `13,927` | `5,615` | **`22,043`** | **32K OK** | **`+10,725`** |
| `W1f` (Min full-ELF) | Same as `W1e`, `5r+U11` | `131.55 b` | `1,172` | `708` | `1,123` | `1,882` | `13,391` | `5,615` | **`20,888`** | **32K OK** | `+11,880` |
| `W1g` | `LB=11 K=[5,4] ds=[2] Q=[20,16] mf=7`, 4F-ELF, `5r+U11` | `131.55 b` | `1,154` | `708` | `1,092` | `1,866` | `14,037` | `5,460` | **`21,363`** | **32K OK** | `+11,405` |
| `W1h` | `LB=10 K=[6,4] ds=[1] Q=[23,17] mf=6`, 7F-ELF, `6r+U12` | `131.53 b` | `1,186` | `708` | `1,259` | `2,510` | `16,422` | `6,295` | **`25,227`** | **32K OK** | `+7,541` |
| `W1i` | `LB=10 K=[4,4,3] ds=[1,1] Q=[22,17,14] mf=5`, 4F-ELF, `5r+U11` | `132.97 b` | `1,232` | `708` | `1,319` | `1,922` | `12,918` | `6,595` | **`21,435`** | **32K OK** | `+11,333` |
| `W1j` (`rollup_transfer.elf`) | `LB=11 K=[5,5]`, dynamic `180/32` 4F-ELF, `5r+U11` | `131.55 b` | `1,172` | `708` | `994` | `1,882` | `10,971` | `4,970` | **`17,823`** | **32K OK** | `+14,945` |
| `W1k` (`2,048` RAM) | Same as `W1a`, `RAM_SLOTS = 2,048`, `6r+U12` | `131.88 b` | `1,179` | `708` | `1,287` | `3,022` | `15,563` | `6,435` | **`25,020`** | **32K OK** | `+7,748` |
| `W1z` (NAIVE unfused) | `LB=10 K=[5,5]`, unfused Merkle/Layer0/1-bit POW/ROM1 | `131.88 b` | `1,220` | `708` | `1,287` | `3,936` | `27,333` | `6,435` | `37,704` | **64K ONLY** | *OVERFLOWS 32K* |

### 3.2 Workload 2 — 2-Hop `L1` (`Hop 1 RecCPU` → `Hop 2 BCH-RecCPU`, Non-ZK, `DEG_ZC = 9`, `N_NEXT = 32`)

> **Important `whir_bits.py` Finding on `LB = 10` for `M0 = 21`:** Testing `LB = 10` on `M0 = 21` (`K=[5,4,4]` and `K=[5,4,4,3]`, `N0 = 2^31 = 16 GiB`) fails `>= 131.5 b` under `multifold_conservative = True` (`r0_fold_pg = 128.98 b` at `fp = 28`) because `[BCIKS20]`'s `A0` term scales with `N^2`. Moving to **`LB = 9` (`N0 = 2^30 = 8 GiB`)** BOTH cuts off-chain prover RAM & FFT time by `2×` AND achieves **`131.61–132.48 b`**!

| Config | Hop 1 Size & WHIR Geometry | `lam_iop` | `ROM` | `RAM` | Perms | Setup | `is_cpu` | Perm (`F2+P`) | **TOTAL** | Verdict | Headroom (`32k`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| **`W2a` (Winner — 2-Hop `M21`)** | `M21 (32k) LB=9 K=[5,4,4,3] ds=[2,2,1] Q=[26,19,16,13] qp=24 mf=5` (`6r+U12`) | **`131.61 b`** | `1,261` | `708` | `1,685` | `2,573` | `13,459` | `8,425` | **`24,457`** | **32K OK** | **`+8,311`** |
| `W2b` | Same as `W2a`, `5r+U11` | `131.61 b` | `1,261` | `708` | `1,685` | `1,946` | `13,108` | `8,425` | **`23,479`** | **32K OK** | `+9,289` |
| **`W2c` (Min-Row `M21`)** | `M21 (32k) LB=9 K=[5,4,4,3] ds=[2,2,1] Q=[25,19,16,13] qp=26 mf=5` (`5r+U11`) | **`132.48 b`** | `1,260` | `708` | `1,666` | `1,946` | `12,957` | `8,330` | **`23,233`** | **32K OK** | **`+9,535`** |
| `W2d` (3-round alt) | `M21 (32k) LB=9 K=[5,5,4] ds=[2,2] Q=[26,19,15] qp=24 mf=7` (`6r+U12`) | `131.98 b` | `1,185` | `708` | `1,524` | `2,510` | `14,752` | `7,620` | **`24,882`** | **32K OK** | `+7,886` |
| `W2e` (3-round alt) | `M21 (32k) LB=9 K=[5,5,4] ds=[2,2] Q=[25,19,15] qp=26 mf=7` (`5r+U11`) | `131.98 b` | `1,184` | `708` | `1,505` | `1,890` | `14,178` | `7,525` | **`23,593`** | **32K OK** | `+9,175` |
| `W2f` | `M20 (16k) LB=9 K=[5,4,4] ds=[2,1] Q=[25,19,15] qp=24 mf=7` (`5r+U11`) | `131.94 b` | `1,113` | `708` | `1,408` | `1,842` | `13,157` | `7,040` | **`22,039`** | **32K OK** | `+10,729` |
| `W2g` | `M20 (16k) LB=10 K=[4,4,4,3] ds=[2,2,1] Q=[23,19,16,13] qp=24 mf=5` (`5r+U11`) | `131.61 b` | `1,187` | `708` | `1,607` | `1,890` | `11,586` | `8,035` | **`21,511`** | **32K OK** | `+11,257` |
| **`W2h` (Winner — 2-Hop IVC `M22`)** | `M22 (64k) LB=8 K=[5,4,4,4] ds=[2,2,1] Q=[28,20,17,14] qp=26 mf=5` (`6r+U12`) | **`131.77 b`** | `1,296` | `708` | `1,828` | `2,600` | `14,646` | `9,140` | **`26,386`** | **32K OK** | **`+6,382`** |
| `W2i` | Same as `W2h`, `5r+U11` | `131.77 b` | `1,296` | `708` | `1,828` | `1,970` | `14,243` | `9,140` | **`25,353`** | **32K OK** | `+7,415` |
| `W2z` (NAIVE unfused) | `M21 (32k) K=[5,4,4,3]`, unfused Merkle/Layer0/1-bit POW/ROM1 | `131.61 b` | `1,326` | `708` | `1,685` | `4,102` | `30,486` | `8,425` | `43,013` | **64K ONLY** | *OVERFLOWS 32K* |

### 3.3 Workload 3 — `Hop 1` Verifying Large `RV32IM M20` (`L0b`, `7,168` Cycles) & Full 2-Hop IVC

| Config | Hop 1 Workload | `lam_iop` | `ROM` | `RAM` | Perms | Setup | `is_cpu` | Perm (`F2+P`) | **TOTAL** | Hop 1 Size | Headroom |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| **`W3c` (2-Hop `sha256_preimage.elf`)** | `L0b M20` (`LB=8 K=[5,4,4] Q=[28,19,15]`), `320/320` 4F-ELF, `6r+U12` | **`132.15 b`** | `1,425` | `708` | `1,715` | `2,708` | `18,806` | `8,575` | **`30,089`** | **`32,768 × 64` (`M21`)** | **`+2,679`** |
| **`W3b` (2-Hop Large `512/512` ELF)** | `L0b M20` (`LB=8 K=[5,4,4] Q=[28,19,15]`), `512/512` 4F-ELF, `5r+U11` | **`132.15 b`** | `1,425` | `708` | `1,837` | `2,066` | `20,459` | `9,185` | **`31,710`** | **`32,768 × 64` (`M21`)** | **`+1,058`** |
| `W3a` | Same as `W3b`, `6r+U12` | `132.15 b` | `1,425` | `708` | `1,837` | `2,708` | `21,232` | `9,185` | `33,125` | `65,536 × 64` (`M22`) | `+32,411` |
| **`W3e` (Unbounded 2-Hop IVC)** | `L0b M20 (512/512)` **+** previous `Hop 1 M22`, `6r+U12` | *IVC* | `2,714` | `708` | `3,665` | `3,761` | `35,847` | `18,325` | **`57,933`** | **`65,536 × 64` (`M22`)** | **`+7,603`** |
| `W3f` (Unbounded 2-Hop IVC) | Same as `W3e`, `5r+U11` | *IVC* | `2,714` | `708` | `3,665` | `3,002` | `34,671` | `18,325` | **`55,998`** | **`65,536 × 64` (`M22`)** | **`+9,538`** |

**Triple-Crown Architectural Closure:**
1. **1-Hop (`fibonacci.elf`, `rollup_transfer.elf`, `<= 448` cycles):** `L0a M16` → `L2 BCH-RecCPU M21` (`24,508` rows, `+8,260` free) → **1 Tx (`~95 KB`)**.
2. **2-Hop Single Large Program (`sha256_preimage.elf`, `4,810` cycles, up to `7,168` cycles):** `L0b M20` → `Hop 1 M21` (`30,089` rows, `+2,679` free) → `L2 BCH-RecCPU M21` (`24,457` rows, `+8,311` free) → **1 Tx (`~95 KB`)**.
3. **Unbounded 2-Hop IVC (arbitrary millions of RISC-V cycles!):** `L0b M20` + `prev Hop 1 M22` → `Hop 1 M22` (`57,933` rows, `+7,603` free) → `L2 BCH-RecCPU M21` (`26,386` rows, `+6,382` free) → **1 Tx (`~95 KB`)** using the **EXACT SAME immutable on-chain `32,768 × 64` CashVM verifier**!

---

## 4. Exact Per-Section Row Breakdown (Standard `6`-Row `DM-GL16`, `T_U12`, `1,024` RAM, `ROM_EMIT4`)

| Verification Phase | `W1a` (1-Hop `L0a` `K=[5,5]`) | `W2a` (2-Hop `L1-M21` `K=[5,4,4,3]`) | `W2h` (IVC Wrap `L1-M22` `K=[5,4,4,4]`) | `W3c` (`Hop 1` `L0b-M20` `320/320`) | `W3e` (`IVC Hop 1` `L0b+L1-M22`) |
|---|---:|---:|---:|---:|---:|
| Setup: `RAM_INIT/FINAL + T_U12` | `1,536` | `1,536` | `1,536` | `1,536` | `1,536` |
| Setup: `ROM_EMIT4` Boot-Hash | `974` | `1,037` | `1,064` | `1,172` | `2,225` |
| `PubStmtBytes` + FS Init | `75` | `75` | `75` | `75` | `120` |
| `4`-ary GKR-LogUp | `1,641` (`98` perms) | `2,056` (`121` perms) | `2,301` (`136` perms) | `2,689` (`162` perms) | `4,990` (`298` perms) |
| Outer Zerocheck SC + Col Absorb | `628` (`50` perms) | `1,025` (`77` perms) | `1,073` (`80` perms) | `814` (`63` perms) | `1,887` (`143` perms) |
| ELF Stream (`PROG_HASH` + `pub_elf`) | `6,621` (`292` perms) | `0` | `0` | `5,149` (`204` perms) | `8,185` (`326` perms) |
| AIR + GKR-Leaf Evaluation | `1,514` | `1,548` | `1,552` | `1,538` | `3,090` |
| Outer Shift Sumcheck + `eval_shift_t` | `226` (`11` perms) | `376` (`16` perms) | `398` (`17` perms) | `314` (`15` perms) | `712` (`32` perms) |
| WHIR Fold SC + PoWs + `qIdx` `RANGE` | `679` (`42` perms) | `829` (`47` perms) | `858` (`48` perms) | `1,016` (`68` perms) | `1,874` (`116` perms) |
| WHIR Queries (Leaf + 3-ary Merkle + BF + `eq`/`a_fin`) | `10,180` (`788` perms) | `15,723` (`1,418` perms) | `17,271` (`1,541` perms) | `15,193` (`1,197` perms) | `32,464` (`2,738` perms) |
| Terminal WHIR Equation (`w0`, `ood`, `a_fin` MLE) | `433` | `251` | `257` | `592` | `849` |
| `HALT` | `1` | `1` | `1` | `1` | `1` |
| **TOTAL ROWS** | **`24,508`** | **`24,457`** | **`26,386`** | **`30,089`** | **`57,933`** |
| **Container Size (`Headroom`)** | **`32,768` (`+8,260`)** | **`32,768` (`+8,311`)** | **`32,768` (`+6,382`)** | **`32,768` (`+2,679`)** | **`65,536` (`+7,603`)** |

---

## 5. Verified E2E Conservative `[BCIKS20]` Johnson Soundness (`whir_bits.py`, `multifold_conservative = True`)

All proofs use SHA-256 (`32 B`, `128.00 b` collision bound) on-chain at L2 and `DM-GL16` (`40 B`, `159.21 b` collision bound) off-chain at L0/L1:

- **On-Chain L2 (`BCH-RecCPU M0 = 21`, `32,768 × 64`, Non-ZK):**
  `LB = 9, K = [5, 4, 4], ds = [2, 1], Q = [24, 18, 14], fp = [27, 26, 28], qp = [28, 28, 28], H = [25, 24, 23], mf = 8` → **`lam_iop = 129.89 b`** (`r2_query`).
- **1-Hop E2E Union Bound (`L2-M21 129.89 b` + `L0a 131.88 b`):** **`129.57 bits`** (strictly `>= 128.60 b` — **PASS**!).
- **2-Hop E2E Union Bound (`L2-M21 129.89 b` + `L1-M21 131.61 b` + `L0b 132.15 b`):** **`129.29 bits`** (strictly `>= 128.60 b` — **PASS**!).
- **2-Hop IVC E2E Union Bound (`L2-M21 129.89 b` + `L1-M22 131.77 b` + `L0b 132.15 b`):** **`129.32 bits`** (strictly `>= 128.60 b` — **PASS**! For $K$-step IVC, bump off-chain L0b/L1 by $+\log_2 K$ bits via `+1..2` queries).

---

## 6. Actionable Handoff to Gate 0a/0b & Wave 1

1. **Lock `LOG_ROWS = 15` (`32,768 × 64`, `M0 = 21`, `GKR4(2 × 4^7) = 7,344 B`, `a_final = 256` EFs)** for the permanent on-chain `BCH-RecCPU` verifier (`~97.1 KB` raw / `~95 KB` with `compact.mjs` v2).
2. **Keep `6`-row `DM-GL16` (`R_P = 26`) + `T_U12` (or `T_U11`) + `1,024` EF RAM slots** (`1,536` setup rows with `T_U12` or `1,024` with `T_U11`). No need to complicate `PERM_START` fusion on non-Merkle perms unless Wave 1 wants an extra `+1,000` rows for `512/512` `L0b` inside `32k`.
3. **Mandatory ISA opcodes to include in Gate 0b's `BCH_RecCPU_AIR`:**
   - `MERKLE3_STEP` (1-row `is_cpu` 3-ary Merkle setup + folded feedforward `S + R5_R6` + `ptr0 += trit*ptr1, ptr1 *= 3` + `S_next = M_E(x)` → `6` rows/level exact).
   - `BF_STEP` + `BF_ADV_ABSORB` (1-cycle WHIR butterfly with parallel `RAM` or Layer-0 advice absorb).
   - `POW3_STEP` (3-bit algebraic domain-generator exponentiation, `deg 6 <= 9`).
   - `EQ_STEP` (1-cycle multilinear `eq` accumulator, `deg 5 <= 9`).
   - `ROM_EMIT4` (`4` ROM LogUp emits per boot row on Fracs 0..3).
   - `RANGE_36` / `RANGE_33` (`3 × T_U12` or `3 × T_U11` on Fracs 1..3 when `is_ram == 0`).
