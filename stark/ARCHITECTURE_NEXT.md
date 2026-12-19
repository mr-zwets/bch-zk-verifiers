# Step-Back Architecture Strategy — `BCH-RecCPU`: 1-Tx Universal RISC-V & IVC on Bitcoin Cash (`<= 85 KB`)

**Date:** 2026-12-19  
**Context:** Synthesized from 3 parallel independent research audits (2-Hop Universal Recursion Architect, Instrumented CashVM Superoptimization & Headroom Analyst, and Upstream Crypto & Formal-Verification Scout) following live unmodified BCHN `v29.1.0` verification of Stage 1 (`minivm-v2`, `35.6 KB`), Stage 2 (`recursive-whir`, `99.9 KB`), and Stage 3 (`recursive-rv32im`, `225.4 KB` 3-tx standard / `222.1 KB` 1-tx nonstandard / `148.4 KB` `bch-spec`).

---

## 1. Executive Summary — The Step-Function Breakthrough

Taking a step back exposed **why** Stage 2 (`99.9 KB`, `78.1M` ops) and Stage 3 (`225.4 KB`, `172.5M` ops, 3 txs) hit the BCH-2026 `79.96M`-op single-tx conservation wall: **NOT** because of `[BCIKS20]` Johnson query counts (`~30M` ops), but because **hand-unrolling bespoke recursive schedule AIRs** (`770` constraints, `150` `SBOX7`s, `43 KB` CashVM blobs, `107.3M` AIR ops, `23.4 KB` precomp witness tables) explodes CashVM op-cost.

The breakthrough is **`BCH-RecCPU`**: replacing the `770`-constraint hardwired schedule AIR with a **tiny, uniform `~60`-constraint `Goldilocks³` + `DM-GL16` Recursive Verifier CPU (`32,768 × 32`, `M0 = 20`, `N_NEXT = 18`, `10-row M_E^{-1} DM-GL16`, direct CashVM 1-Phase `4-ary GKR-LogUp`, `0 B` `INNER_CHAL` on L1)**.

### Before vs. After (All Strict `>= 128.00`-Bit Conservative `[BCIKS20]` Johnson, `0 B` Padding, `0 B` Malleability)

| Architecture | Txs (Std Relay) | Inputs | Total Size | Total CashVM Ops | Live / Est. BCHN `v29.1.0` | Free Vault Room (`<= 100 KB`) | CashVM Code to Certify in Lean 4 | Guest Capacity |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| Stage 2 (`recursive-whir`) | `1` | `12` | `99.9 KB` | `78.1M` (`97.9%`) | `24.1 ms` *(live)* | `< 120 B` | `36.6 KB` | `MiniVM` (64 cycles) |
| Stage 3 (`recursive-rv32im`) | `3` (1 blk) | `29` | `225.4 KB` | `172.5M` (`96%`) | `45.3 ms` *(live)* | `30.7 KB` *(in `TX 3`)* | `69.2 KB` | `M16` `RV32IM` (`<= 448` cyc) |
| **`BCH-RecCPU` (Proposed Next)** | **`1`** | **`11`** | **`~85.4 KB`** *(~80–82 KB w/ superopt)* | **`~49.7M` (`72.9%`)** | **`~15–17 ms`** | **`14.6 KB` FREE in 1 tx** *(~18–20 KB w/ superopt)* | **`~12.3 KB`** *(smaller than `whir-m2-blake3`!)* | **`M16` (1-hop), `M20` `sha256_preimage` (2-hop), Rust `#![no_std]`, & `100k+`-cyc IVC!** |

**Net Improvement Over Stage 3:** **`2.64×` smaller on chain**, **`3.47×` lower CashVM op-cost**, **zero `TCAT` multi-tx chaining**, **`5.6×` smaller Lean 4 formal-verification surface**, and **arbitrary program length via 2-hop / IVC** — with **ZERO changes to BCH consensus or relay policy**.

---

## 2. How `BCH-RecCPU` Works (And Why Naive 2-Hop Fails)

### 2.1 Why Naive 2-Hop Fails
- Putting a `770`-constraint AIR in Hop 1 saves nothing (evaluating it at `r_zc_hop1` on L1 still costs `107M` ops).
- Even with a clean `~60`-constraint `RecCPU` in Hop 1 (`65,536 × 32`), verifying Hop 1's `1,387–1,931` Poseidon2 perms inside a Stage-2-style hardwired schedule Hop-2 AIR costs `80–96M` ops (`> 79.96M` 1-tx cap!).
- A ROM-only `RecCPU` without a RAM bus also fails (`RV32IM` verification needs `~500–800` micro-instructions and `500–1,500` F of scratchpad challenges), while 2-Phase LogUp (`Tree 0b`) on BCH L1 adds `+17.4–18.7 KB` and blows `M21` past `100 KB`.

### 2.2 The Three Interlocking Tricks in `BCH-RecCPU`
1. **Direct CashVM 1-Phase `4-ary GKR-LogUp` (`6,144 B`, `~3.4M` ops):**
   - Verifying `4-ary GKR-LogUp` on `32,768 = 2 × 4^7` leaves (`7` layers, `49` deg-5 SC rounds, `4` fractions combined into `1` leaf/row) directly in CashVM (`SHA-256`) saves **`-11.3 KB`** vs. `Tree 0b` and avoids putting GKR inside an outer Poseidon2 AIR (`3.4M` ops vs. Stage 3's `~25M` ops!).
2. **`M_E^{-1}` Zero-S-Box-Column `10-row DM-GL16` in `32` Columns:**
   - `cols[0..16]` (shifted): dual-purpose `DM-GL16` state `S[0..15]` = CPU EF register bank `R0..R4 (15 F) + idx (1 F)` (zero save/restore).
   - `cols[16..18]` (shifted, `N_NEXT = 18`): `pc`, `perm_step (0..10)`. (`clk` is analytic `sum 2^b r_zc[b]`.)
   - `cols[18..32]` (`14` unshifted): CPU `mem_val[3], mem_addr, prev_ts, ts_diff_lo/hi, ctrl[6], instr_packed` OR `11` partial-round S-boxes OR `12` 2-bit limbs (`< P` / PoW / `qIdx`).
   - Because `M_E` is invertible, all `8` full rounds share **`(S_i + rc_i)^7 - (M_E^{-1}(S_next))_i == 0`** (`deg 7`, zero S-box witness cols!) → only **`27` `SBOX7`s total** (`16` full + `11` partial = `0.69M` ops vs. Stage 3's `150` `SBOX7`s = `14.2M` ops!).
   - **Poseidon2 Wide-State Hardening (Agent 3):** Bump inner `DM-GL16` partial rounds from **`R_P = 22 → 26`** (`R_F = 8, c = 5, d = 7`) — costs **`0 B` on chain** and **`0` CashVM ops** (only `+10–15%` off-chain proving), buying `~+11` bits of algebraic degree margin ($7^4$) against 2026 wide-state GSR subspace-skipping attacks. *(With `R_P = 26`, pack `13` partial rounds/row × `2` rows inside the `10`-row engine — still fits cleanly in `14` unshifted cols!)*
3. **Universal ROM Boot-Hash & Dual 1-Hop / 2-Hop Mode (`0 B` `INNER_CHAL`, `0 B` ROM on L1):**
   - Rows `0..511` hash the fixed `~512`-instruction `RecCPU` verifier ROM via `DM-GL16` against a hardcoded `40 B` `REC_CPU_ROM_HASH` while emitting `(+mult)` into `TAG_ROM`.
   - **Total `BCH-RecCPU` AIR + 1-group GKR leaf on BCH L1:** `~60` constraints (`DEG_ZC = 8`), **`~3.5M` ops**, **`~3.8 KB` blob**, **`0 B` `INNER_CHAL`**.
   - **1-Hop Mode (`M16-Compact`: `rollup_transfer.elf`, `fibonacci.elf`):** `28,152 / 32,768` rows directly inside `BCH-RecCPU` (`~19–21 s` E2E prove, `3.3 GiB` RAM, **`128.84` bits** conservative Johnson).
   - **2-Hop / IVC Mode (`M20-Large` `sha256_preimage.elf`, Rust `#![no_std]`, or `100k+`-cycle IVC):** Off-chain `Hop 1` (`RecCPU`, `65,536 × 32`, `M21`) verifies `RV32IM` (`43.6k` rows) or `RV32IM + prev Hop 1` (`59.1k` rows); then **the exact same `85.4 KB` `BCH-RecCPU` on BCH L1** verifies `Hop 1` in `29.2k–30.9k / 32,768` rows (**`128.63` bits** 3-layer union bound; for $K$-step IVC, bump off-chain L0/L1 by $+\log_2(K)$ bits, e.g. `138.5+` bits for $K = 100$).

### 2.3 Verified `whir_bits.py` Parameters & `85.4 KB` 1-Tx Budget (`multifold_conservative = True`)

- **L0a (`RV32IM M16`, Full ZK):** `LB=10, K=[5,5], Q=[23,17], fp=[21,25], qp=[22,17], mf=6` → **`131.88 b`**
- **L0b (`RV32IM M20`, Full ZK):** `LB=7, K=[5,4,4], Q=[33,21,17], fp=[21,21,24], qp=[22,21,17], mf=7` → **`131.53 b`**
- **L1 (`Hop 1 RecCPU M21`, Non-ZK):** `LB=7, K=[5,5,5], ds=[2,2], Q=[33,23,18], fp=[23,21,22], qp=[22,22,19], mf=6` → **`131.88 b`**
- **L2a (`Hop 2 BCH-RecCPU M20`, SHA256-WHIR, Non-ZK):** `LB=9, K=[5,4,4], ds=[2,1], Q=[24,18,14], fp=[23,22,25], qp=[28,28,28], H=[24,23,22], mf=7` → **`129.03 b`**
  - **2-Hop E2E Union Bound (`L0b + L1 + L2a`):** **`128.63 bits >= 128.00 bits`**!
  - **11-Input BCH-2026 Tx:** `IN 0 HEAD (6.8 KB, 87.7%)` + `IN 1 CODE_CORE (8.6 KB, 52.1%)` + `IN 2 GKR4 + a_final (9.3 KB, 52.1%)` + `IN 3 BCH_RecCPU_AIR + EVALS (5.2 KB, 84.3%)` + `IN 4..6 TREE-0 (3×7.5 KB, 81.4%)` + `IN 7..8 TREE-1 (2×9.2 KB, 71.8%)` + `IN 9..10 TREE-2 (2×7.0 KB, 76.2%)` = **`85,390 B`**, **`49.74M / 68.18M` ops (`72.9%`)**, **`14.6 KB` FREE under `100 KB`**!
  - *(Note: `L2c` at `LB=8` cuts prover RAM `3.3 → 1.65 GiB` at `89.7 KB`, `10.3 KB` free; `L2b` at `LB=10` shrinks tx to `84.0 KB`, `16.0 KB` free at `6.6 GiB` RAM.)*

---

## 3. CashVM Superoptimization Findings (`verifier.cash` vs. `CashIR` / `cashc-opt`)

Instrumented patched-`libauth` profiling across all 26 Stage 3 inputs (`173.53M` ops) and Stage 2 (`78.14M` ops) established ground-truth cost physics:
- **CashVM is instruction-count dominated (`62.4%`)**, followed by `stackPushedBytes` (`20.1%`) and `arithmeticCost` (`17.1%`).
- **`MULE_PK` (`4.3%` stack ops), `MULE_RAW` (`2.7%`), `CANON17` (`6.3%`), `SBOX7_PK` (`6.9%`) are ALREADY near theoretical optimality** — do not waste SMT cycles on them.
- **Top 3 High-ROI Compiler / CashVM Investments (Ranked):**
  1. **Op-Cost-Aware `compact.mjs` v2 + Hierarchical 1-Byte ID Allocator (`0..9` global hot kernels + `10..16` local)** *(3–5 days, `CashIR`/`cashc-opt` + `bch-zk-verifiers`)*:
     - Fixes `94.9%` wasted 2-byte `OP_INVOKE` IDs (`-1.4 KB` Stage 2, `-3.3 KB` Stage 3, `0` ops added), stops outlining helpers that violate the `800 ops/B` density law (`+190 ops/B` penalty in current `compact.mjs`), and fixes the `origId < 0` bug in `compact.mjs:280`.
  2. **Hierarchical Blob-Chunking + Beam-Search / Local Max-SMT Stack Scheduler** *(2–3 weeks, `CashIR` / `cashc-opt`)*:
     - Eliminates the `11.55M`-op large-blob `SPLIT`/`PICK` `stackPushedBytes` tax (`0.95%` of Stage 3 instructions!) and shaves `20–30%` of stack-shuffle ops in wide-state `StackBuilder` blocks (`APPLY_ME/MI`, `FOLD_*`, `BCH-RecCPU`).
     - On `BCH-RecCPU`, pushes total tx down to **`~80–82 KB`** (`18–20 KB` free inside `100 KB` for Stage 4 Rollup Vault + batch DA).
     - On existing Stage 3 (`recursive-rv32im`, zero prover changes), reclaims `22M–32M` ops — enough to collapse **3 txs (`225.4 KB`) → 2 txs (`~179–192 KB`)** and `bch-spec` **`148.4 KB → ~125 KB`**.
  3. **Domain-Specific E-Graph (`egglog`) for Interval-Bounded Deferred-`CANON17` & Kronecker/Horner CSE** *(3–4 weeks, ZK dialect only)*:
     - Cuts `15–20%` of `CANON17` calls (`-3M–4M` ops on Stage 3, `-1.5M–2.5M` ops on Stage 2).

---

## 4. Upstream Crypto & Formal-Verification Triage (December 2026 Ground Truth)

### Actionable Today
- **Keep strict `[BCIKS20]` Johnson + Goldilocks³ `SHA256-WHIR`:** Beyond-Johnson RS capacity conjectures are **dead** (`[CS25]` CRYPTO 2026 + Lean-verified `[KKH26]` in `ArkLib` + Lean-verified `[DKTZ26]`). `[BCHKS25]`, `[DKT26]`, and `[CWYZ26]` (sorry-free in `ArkLib`, removes $n$ factor from $1/q$ affine MCA) are preprints that stay within the Johnson query radius. No alternative PCS (Binius64, BaseFold, DeepFold, LatticeFold+/Akita, Binary Jolt) comes close on CashVM.
- **Bump inner Poseidon2 `R_P` (`22 → 26`)** on `BCH-RecCPU` (`t=16, c=5`): zero on-chain cost, guards wide states against Aug 2026 GSR subspace-skipping attacks.
- **Upgrade `zk-verifier-bench/formal/*` Lean 4 toolchain (`v4.20.0 → v4.35–v4.37`):** Unlocks native **`grind`** (including `v4.31` `PowIdentity` `x^p = x` Gröbner basis + `BitVec`/`ring`/`lia`) and **`bv_decide`** (LRAT) — massive velocity boost for certifying the permanent `~12.3 KB` `BCH-RecCPU` bytecode!

### Track (6–12 Months)
- **`ArkLib` end-to-end WHIR RBR soundness:** `ArkLib` (`c8594ce`, Lean `v4.36.0`) already has `[BCIKS20]`, `[CWYZ26]`, FRI, BatchedFri, Sumcheck, and WHIR constrained-RS / list-decodability lemmas **sorry-free**; only `ProofSystem/Whir` glue remains unmerged.
- **`cvc5` `QF_FF` + `lean-smt` (FMCAD 2026):** Checkable finite-field (`ZMod p`) proof reconstruction in Lean — high value for automating `BCH-RecCPU` & `RV32IM` Layer 3 AIR constraint soundness once on Lean `v4.35+`.

### Skip / Noise
- Capacity-bound RS proximity conjectures (disproved).
- Switching to Binius64 (36× binary-field CashVM penalty), LatticeFold+/Jolt (2.5× larger + Module-SIS risk), or new PQ sigs (`HAWK` withdrawn July 2026; `FN-DSA` unfinalized; `FAEST` AES-heavy).
- Running Max-SMT on `MULE_PK`/`CANON17` (already `2.7–6.3%` stack ops).

---

## 5. Recommended Next Execution Roadmap

1. **Immediate Quick Wins (Optional, 1–2 days):**
   - Fix `compact.mjs` `origId < 0` bug + ship hierarchical 1-byte ID allocation & op-aware outlining (`compact.mjs` v2) so every future build (`BCH-RecCPU`, Stage 4, `CashIR`) gets free bytes from Day 1.
   - Add an AVX-512 8-lane Goldilocks `DM-GL16` PoW kernel (`~100` lines of `std::arch::x86_64`) to cut off-chain `DM-GL16` PoW grinding `4–6×` (`< 5 s` on Ryzen 9 7900).
2. **Next Flagship Leap — Build `BCH-RecCPU` (`stark/bch-reccpu/`):**
   - Build the **`~60`-constraint, `32,768 × 32` `BCH-RecCPU`** (`10-row M_E^{-1} DM-GL16` with `R_P = 26`, direct CashVM 1-Phase `4-ary GKR-LogUp`, `0 B` `INNER_CHAL`, `85.4 KB`, `11` inputs, `49.7M` ops, `~15–17 ms` on unmodified BCHN `v29.1.0`).
   - Verify **1-Hop `M16-Compact`** (`rollup_transfer.elf`, `fibonacci.elf`) AND **2-Hop `M20-Large`** (`sha256_preimage.elf`, `4,810` cycles + Rust `#![no_std]` ELFs) settling natively in **ONE SINGLE `~85 KB` standard BCH-2026 transaction** on unmodified BCHN `v29.1.0`!
3. **Stage 4 (CashTokens Rollup Vault Inside the Same Single `100 KB` Tx!) & Permanent Lean 4 Certification:**
   - Attach a complete Stage 4 CashTokens Rollup Vault + batch DA + withdrawals directly into `BCH-RecCPU`'s **`14.6 KB` free headroom inside ONE single `<= 100 KB` standard transaction** (zero `TCAT` chaining!).
   - Upgrade `formal/` to Lean `v4.35–v4.37` (`grind` + `bv_decide`) and 100% bytecode-certify the permanent **`~12.3 KB`** `BCH-RecCPU` verifier once and for all!
