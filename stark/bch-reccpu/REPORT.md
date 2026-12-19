# Stage 3 v2 (`L1_PLONK` / `bch-reccpu`) — 1-Tx `99.5 KB` Post-Quantum Universal RISC-V Verifier on Bitcoin Cash (BCH-2026)

**Status:** **PASSED — 100% Verified End-to-End on Live Unmodified Bitcoin Cash Node `v29.1.0-b31ed10b4` + All 4 Strict `libauth` BCH-2026 VMs**

This report records the first **128-bit provably sound (`128.21` bits conservative `[BCIKS20]` Johnson, `pow <= 28`), Full-ZK, universal RISC-V (`RV32IM`) ELF32 recursive STARK** settling **real compiled C binaries** (`rollup_transfer.elf` at 390 cycles and `fibonacci.elf` at 77 cycles, with **0 ELF bytes on chain**) natively in **ONE SINGLE standard Bitcoin Cash (BCH-2026) transaction (`99,547 B <= 100,000 B`)**, accepted by default mempool policy, mined, and block-connected single-threaded in **`18.6–18.8 ms`** on unmodified **Bitcoin Cash Node `v29.1.0-b31ed10b4`** — with **zero `TCAT` chaining**, **zero dummy padding**, **zero malleability**, and a single **`70 B` bare-P2S locking script** (`<= 201 B`).

---

## 1. Breakthrough vs. Stage 3 v1 (`recursive-rv32im`)

| Metric | Stage 3 v1 (`recursive-rv32im`) | **Stage 3 v2 (`bch-reccpu` / `L1_PLONK`)** | Improvement |
|---|---:|---:|---:|
| **Standard BCH-2026 Txs** | `3` chained txs (`TCAT`) | **`1` single standard tx** (`0` chaining!) | **`3×` fewer txs** |
| **Inputs** | `29` | **`12`** | **`2.42×` fewer** |
| **Total On-Chain Size (`--token`)** | `225,438 B` | **`99,547 B`** (`453 B` under `100 KB`) | **`2.26×` smaller** |
| **Total CashVM Op-Cost (`bchStdPatched`)** | `172.5M` ops (`max 99.1%`) | **`63.2M` ops (`max 90.3%`)** | **`2.73×` lower ops** |
| **Live BCHN `v29.1.0` Verify (`par=1`)** | `45.34–45.69 ms` | **`18.63–18.82 ms`** | **`2.42×` faster** |
| **Total CashVM Verifier Code** | `69.2 KB` | **`13.2 KB`** (`7,778 + 811 + 4,643 B`) | **`5.23×` smaller** |
| **Bare-P2S Locking Bytecode (`R`)** | `3 × 70 B` | **`1 × 70 B`** (`<= 201 B`) | Identical across all 12 inputs |
| **Dummy Padding / Malleability** | `0 B / 0 B` | **`0 B / 0 B`** (`sizeConstant: true`) | Zero malleability |
| **Conservative `[BCIKS20]` Johnson** | `128.63 bits` | **`128.21 bits`** (`pow <= 28`, Full B1–B3 ZK) | Strict `>= 128.00 b` |

### Why It Collapsed From 3 Transactions to 1
Stage 3 v1 hit `172.5M` ops not because of WHIR query counts, but because hand-unrolling the inner `RV32IM` verifier into a 770-constraint schedule AIR consumed `107.3M` ops and `43 KB` of CashVM blobs on chain. Replacing that 770-constraint schedule AIR with a **160-constraint preprocessed `L1_PLONK` circuit (`32,768 × 32w + 8p`, `DEG_ZC = 9`)** plus **direct CashVM 1-Phase `4-ary GKR-LogUp`** (`811 B` blob, `6.73M` ops on `32,768 = 2 × 4^7` leaves) and `compact_v2.mjs` hierarchical 1-byte ID compaction slashed total CashVM verifier code `5.23×` (`69.2 KB → 13.2 KB`) and total op-cost `2.73×` (`172.5M → 63.2M`).

---

## 2. Cryptographic Architecture & Full B1–B3 Zero-Knowledge

1. **Inner Proof (`L0a` `RV32IM M16`, Full B1–B3 ZK, `130.96 b` conservative `[BCIKS20]` Johnson):**
   - Real compiled C `EM_RISCV` (`RV32IM`) ELF32 binaries (`rollup_transfer.elf` 390 cycles, `fibonacci.elf` 77 cycles; `<= 448` cycles, `0` ELF bytes on chain via `40 B` `PROG_HASH_GL16`).
   - Hardened `3-ary DM-GL16` Poseidon2 (`t = 16, r = 9` EF-aligned overwrite-mode sponge, `c = 7` = `448`-bit capacity, **`R_P = 26`** hardened against 2026 wide-state GSR attacks, `R_F = 8`, 8-lane AVX-512F PoW grinder = `4.62×` speedup).
   - **Full Critic 1 B1–B3 ZK Fix:** Dual-half `TAG_BLIND` (`leaf_idx = (g << log_rows) | r`) + independent denominator scaling (completely blinds `(pl0, ql0, pr0, qr0)` and their ratios with zero loss of cycle capacity) + Libra-masked inner `4-ary GKR-LogUp` sumchecks + 128-bit per-leaf salts.
   - `whir_bits.py` (`multifold_conservative = True`): `M0 = 16, LB0 = 12, K = [6, 4], ds = [2], Q = [18, 14], fp = qp = [28, 28], mf = 6` → **`130.96 bits`**.
2. **Outer Proof (`L1_PLONK`, Non-ZK, `128.44 b` conservative `[BCIKS20]` Johnson):**
   - `32,768` rows (`LOG_ROWS = 15`), `32` witness cols (`M_w = 20`, `N_NEXT_W = 16`) + `8` preprocessed cols (`M_pre = 18`, `N_NEXT_PRE = 0`), `160` constraints (`DEG_ZC = 9`, `Δ^10 == 0` verified across all 15 variables), 29 `SBOX7`s (16 full + 13 partial), `0` `M_E^{-1}` / `M_I^{-1}`.
   - **Universal `RT_PRE`:** `0abce185d677cb09ea901376c343e422e150ae16fc044bae018188318015e4ee` — **100% bit-for-bit identical** for `rollup_transfer.elf` and `fibonacci.elf` (and any other `RV32IM M16` ELF).
   - 2-tree batched `SHA256-WHIR`: `LB0 = 10, K = [5, 4, 4]` (`K_pre = 3`, shared `H = [25, 24, 23]`), `ds = [2, 1], Q = [21, 16, 13], fp = qp = [28, 28, 28], mf = 7` (`a_final = 128` EFs = `3,072 B`) + direct CashVM `4-ary GKR-LogUp` (`7,344 B` proof, `128 B` `PubStmtBytes` binding `PROG_HASH_GL16`, `pc_init`, `exit_code`, `pub_in`, `pub_out`, and CashToken `CTX` hash `ctx32`).
   - **End-to-End Union Bound:** `-log2(2^-130.96 + 2^-128.44)` = **`128.21 bits >= 128.00 bits`** (`pow <= 28`, unreviewed prototype).

---

## 3. Live Unmodified Bitcoin Cash Node `v29.1.0` Measurements (`--prod --token --reps 5`)

| Guest ELF | Tx Size (`sizeConstant`) | `bchStdPatched` Max / Total Op | BCHN Mempool RPC | BCHN `par=1` Block Connect (5/5 median) | `validateblocktemplate` (5/5) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---:|---:|---:|---:|---:|---:|---|
| **`rollup_transfer.elf`** (`390` cyc) | **`99,547 B`** (`12` in, `70 B` `R`) | **`90.25%`** / `63,235,354` | `ALLOWED` (`39.65 ms`) | **`18.82 ms`** (`18.60–19.49 ms`) | `20.51 ms` | **`10/10` REJECTED** | `9b3c7d4263890156...` |
| **`fibonacci.elf`** (`77` cyc) | **`99,547 B`** (`12` in, `70 B` `R`) | **`90.31%`** / `63,190,729` | `ALLOWED` (`39.18 ms`) | **`18.63 ms`** (`18.43–19.86 ms`) | `20.68 ms` | **`10/10` REJECTED** | `e215e88863b296c0...` |

### 12-Input Breakdown (`bchStdPatched`, Live CashToken NFT+FT `CTX`)

| Input | Role | Unlocking B | `rollup_prod` Op Cost (%) | `fib_prod` Op Cost (%) |
|---:|---|---:|---:|---:|
| `IN 0` | `HEAD` (`PubStmt128 + ZC + SH + WHIR SC + CTX`) | `8,568 B` | `6,087,691` (`88.39%`) | `6,084,105` (`88.34%`) |
| `IN 1` | `CODE_CORE` (`blob1 = 7,778 B` + `EVAL_W0` + `MLE7` + `T15`) | `7,903 B` | `5,016,835` (`78.94%`) | `5,017,384` (`78.95%`) |
| `IN 2` | `GKR4` (`blob_gkr4 = 811 B` + `7,344 B` proof + `aFin` slice) | `9,375 B` | `6,727,310` (`89.31%`) | `6,727,691` (`89.31%`) |
| `IN 3` | `L1_PLONK_AIR` (`blob_air = 4,643 B` + `outEvals 1,344 B` + `aFin`) | `9,117 B` | `6,219,125` (`84.89%`) | `6,222,778` (`84.94%`) |
| `IN 4` | `TREE_W_0` (`11` leaves, `H = 25`, `236` sibs) | `9,658 B` | `7,002,791` (`90.25%`) | `7,007,316` (`90.31%`) |
| `IN 5` | `TREE_W_1` (`10` leaves, `H = 25`, `218` sibs) | `9,530 B` | `6,494,025` (`84.81%`) | `6,476,844` (`84.59%`) |
| `IN 6` | `TREE_PRE_0` (`11` leaves, `H = 25`, `236` sibs) | `7,583 B` | `2,898,494` (`47.52%`) | `2,903,603` (`47.61%`) |
| `IN 7` | `TREE_PRE_1` (`10` leaves, `H = 25`, `218` sibs) | `6,943 B` | `2,755,129` (`49.31%`) | `2,735,620` (`48.96%`) |
| `IN 8` | `TREE1_0` (`8` leaves, `H = 24`, `168` sibs) | `6,970 B` | `5,000,483` (`89.15%`) | `5,031,102` (`89.70%`) |
| `IN 9` | `TREE1_1` (`8` leaves, `H = 24`, `168` sibs) | `6,970 B` | `5,054,121` (`90.11%`) | `5,061,253` (`90.24%`) |
| `IN 10` | `TREE2_0` (`7` leaves, `H = 23`, `141` sibs + `aFin`) | `8,562 B` | `5,302,886` (`77.05%`) | `5,242,787` (`76.18%`) |
| `IN 11` | `TREE2_1` (`6` leaves, `H = 23`, `122` sibs + `aFin`) | `7,756 B` | `4,676,464` (`74.97%`) | `4,680,246` (`75.03%`) |

### Offline & Prover Verification Summary
- **Rust Test Suite (`cargo test --release`):** `14/14` PASS (`0` warnings), including `16/16` `L1_PLONK` mutations, `Δ^10 == 0` on all 15 variables, `14/14` outer WHIR defect rejections, and `8/8` inner `L0a`/`L0b` + Dual-Half/Libra ZK blinding tests.
- **Off-Chain Proving (`--pow prod`, Ryzen 9 7900, AVX-512F + SHA-NI):** `55.8 s` (`rollup_transfer.elf`) / `72.5 s` (`fibonacci.elf`), `0.43–0.49 ms` Rust verify, `5.32 GiB` peak RSS.
- **On-Chain Test Suite (`test-tx.mjs`):** `4/4` Rust parity bit-exact, `20/20` 4-VM real-proof runs PASS (`bchStdPatched`, `bchConsPatched`, `bchStd`, `bchCons`), **`50/50` adversarial tampers REJECTED** on both patched VMs.

---

## 4. Pinned Artifact Checksums (`--prod`, `onchain/out/`)

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `R.hex` | `70 B` | Shared bare-P2S locking script (`<= 201 B`) |
| `blob1.hex` (`CODE_CORE`) | `7,778 B` | `69c73eaf6c1d4a9761011aa4aa881a4c3d8ec87108db7b63ea2eb571f6f11b16` |
| `blob_gkr4.hex` (`GKR4`) | `811 B` | `f8671d09ee027384c39e464c4b25ae748cea55a8e282d5bbf42852198682e56e` |
| `blob_air.hex` (`L1_PLONK_AIR`) | `4,643 B` | `0170f9125bca37edd47f024555c13889410fce4b43188aecf56351dd4d24cefc` |

---

## 5. Reproduction Commands

```bash
cd bch-zk-verifiers/stark/bch-reccpu

# 1. Rust unit, ZK, degree & mutation test suite (14/14 PASS)
cargo test --release --manifest-path prover/Cargo.toml

# 2. Export prod bare-P2S locking script & compacted CashVM blobs
node onchain/encode.mjs --prod

# 3. Full kernel parity + 4-VM E2E matrix (20/20) + 50 adversarial tampers (50/50)
node onchain/test-tx.mjs

# 4. Live unmodified Bitcoin Cash Node v29.1.0 regtest smoke checks (1-tx 99.5 KB + 10 live tampers)
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke.mjs --program rollup --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke.mjs --program fib    --prod --token --reps 5
```
