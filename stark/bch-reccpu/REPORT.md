# Stage 3 v2.1 & Stage 3B Phase 1 (`L1_PLONK` / `bch-reccpu`) — 1-Tx `96.0 KB` Program-Pinned Post-Quantum Universal RISC-V Verifier on Bitcoin Cash (BCH-2026)

**Status:** **PASSED — 100% Verified End-to-End on Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` + All 4 Strict `libauth` BCH-2026 VMs (`PROG_HASH_GL16` Pinned in `R`, `4,015 B` Headroom Under `100 KB`, Now Settling Compiled C & Safe Rust `#![no_std]` Binaries up to `6,143` Cycles)**

This report records our hardened **128-bit (calculated and unreviewed: `128.21` bits conservative `[BCIKS20]` Johnson, `pow <= 28`), program-pinned universal RISC-V (`RV32IM`) ELF32 recursive STARK** settling **real compiled C and safe Rust `#![no_std]` binaries** with **0 ELF bytes on chain** natively in **ONE SINGLE standard Bitcoin Cash (BCH-2026) transaction (`95,985 B <= 100,000 B` — `4,015 B` of real byte headroom)** across **`11` inputs** on unmodified **Bitcoin Cash Node `v29.2.0-07576013c`** — with **zero `TCAT` chaining**, **zero dummy padding**, **zero malleability** (`sizeConstant: true`), **on-chain `PROG_HASH_GL16` pinning** in a single **`120 B <= 201 B` bare-P2S locking script `R`** (while keeping `blob1` 100% universal across all guest ELFs), and **on-chain `exit_code == 0` enforcement**.

Three inner guest modes use the same on-chain source and script template (`onchain/tx.mjs`) with the same sizes (`95,985 B`). The deployed code differs only in the 64 bytes of `blob1` that depend on the mode's `RT_PRE`, so each mode has its own `blob1` hash (`3f313327...` for Stage 3a, `11047611...` for Stage 3B, `357251cc...` for Stage 3B-P2) and its own locking scripts. Within one mode `blob1` is the same for every program:
1. **Stage 3B-P2 (`L0B_1TREE_P2`, up to `4,095` cycles + `256` native Poseidon2 compressions — Verifiable Compute, Non-ZK, `128.212 b`):** Adds `SYSCALL_POSEIDON2_COMPRESS` (`a7 = 4`, reusing the existing 4-row `DM-GL16` AIR). Settles real compiled safe Rust `#![no_std]` cryptographic 8-account / 8-tx Poseidon2 Merkle rollups (`rust_rollup_p2.elf`, `2,326` cycles, `33` hashes) and a **128-bit post-quantum `WOTS+C`-signed (`EUF-CMA`, key-rotating, live-`CTX`-bound) Rust rollup** (`rust_rollup_pq_signed.elf`, `4,013` cycles, `219` hashes) in **`19.39–20.33 ms`** median single-thread block connect on unmodified BCHN `v29.2.0` (`11/11` live tampers rejected, incl. cross-program attacks).
2. **Stage 3B Phase 1 (`L0B_1TREE_LB9_2R`, up to `6,143` cycles — Verifiable Compute, Non-ZK, `128.212 b`):** Settles real compiled C FIPS 180-4 SHA-256 (`sha256_preimage.elf`, `4,810` cycles), compiled safe Rust `#![no_std]` SHA-256 (`rust_sha256.elf`, `5,267` cycles), and compiled safe Rust `#![no_std]` 4-account/4-transfer rollup batches (`rust_rollup_compact.elf`, `1,539` cycles) in **`20–22 ms`** median single-thread block connect on unmodified BCHN `v29.2.0` (`11/11` live tampers rejected, incl. cross-program attacks).
3. **Stage 3a / v2.1 (`L0A_M16`, up to `447` cycles — Full B1–B3 Zero-Knowledge, `128.21 b`):** Settles compiled C `rollup_transfer.elf` (`390` cycles) and `fibonacci.elf` (`77` cycles) with full witness hiding in **`19–22 ms`** on unmodified BCHN `v29.2.0` (`11/11` live tampers rejected).

## Scope and duties of a contract that uses this verifier

- All node runs are on a local regtest network. No independent review has been done; the security-level figures are calculated (protocol error only, hash digest not included) and unreviewed.
- The script checks which program ran, exit code 0, the proof, and the binding to the transaction outputs. By default it does **not** compare the program's inputs and results with expected values. Optionally `R` can fix them too: `buildProgram(cfg, {progHash, pinnedStatement})` puts all 96 bytes of the statement (program, entry point, exit code, I/O counts and I/O hash) in `R`, which becomes `177 B`; `blob1` and the transaction size stay the same. This suits a result known in advance. A contract whose inputs change per use must do its own check. Neither form restricts the outputs. This prototype is not ready to guard funds.
- `R` requires exactly 11 inputs with the same script, so no separate vault or fee input can join the transaction.
- Whoever relies on a locking script must recompute `PROG_HASH_GL16` from the ELF with the reference loader (`ElfImage::parse` + `from_elf_and_io`). The circuit binds the hashed data but does not check that entries are sorted, distinct, aligned, decoded correctly and `u32`; the loader provides this and refuses overlapping segments. The same holds for the I/O hash.
- Usable limits: Stage 3a 447 cycles; Stage 3B 6,143 cycles including the final `ECALL`, 1,024 ROM words, 1,024 initial words, 6,111 further RAM words above the ELF with gaps of at most 65,536 words. Code is fixed at load time.
- The `55/55` named offline tampers use Stage 3a proofs; for Stage 3B every pushed item (`37`) is changed once offline, plus the 11 node cases per program. Tampers edit finished transactions; the encoder verifies a proof before encoding, so defective proofs do not reach the scripts in these tests.
- Circuit tests: 29 changed proofs or statements for Stage 3B and 24 for Stage 3a are rejected by the compiled constraints themselves, with the trace builder's own checks switched off. They cover most kinds of proof field the circuit reads, not every field and not every constraint.
- `rust_rollup_compact.elf` is a small demo: 4 accounts, a non-cryptographic state root and no signatures.
- The Stage 3a circuit has no constraint for `EBREAK`/`UNIMP`, so `from_elf_and_io` refuses programs that contain them in that mode. Someone who computes a Stage 3a program hash with other software must apply the same rule. Stage 3B forbids them in the circuit.
- 24 Dec 2026 changes: `sigma_shift_pre` is now range-checked on chain (`-1 B`, new `blob1` hashes), and the Stage 3B `RT_PRE` and program hashes are fixed in `onchain/tx.mjs`.

## Architecture File Map (`RV32IM -> L0B / IVC_PLONK_128K -> L1_PLONK_{32K,64K} -> BCH CashVM`)

| Layer | Canonical Files | Role |
|---|---|---|
| **Guest ELFs** | `guests-rs/src/{abi,sha256,rollup,rollup_p2,private_zk,ivc_demos}.rs` | `#![no_std]` Rust `RV32IM` guests (`guests-rs/build/*.elf`) |
| **Inner `RV32IM` (`L0a`/`L0b`/Chunk)** | `prover/src/{elf,emu,rv32im_air,inner_rv32im}.rs` | ELF loader, emulator, 64-col `RV32IM` + `DM-GL16` AIR, `3-ary DM-GL16` WHIR + Libra ZK GKR4 |
| **Core Primitives** | `prover/src/{field,fft,dm_gl16,gkr4_logup,merkle,sha256}.rs` | Goldilocks `F`/`EF`, NTT/Newton, AVX-512F `DM-GL16` (`R_P=26`), 4-ary GKR-LogUp, SHA-256 Merkle |
| **1-Tx Recursive `L1_PLONK_32K`** | `prover/src/{l1_plonk,l1_plonk_l0a,l1_plonk_l0b}.rs` | Shared `32w+8p` `160`-constraint Plonkish AIR + `L0a` (Stage 3a) & `L0b` (3B / 3B-P2 / Stage 5) compilers |
| **Outer SHA256-WHIR (`32K`/`64K`)** | `prover/src/{outer_gkr4,outer_whir_plonk}.rs` | Unified parameterized (`PLONK32_PARAMS` / `PLONK64_PARAMS`) 2-tree SHA-256 WHIR + `4-ary GKR-LogUp` prover/verifier + CLI (`prover/src/main.rs`) |
| **Multi-Chunk Binary-Tree IVC** | `prover/src/{ivc_stmt,ivc_plonk,ivc_plonk_ver,ivc_tree,ivc_demos}.rs` | Pure 3-tier `L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K` binary tree (`K <= 64`) |
| **On-Chain CashVM Kernels & Shared Libs** | `onchain/lib/{compact_v2,outer_kernels_m21,gkr4_cashvm,l1_plonk_air_cashvm,plonk_tx_shared,bchn_rig}.mjs` | Hierarchical CashVM compactor, 2-buf WHIR/Merkle kernels, `GKR4`, unified `32K`/`64K` `L1_PLONK` AIR, shared tx builders + BFS tree-shaker, shared BCHN regtest harness |
| **On-Chain Verifiers & Tests** | `onchain/{tx,tx-ivc,encode,test-tx,test-tx-ivc,node-smoke,node-smoke-ivc}.mjs` | 1-tx `94,266 B` (10-in) & 2-tx IVC `80,715+31,886 = 112,601 B` builders (optional `{bindNftCommitment: true}`), 4-VM tamper suites & live BCHN smokes |

---

## 1. Evolution: Stage 3 v1 → Stage 3 v2 → **Stage 3 v2.1 (Hardened & Shrunk)**

| Metric | Stage 3 v1 (`recursive-rv32im`) | Stage 3 v2 (`bch-reccpu` initial) | **Stage 3 v2.1 (Hardened + Shrunk)** | Improvement vs. v2 |
|---|---:|---:|---:|---:|
| **Standard BCH-2026 Txs** | `3` chained txs (`TCAT`) | `1` single standard tx | **`1` single standard tx** | Same (`0` chaining) |
| **Inputs** | `29` | `12` | **`11`** | **`-1` input** |
| **Total On-Chain Size (`--token`)** | `225,438 B` | `99,547 B` (`453 B` headroom) | **`95,985 B`** (**`4,015 B` headroom!**) | **`-3,562 B` (`8.86×` headroom)** |
| **Total CashVM Op-Cost (`bchStdPatched`)** | `172.5M` ops (`max 99.1%`) | `63.2M` ops (`max 90.3%`) | **`64.8M–64.9M` ops (`max 90.88%–91.18%`)** | `< 91.6%` on all 11 inputs |
| **Total CashVM Verifier Code** | `69.2 KB` | `13,232 B` (`7,778 + 811 + 4,643`) | **`12,154 B`** (`6,816 + 811 + 4,527 B`) | **`-1,078 B`** |
| **Merkle Sibling Payload (4 Trees)** | — | `48,096 B` (2-shard/tree) | **`45,824 B`** (unsharded 0-dup!) | **`-2,272 B`** |
| **Bare-P2S Locking Bytecode (`R`)** | `3 × 70 B` (unpinned) | `1 × 70 B` (unpinned!) | **`1 × 120 B`** (`<= 201 B`, **pins `PROG_HASH_GL16`**!) | **Program-pinned** |
| **Same `blob1` for every ELF of one mode** | No | Yes | **Yes** (`h0` bit-identical for all ELFs!) | 1 `blob1` per mode |
| **`exit_code == 0` Enforced On-Chain** | No | No | **Yes** (`ROLE_HEAD` checks `pub96[48..52] == 0`) | Closes error-exit bypass |
| **Dummy Padding / Malleability** | `0 B / 0 B` | `0 B / 0 B` (`sizeConstant: true`) | **`0 B / 0 B`** (`sizeConstant: true`) | Zero malleability |
| **Conservative `[BCIKS20]` Johnson** | `128.63 bits` | `128.21 bits` | **`128.21 bits`** (`pow <= 28`, Full B1–B3 ZK) | Unchanged (`>= 128.00 b`) |

### Key Architectural Upgrades in Stage 3 v2.1
1. **On-Chain `PROG_HASH_GL16` Pinning in `R` (`120 B <= 201 B`) + `exit_code == 0`:**
   - Every covenant UTXO pins its exact 40-byte `PROG_HASH_GL16` directly in `R` via one single `EQUALVERIFY` against `IN 0` push 0 (`0 INPUTBYTECODE 42 SPLIT DROP <0x4c 0x60 || PROG_HASH_GL16> EQUALVERIFY`).
   - Because `R` also verifies `TXINPUTCOUNT == 11` and `UTXOBYTECODE == ACTIVEBYTECODE` on all 11 inputs, **no proof of any other RISC-V program can spend the UTXO** (verified live on unmodified BCHN `v29.2.0`: a 100% valid `fibonacci.elf` proof is rejected against `rollup_transfer.elf`-pinned UTXOs under both mempool policy and block consensus, and vice versa!).
   - **`blob1` (`CODE_CORE`, `6,816 B`) is the same** for all guest ELFs of one mode — one `blob1` (`h0`) per mode serves every program while each covenant UTXO only changes its 40-byte `PROG_HASH_GL16` inside `R`.
   - `ROLE_HEAD` (`IN 0`) additionally enforces `pub96[48..52] == 0x00000000` (`exit_code == 0`), preventing failed guest executions from settling.
2. **Zero-Duplication Unsharded 4-Tree Merkle Multiproofs (`-2,272 B`) & 11-Input Collapse:**
   - Extending post-order DFS `MERKLE_PRUNED` by 1 byte (`SWAP -> ROT ROT`) enables seamless 2-buffer sibling streaming (`sibsA || sibsB`) across two inputs with zero sibling duplication (`HFN_UNPACK_SIBS2` verifies exact fixed lengths and all-zero padding tails across both buffers, preserving `sizeConstant: true` and `0 B` malleability).
   - Eliminated sharding duplication across all 4 trees (`Tree_w`: `452 -> 431` sibs = `-672 B`; `Tree_pre`: `452 -> 431` sibs = `-672 B`; `Tree1`: `336 -> 320` sibs = `-512 B`; `Tree2`: `263 -> 250` sibs = `-416 B`) and consolidated all 21 `Tree_pre` leaves onto a single input (`IN 6`), collapsing the transaction from `12` inputs to **`11` inputs**.
3. **CashVM Code & `SHARED` Compaction (`-1,198 B`):**
   - Removed redundant `rtW`, `rt1`, `rt2` (`96 B`, read directly from `IN 0`'s `proofHead` via `HFN_READ_RT`) and `betaPre` (`24 B`, kept local on altstack in `IN 0`) from `SHARED` (`1,765 B -> 1,645 B`).
   - Added compact `looped8` `FINAL_EVAL(128)` (`456 B -> 134 B`), extracted shared `HFN_READ_END` / `HFN_READ_FIRST` / `HFN_ADD_SHARD` / `HFN_VERIFY_Q` / `HFN_PUSH_YBI` / `HFN_SLICE_LEAVES` / `HFN_HASH_LEAVES` helpers, and relaxed non-inner-loop freeze sets in `blob1` (`7,778 B -> 6,816 B`) and `blob_air` (`4,643 B -> 4,527 B`).

---

## 2. Cryptographic Architecture & Full B1–B3 Zero-Knowledge (Unchanged from v2)

1. **Inner Proof (`L0a` `RV32IM M16`, Full B1–B3 ZK, `130.96 b` conservative `[BCIKS20]` Johnson):**
   - Real compiled C `EM_RISCV` (`RV32IM`) ELF32 binaries (`rollup_transfer.elf` 390 cycles, `fibonacci.elf` 77 cycles; `<= 448` cycles, `0` ELF bytes on chain via `40 B` `PROG_HASH_GL16`).
   - Hardened `3-ary DM-GL16` Poseidon2 (`t = 16, r = 9` EF-aligned overwrite-mode sponge, `c = 7` = `448`-bit capacity, **`R_P = 26`** hardened against 2026 wide-state GSR attacks, `R_F = 8`, 8-lane AVX-512F PoW grinder).
   - **Full B1–B3 ZK:** Dual-half `TAG_BLIND` (`leaf_idx = (g << log_rows) | r`) + independent denominator scaling + Libra-masked inner `4-ary GKR-LogUp` sumchecks + 128-bit per-leaf salts.
   - `whir_bits.py` (`multifold_conservative = True`): `M0 = 16, LB0 = 12, K = [6, 4], ds = [2], Q = [18, 14], fp = qp = [28, 28], mf = 6` → **`130.96 bits`**.
2. **Outer Proof (`L1_PLONK`, Non-ZK, `128.44 b` conservative `[BCIKS20]` Johnson):**
   - `32,768` rows (`LOG_ROWS = 15`), `32` witness cols (`M_w = 20`, `N_NEXT_W = 16`) + `8` preprocessed cols (`M_pre = 18`, `N_NEXT_PRE = 0`), `160` constraints (`DEG_ZC = 9`, `Δ^10 == 0` verified across all 15 variables), 29 `SBOX7`s (16 full + 13 partial), `0` `M_E^{-1}` / `M_I^{-1}`.
   - **Universal `RT_PRE`:** `0abce185d677cb09ea901376c343e422e150ae16fc044bae018188318015e4ee` — **100% bit-for-bit identical** for `rollup_transfer.elf`, `fibonacci.elf`, and any other `RV32IM M16` ELF.
   - 2-tree batched `SHA256-WHIR`: `LB0 = 10, K = [5, 4, 4]` (`K_pre = 3`, shared `H = [25, 24, 23]`), `ds = [2, 1], Q = [21, 16, 13], fp = qp = [28, 28, 28], mf = 7` (`a_final = 128` EFs = `3,072 B`) + direct CashVM `4-ary GKR-LogUp` (`7,344 B` proof, `128 B` `PubStmtBytes` binding `PROG_HASH_GL16`, `pc_init`, `exit_code`, `io_hash_gl16`, and CashToken `CTX` hash `ctx32`).
   - **End-to-End Union Bound:** `-log2(2^-130.96 + 2^-128.44)` = **`128.21 bits >= 128.00 bits`** (`pow <= 28`, unreviewed prototype).

---

## 3. Live Unmodified Bitcoin Cash Node `v29.2.0` Measurements (`--prod --token --reps 5`)

| Guest ELF | Pinned `PROG_HASH_GL16` (in `120 B` `R`) | Tx Size (`sizeConstant`) | Headroom `< 100 KB` | `bchStdPatched` Max / Total Op | BCHN Mempool RPC | BCHN `par=1` Block Connect (median of 15) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---|---:|---:|---:|---:|---:|---|---|
| **`rollup_transfer.elf`** (`390` cyc) | `b482a5539baf7951...` | **`95,985 B`** (`11` in) | **`4,015 B`** | **`91.18%`** / `64,892,607` | `ALLOWED` | **`19.40`, `21.95 ms`** (2 runs) | **`11/11` REJECTED** (incl. cross-ELF!) | `923266ba9c968480...` |
| **`fibonacci.elf`** (`77` cyc) | `e51db4ae603b7588...` | **`95,985 B`** (`11` in) | **`4,015 B`** | **`90.88%`** / `64,844,902` | `ALLOWED` | **`20.26 ms`** (`19.69–23.85 ms`) | **`11/11` REJECTED** (incl. cross-ELF!) | `933f7f7187ce7597...` |

Block-connect times are from 24 Dec 2026, on a desktop with other programs running; the code before and after the range check was timed alternately and both took 19 to 22 ms. An earlier 5-repetition run under heavier load gave medians up to 37 ms, so treat the times as indicative. The `sha256` program was also accepted and mined with the full statement pinned (`R` = `177 B`, `11/11` changed transactions rejected).

### 11-Input Breakdown (`bchStdPatched`, Prod Proofs)

| Input | Role | Unlocking B (static-CTX / live-CTX) | `rollup_prod` Op Cost (%) | `fib_prod` Op Cost (%) |
|---:|---|---:|---:|---:|
| `IN 0` | `HEAD` (`PubStmt + ZC + SH + WHIR SC + T0w0_La`) | `8,448 B` | `6,115,442` (`90.05%`) | `6,117,362` (`90.08%`) |
| `IN 1` | `CODE_CORE` (`blob1 = 6,816 B` + `AUX_OUT` + `T0w0_Lb` + `T0p_All`) | `8,752 B` / `8,803 B` | `5,087,898` (`72.33%`) | `5,086,478` (`72.31%`) |
| `IN 2` | `GKR4(L=15)` (`blob_gkr4 = 811 B` + `7,344 B` proof + `GKR_OUT` + `T1_0_La`) | `9,375 B` | `6,733,254` (`89.39%`) | `6,735,815` (`89.42%`) |
| `IN 3` | `L1_PLONK_AIR` (`blob_air = 4,527 B` + `outEvals 1,344 B` + `AIR_OUT` + `a_final`) | `9,001 B` | `6,329,129` (`87.50%`) | `6,333,156` (`87.55%`) |
| `IN 4` | `TREE_W_0(8+M)` (unsharded 21-leaf Merkle + fold `8` + `T2_0_All`) | `9,914 B` | `7,250,977` (`91.05%`) | `7,291,214` (`91.55%`) |
| `IN 5` | `TREE_W_1(13)` (`sibs_w_B` + fold `13`, 0 Merkle) | `9,239 B` | `6,711,590` (`90.40%`) | `6,710,433` (`90.39%`) |
| `IN 6` | `TREE_PRE(21+M)` (unsharded 21-leaf `RT_PRE` Merkle + fold all `21`) | `7,711 B` | `5,209,559` (`84.00%`) | `5,224,419` (`84.24%`) |
| `IN 7` | `TREE1_0(6+M)` (unsharded 16-leaf Merkle + fold `6` + `T1_0_Lb`) | `7,738 B` | `5,433,426` (`87.31%`) | `5,445,166` (`87.50%`) |
| `IN 8` | `TREE1_1(10)` (`sibs_t1_B` + fold `10`, 0 Merkle) | `7,991 B` | `5,117,401` (`79.64%`) | `5,114,830` (`79.60%`) |
| `IN 9` | `TREE2_0(5+M)` (unsharded 13-leaf Merkle `8,000 B` + fold/eval `5`) | `8,006 B` | `5,428,610` (`84.33%`) | `5,442,009` (`84.53%`) |
| `IN 10` | `TREE2_1(8)` (`sibs_pre_B` + fold/eval `8`, 0 Merkle) | `9,190 B` | `5,400,056` (`73.12%`) | `5,397,593` (`73.09%`) |

### Offline & Prover Verification Summary
- **Rust Test Suite (`cargo test --release`):** `27/27` PASS (24 unit, 3 `wcpu128`), including `16/16` `L1_PLONK` mutations, `Δ^10 == 0` on all 15 variables, `14/14` outer WHIR defect rejections, and `8/8` inner `L0a`/`L0b` + Dual-Half/Libra ZK blinding tests.
- **On-Chain Test Suite (`test-tx.mjs`):** `4/4` Rust parity bit-exact + universal `blob1` / `R` pinning assertions, `24/24` 4-VM real-proof runs PASS (5 Stage 3a proofs, 1 Stage 3B) (`bchStdPatched`, `bchConsPatched`, `bchStd`, `bchCons`), **`55/55` adversarial tampers REJECTED** on both patched VMs (including **2/2 cross-program valid-proof attacks** rejected on all 11 inputs, `exit_code != 0`, 2-buffer `sibPadB` tampers, and `sibPadB` zero-pad malleability).
- **Live BCHN `v29.2.0` Tampers (`node-smoke.mjs`):** **`11/11` REJECTED** under both mempool policy (`testmempoolaccept`) and block consensus (`validateblocktemplate`) for BOTH `rollup` and `fib`, including **Tamper 11: live cross-program attack** (100% valid `fibonacci.elf` proof rejected against `rollup_transfer.elf`-pinned UTXOs, and 100% valid `rollup_transfer.elf` proof rejected against `fibonacci.elf`-pinned UTXOs).

---

## 4. Pinned Artifact Checksums (`--prod`, `onchain/out/`)

| Artifact | Bytes | SHA-256 / Notes |
|---|---:|---|
| `R.hex` (`rollup`) | `120 B` | Bare-P2S locking script (`<= 201 B`) pinning `PROG_HASH_GL16` (`b482a5539baf7951...`) + universal `h0` |
| `blob1.hex` (`CODE_CORE`) | `6,816 B` | `3f31332770f907f02bc847e984aebb3e38c3d960c9cb02ee23114b69db0bbb62` (Stage 3a; the same for all its ELFs) |
| `blob_gkr4.hex` (`GKR4`) | `811 B` | `f8671d09ee027384c39e464c4b25ae748cea55a8e282d5bbf42852198682e56e` |
| `blob_air.hex` (`L1_PLONK_AIR`) | `4,527 B` | `612befed9e5b7d46a3e62d14bf10657a7b5b156d36cc258a2e25176e70bae0d9` |

---

## 5. Reproduction Commands

```bash
cd bch-zk-verifiers/stark/bch-reccpu

# 1. Rust unit, ZK, degree & mutation test suite (27/27 PASS, about 7 min)
cargo test --release --manifest-path prover/Cargo.toml

# 2. Export prod program-pinned bare-P2S locking script (120 B) & compacted CashVM blobs
node onchain/encode.mjs --prod --program rollup
node onchain/encode.mjs --prod --stage 3b --program sha256 --out-dir onchain/out-3b

# 3. Full kernel parity + 4-VM E2E matrix (24/24) + 55 adversarial tampers (55/55, incl. 2/2 cross-program)
# (needs zk-verifier-bench installed next to this repo for its patched libauth, or PATCHED_LIBAUTH=<path>; proofs are in onchain/fixtures)
node onchain/test-tx.mjs

# 4. Live unmodified Bitcoin Cash Node v29.2.0 regtest smoke checks — Stage 3a (447-cycle Full-ZK)
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --program rollup --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --program fib    --prod --token --reps 5

# 5. Live unmodified Bitcoin Cash Node v29.2.0 regtest smoke checks — Stage 3B Phase 1 (up to 6,143 cycles, C & safe Rust #![no_std], Verifiable Compute Non-ZK)
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b --program sha256              --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b --program rust_sha256         --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b --program rust_rollup_compact --prod --token --reps 5

# 6. Live unmodified Bitcoin Cash Node v29.2.0 regtest smoke checks — Stage 3B-P2 (Poseidon2 precompile + 128-bit PQ WOTS+C signed Rust rollup)
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b-p2 --program rust_rollup_p2        --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b-p2 --program rust_rollup_pq_signed --prod --token --reps 5
```

---

## 6. Stage 3B Phase 1: Compiled C & Safe Rust `#![no_std]` Settlement (Same Verifier Design, `95,985 B`)

Stage 3B Phase 1 breaks the `447`-cycle ceiling nearly **14×** (to **`6,143` execution cycles**, in `6,144` rows, `MAX_ROM = 1,024`, `MAX_INIT = 1,024`) while leaving **`prover/src/l1_plonk.rs`, `prover/src/outer_whir_plonk.rs`, `prover/src/l1_plonk_l0a.rs`, and `onchain/tx.mjs` unchanged (`0 B` on-chain growth)** when it was added.

### Architecture & Honest Privacy Classification
- **Inner Prover (`L0B_1TREE_LB9_2R`, `8,192 × 64`, `m0 = 19`, Verifiable Compute / Non-ZK):**
  - Execution window `rows 0..6,143` (`6,144` rows, at most `6,143` cycles) + deterministic `512 × 4 = 2,048`-row in-trace `DM-GL16` boot-hash window (`rows 6,144..8,191`, `is_boot = x[12] * x[11]`), eliminating both `ELF_STREAM` and a separate `Tree_elf` Merkle tree.
  - Row `6,144` (`eq_first_boot`) initializes **capacity lanes `st[11..16] = [DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]`** with rate lanes `st[0..11] = 0` before adding Block-0's `RATE = 11` payload into `st[0..11]` (making additive metadata/ROM cancellation mathematically impossible), hashes all `1,024` ROM + `1,024` RAM init entries across `512` `DM-GL16` permutations, and enforces `t_b[0..5] == PROG_HASH_GL16` on row `8,191`.
  - Adds **`SYSCALL_READ_CTX`** (`ctx[0..4] < 2^56` range-checked & split into 8 `u32` words on `READ_PUB` slots `8..15`) and **`forbid_trap = true`** (`fsys * s1 == 0`, rejecting `UNIMP`/`EBREAK`).
  - 2-round 3-ary `DM-GL16` WHIR: `m0 = 19, lb0 = 10, K = [6, 5], ds = [2], ood = [1], Q = [22, 16], fp = qp = [28, 28], mf = 8` (`a_final[256]`), `cap_d3 = 2` (`cap0[6]` & `cap1[8]` folded up to `rt0`/`rt1` via in-circuit `compress3`, `caps = [0, 0]`, `1,153` verifier perms).
  - **`whir_bits.py` (`zk = False`, `multifold_conservative = True`, `pow <= 28`):** inner `130.9800 b` (`r1_fold_pg`) + outer `L1_PLONK_32K` `128.4413 b` + `2^-188` `fin_sc` batching = **`128.212 bits >= 128.00 bits`** E2E conservative `[BCIKS20]` Johnson.
  - **Honest Privacy Note:** Because `m0 = 19` omits `X_0` trace doubling to fit directly inside the unchanged `32,768`-row `L1_PLONK_32K` circuit (`31,309 / 32,768` prod rows = `95.5%`, `+1,459` spare rows), Stage 3B Phase 1 is **public verifiable compute (Non-ZK)** — ideal for Layer-2 validity rollups, bridges, and verifiable C/Rust software, not private witnesses. Stage 3a (`L0a`, `447` cycles) remains **Full B1–B3 Zero-Knowledge**.
- **Universal On-Chain Artifacts (100% Bit-Identical Across All 3 Binaries):**
  - Universal `RT_PRE`: `0b2dfce01baa2210e0214a6b5bbe0cc42c4b59fe13e52c4452c9e872f74a56d0`
  - Universal `blob1` (`6,816 B`, `h0 = SHA256(blob1)`): `110476119188070bca185f218e5d06db55eb26ce265f344272ba3ad7518f218c`

### Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` Results (`--stage 3b --prod --token --reps 5`)

| Guest ELF (`guests/` & `guests-rs/`) | Lang / Shape | Prod Prove (`pow=28`) | Pinned `PROG_HASH_GL16` (in `120 B` `R`) | Tx Size (`11` in) | `bchStdPatched` Max Op | BCHN `par=1` Block Connect (median of 15) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---|---:|---|---:|---:|---:|---|---|
| **`sha256_preimage.elf`** | Compiled C (`4,810` cyc, `225` ROM, `289` init) | `60.13 s` | `f8b2ad09534ce262...` | **`95,985 B`** | `91.36%` | **`21.21`, `21.73 ms`** (2 runs) | **`11/11` REJECTED** (incl. `rust_sha256` cross-ELF) | `04d273201dbb0a7c...` |
| **`rust_sha256.elf`** | Safe `#![no_std]` Rust (`5,267` cyc, `296` ROM, `360` init) | `79.14 s` | `046596e11fef5405...` | **`95,985 B`** | `91.85%` | **`20.03 ms`** (`19.66–21.35 ms`) | **`11/11` REJECTED** (incl. `sha256` cross-ELF) | `bf284c934731d61e...` |
| **`rust_rollup_compact.elf`** | Safe `#![no_std]` Rust 4-acct/4-tx (`1,539` cyc, `372` ROM/init) | `85.97 s` | `402b0a58b7891d94...` | **`95,985 B`** | `90.95%` | **`21.69 ms`** (`21.34–27.88 ms`) | **`11/11` REJECTED** (incl. `sha256` cross-ELF) | `e4df38ac3bd718f8...` |

### Internal 2-Critic Adversarial Code Review & Regression Coverage
Before finalizing Stage 3B Phase 1, two independent internal audit passes checked `rv32im_air.rs`, `inner_rv32im.rs`, `l1_plonk_l0b.rs`, `guests-rs/`, `main.rs`, and `node-smoke.mjs`, catching and closing:
1. **Block-0 metadata capacity-lane separation:** Moved `[DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]` from rate lanes `st[0..4]` to capacity lanes `st[11..16]` and added wrap-free range checks (`elf_max_addr < 2^32`, `n_elf_init <= 1,024`), defeating additive Block-0 cancellation exploits (`test_boot_hash_block0_capacity_defeats_exploits_a_and_b`).
2. **Honest Non-ZK labeling:** Removed dead pseudo-ZK blinding machinery from `m0 = 19` (reclaiming `+256` cycles and `+1,182` spare `L1_PLONK_32K` rows) and labeled `L0B_1TREE_LB9_2R` explicitly as Non-ZK verifiable compute.
3. **Circuit & CLI hardening:** Pinned all 8 trailing zero-pad lanes of `io_hash_gl16` to `b.zero`, bounded top limbs in 6-limb `dev8` PoW checks (`1 <= bits <= 8`), and threaded `--ctx` into emulation before trace generation.
4. **Full suite:** `27/27` Rust unit & integration tests (`cargo test --release`) + `55/55` `test-tx.mjs` tampers (Stage 3a proofs) + `33/33` live BCHN `v29.2.0` tampers across all 3 binaries PASS. *(No independent review yet.)*

---

## 7. Stage 3B-P2: Native Poseidon2 Precompile (`SYSCALL_POSEIDON2_COMPRESS`) & Post-Quantum `WOTS+C`-Signed Safe Rust Rollups (`95,985 B`)

Stage 3B-P2 adds a native cryptographic hash precompile (`SYSCALL_POSEIDON2_COMPRESS`, `a7 = 4`, `a0 = in_ptr`, `a1 = out_ptr`) inside a companion `8,192 × 64` profile (`InnerProfile::L0B_1TREE_P2`, `use_p2 = true`) by **reusing the existing 4-row `DM-GL16` boot-hash AIR** (`0` new S-boxes, `0` new lookup tables, `0 B` change to `l1_plonk.rs`, `outer_whir_plonk.rs`, `l1_plonk_l0a.rs`, or the CashVM verifier script in `onchain/tx.mjs`). Existing Stage 3a and Stage 3B (`L0B_1TREE_LB9_2R`) profiles and `RT_PRE` commitments remain 100% bit-for-bit unchanged.

### Architecture & `WOTS+C` Cryptographic Parameters
- **Trace partition (`8,192` rows, `m0 = 19`, `DEG_ZC = 9`, Verifiable Compute / Non-ZK):**
  - `rows 0..4,095` (`4,095` RV32IM exec cycles) + `rows 4,096..6,143` (`256 × 8` Poseidon2 precompile rows) + `rows 6,144..8,191` (`512 × 4` boot-hash rows, `MAX_ROM = 1,024`, `MAX_INIT = 1,024`).
  - Each `ECALL(a7 = 4)` hashes `16 × u32` (`64 B`) via hardened `DM-GL16` (`R_F = 8, R_P = 26`, `DOMAIN_GUEST_P2 = 0x5032_4755_0000_0000`) with Davies-Meyer feed-forward on `k = 0..4` (`256`-bit output = `8 × u32`, canonically `< P` split) in **1 RV32IM cycle** and **8 precompile rows**.
  - Strictly supports arbitrary memory overlap (including exact `in_ptr == out_ptr` and partial `shift4` overlap) by executing all 16 RAM reads at `ts_r = 4*clk + 1` before all 8 RAM writes at `ts_w = 4*clk + 2` on `TAG_RAM`.
  - Compiles directly into **`31,671 / 32,768` prod rows (`96.7%`, `+1,097` spare rows)** of unchanged `L1_PLONK_32K`, at **`128.212 bits`** calculated E2E conservative `[BCIKS20]` Johnson (`pow <= 28`, Verifiable Compute / Non-ZK).
- **128-bit Post-Quantum Constant-Sum Winternitz (`WOTS+C`, `guests-rs/src/rollup_p2.rs`):**
  - `w = 16` (`4`-bit nibbles), `L = 36` chains (`144`-bit message digest), constant sum **`S = 360`** -> deterministic **`V = 180` verifier chain hashes** in 100% of signatures; exact antichain size `log2(|C(36, 16, 360)|) = 130.136 bits > 128 bits`.
  - `128`-bit tweakable chains (`DOMAIN_WOTS_CHAIN`, `pk_seed` committed in `cur_pk_root`, `chain_idx`, `step_idx`), **64-bit secret-keyed randomizing salt `(salt0, salt1)`** in `msg_hdr[6..8]` (`>= 128`-bit `EUF-CMA` NIST FIPS 205 Cat 1), key rotation (`cur_pk_root -> next_pk_root` with independent `next_pk_seed`), and live CashToken `CTX` binding via `SYSCALL_READ_CTX`.
- **Universal Stage 3B-P2 On-Chain Artifacts (Bit-Identical Across Both Rust ELFs):**
  - Universal `RT_PRE_3B_P2`: `f5cfa0e06f06185c8ee8254da11035c137857656d9fd0c6876199f54da24a0d8`
  - Universal `blob1` (`6,816 B`, `h0 = SHA256(blob1)`): `357251cc373ecb448724823e707d0b253a03c932441b83d91d9d336854d94a20`

### Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` Results (`--stage 3b-p2 --prod --token --reps 5`)

| Guest ELF (`guests-rs/build/`) | Shape | Prod Prove (`pow=28`) | Pinned `PROG_HASH_GL16` (in `120 B` `R`) | Tx Size (`11` in) | `bchStdPatched` Max Op | BCHN `par=1` Block Connect (`5/5` median) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---|---:|---|---:|---:|---:|---|---|
| **`rust_rollup_p2.elf`** | Safe Rust 8-acct/8-tx Poseidon2 Merkle rollup + `CTX` (`2,326` cyc, `33` P2, `669` ROM) | `61.06 s` | `29002712c4bc1aa3...` | **`95,985 B`** | `90.88%` | **`20.33 ms`** (`18.88–20.70 ms`) | **`11/11` REJECTED** (incl. `rust_rollup_pq_signed` cross-ELF) | `157bbbfaa3d87c01...` |
| **`rust_rollup_pq_signed.elf`** | Safe Rust 8-acct/8-tx Poseidon2 rollup + **128-bit PQ `WOTS+C` (`EUF-CMA`, key rotation, `CTX`)** (`4,013` cyc, `219` P2, `950` ROM) | `66.48 s` | `4477de98ec88fb5d...` | **`95,985 B`** | `90.56%` | **`19.39 ms`** (`18.70–19.81 ms`) | **`11/11` REJECTED** (incl. `rust_rollup_p2` cross-ELF) | `073d219849a33ab3...` |

### Internal 2-Critic Adversarial Code Review & Test Coverage (Stage 3B-P2)
Two internal audit passes reviewed `dm_gl16.rs`, `emu.rs`, `rv32im_air.rs`, `inner_rv32im.rs`, `l1_plonk_l0b.rs`, `guests-rs/src/{abi,rollup_p2}.rs`, `main.rs`, and `onchain/{tx,encode,node-smoke}.mjs`, catching and closing:
1. **Unchanged Stage 3B `RT_PRE` parity:** Restored exact `HEAD` gate emission order in the `!use_p2` path of `l1_plonk_l0b.rs`, pinned `RT_PRE_3B_DEV8_HEX` in unit tests, and re-verified `node-smoke.mjs --stage 3b --program sha256 --dev8` live on BCHN `v29.2.0` (`19.15 ms`).
2. **`WOTS+C` `EUF-CMA` hardening:** Added 64-bit secret-keyed randomizing salt `(salt0, salt1)` into `msg_hdr[6..8]` (0 extra Poseidon2 calls) and independent `next_pk_seed` for key rotation.
3. **Circuit-constraint tamper suite (`with_record_only`):** Expanded to **`34/34`** tampered traces/proofs rejected directly by `verify_l1_plonk_trace_direct`, plus `Δ^{10} == 0` verified across all 13 variables on disjoint + exact-overlap + partial-overlap + inactive P2 traces, `30/30` Rust tests (`0` warnings), and `24/24` `test-tx.mjs` runs + `55/55` tampers PASS. *(No independent external review yet.)*

---

## 8. Stage 5: Full B1–B3 Zero-Knowledge Private Rust + Native Poseidon2 (`L0B_M19_ZK_P2`, `95,985 B`)

Stage 5 upgrades the `m0 = 19` 1-hop architecture to **Full B1–B3 Zero-Knowledge** (`InnerProfile::L0B_M19_ZK_P2`, `4,096 × 64 + X_0`, `LOG_ROWS = 12`, `zk = true`) **while keeping Track 1's native `SYSCALL_POSEIDON2_COMPRESS` precompile** — settling real private `#![no_std]` Rust applications (a 16-level / 65,536-note shielded transfer pool and a 128-bit salted private rollup) directly on unmodified **Bitcoin Cash Node `v29.2.0`** inside the **100%-unchanged `95,985 B` 1-tx CashVM verifier** (`0 B` changed in `l1_plonk.rs`, `outer_whir_plonk.rs`, or `onchain/tx.mjs`).

### Architecture & Full B1–B3 Zero-Knowledge Design
- **Binary-aligned `4,096`-row trace (`m0 = 19`, `DEG_ZC_BOOT = 9`, `whir_bits.py` `zk_ok = True`):**
  - `rows 0..2,047` (`2,048` private RV32IM exec cycles, **4.5×** Stage 3a's `448` cycles) + `rows 2,048..2,559` (`64 × 8` private `SYSCALL_POSEIDON2_COMPRESS` precompile rows) + `rows 2,560..3,071` (`512` B2 blinding rows: `256` 4-quadrant `is_blind_gkr` + `256` independent random `is_blind_scale`) + `rows 3,072..4,095` (`256 × 4` in-trace `DM-GL16` boot-hash rows, `MAX_ROM = 512`, `MAX_INIT = 512`).
  - **B1 (`X_0 = 1` companion half + `4+4+4` block-aligned factored Libra):** `262,144` base-`F` randomizer slots (`73×` hiding margin over `2 × (22×64 + 256 + 64)`), using only `1,479` base-`F` slots for all `9` sumcheck Libra masks (`ZC`, `SH`, `7` GKR4 layers) + `blk = 9` GKR4 child masks.
  - **B2 (4-Quadrant spanning-tree GKR root blinding + 9 AIR equality constraints):** Even `LOG_LEAVES = 16` (`4`-ary GKR4 root, `7` layers, `56` rounds) blinded across all 4 quadrants (`Q1 - Q0 - Q3 - Q2`) via 9 linear `is_blind_gkr` AIR equality constraints (`deg <= 3 << 9`) plus `256 × 64` independent random `is_blind_scale` columns.
  - **B3 (Libra §4.3 Masked-Children ZK-GKR on all 6 internal layers `k = 1..=6`):** Masks `V'_{k+1,c}(x) = V_{k+1,c}(x) + x_0(1 - x_0)m_k[c]` (`deg-9` Round 0, `deg-5` Rounds `1..2k-1`), hands off combined `h_pad_{k+1} = H(g_{k+1}) - M_lin_k` without revealing `M_lin_k`, and blinds Leaf Layer 7 across 64 disjoint B2 rows per `r mod 4` residue — leaving zero unblinded values anywhere in `proof.gkr4`.
  - **Coset-shifted WHIR (`g = 7` on Tree 0, `g_1 = 7^{64}` on Tree 1) + 128-bit per-leaf salts + 256-bit OS CSPRNG (`/dev/urandom`):** Eliminates subgroup `Y^{2^{17}} = ±1` B2 annihilation (`0%` probability) and defaults all CLI proving commands to 256-bit OS entropy (`--seed` optional for deterministic testing).
  - Compiles directly into **`32,260 / 32,768` prod rows (`98.4%`, `+508` spare rows)** of unchanged `L1_PLONK_32K`, at **`128.212 bits`** calculated E2E conservative `[BCIKS20]` Johnson (`130.98 b` inner + `128.441 b` outer, `pow <= 28`, `zk_ok = True`).
- **Universal Stage 5 On-Chain Artifacts (Bit-Identical Across Both Private Rust ELFs):**
  - Universal `RT_PRE_5`: `4497ee0bd1c914e8d8802022bca10144870c3a1299806875450740d97132fae7`
  - Universal `blob1` (`6,816 B`, `h0 = SHA256(blob1)`): `10503565ddf6d4597ad95a55284cde2e7518cdcae4aa0c3d38573d2357d6670f`

### Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` Results (`--stage 5 --prod --token --reps 5`)

| Guest ELF (`guests-rs/build/`) | Private Workload & Witness Hidden (100% Full B1–B3 ZK) | Prod Prove (`pow=28`) | Pinned `PROG_HASH_GL16` (in `120 B` `R`) | Tx Size (`11` in) | `bchStdPatched` Max Op | BCHN `par=1` Block Connect (`5/5` median) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---|---:|---|---:|---:|---:|---|---|
| **`rust_private_pool.elf`** | 16-level (`65,536`-note) Shielded Transfer (`305` ROM, `1,653` cyc, `23` P2): hides `in_val`, `out_val`, `256b` `sk`/`pk`, `128b` blinds, `leaf_idx`, all 16 Merkle siblings; publishes `256b` `merkle_root` + `tx_out_hash(nullifier, cm_out, fee, ctx)` | `68.41 s` | `9d3625caf92245c8...` | **`95,985 B`** | `91.55%` | **`19.57 ms`** (`18.98–20.14 ms`) | **`11/11` REJECTED** (incl. `private_rollup` cross-ELF) | `ef2ebeea651c7f40...` |
| **`rust_private_rollup.elf`** | 128-bit salted Private 4-Acct/4-Tx Poseidon2 Merkle Rollup (`316` ROM, `1,334` cyc, `16` P2): hides all balances, salts, senders, receivers, amounts; publishes `256b` `old_root` + `out_commit(new_root, ctx)` | `74.55 s` | `036b40a9acdad038...` | **`95,985 B`** | `90.98%` | **`19.10 ms`** (`18.71–19.85 ms`) | **`11/11` REJECTED** (incl. `private_pool` cross-ELF) | `d3ddbb90a8345f36...` |

### Internal 2-Critic Adversarial Code Review & Re-Audit Sign-Off (Stage 5)
Two independent internal audit passes reviewed `rv32im_air.rs`, `gkr4_logup.rs`, `inner_rv32im.rs`, `l1_plonk_l0b.rs`, `main.rs`, `guests-rs/src/private_zk.rs`, and `onchain/{test-tx,node-smoke}.mjs`. Round 1 caught and Round 2 signed off on 6 critical/high fixes:
1. Added the 9 linear `is_blind_gkr` Pair A/B/C AIR equality constraints (eliminating ROM/RAM forgery on live buses, verified via GKR-balanced cross-row swap defects `BlindPair{A,B,C}Swap`).
2. Upgraded GKR4 to full **Libra §4.3 masked-children ZK-GKR** across all 6 internal layers (`k = 1..=6`), eliminating Layer 2/3 unblinded `children`.
3. Replaced the hardcoded default seed with 256-bit OS CSPRNG (`/dev/urandom`) via `os_random_seed32()`.
4. Coset-shifted Tree 0 (`g = 7`) and Tree 1 (`g_1 = 7^{64}`), eliminating the `0.54%` subgroup B2 annihilation case with 0 extra PLONK rows.
5. Hardened `rust_private_pool.elf` to full 256-bit `sk`/`pk`/`cm`/`nullifier`/`merkle_root`/`tx_out_hash` + 128-bit blinds (eliminating `2^{32}` truncation attacks) and `rust_private_rollup.elf` with 128-bit per-account blinding salts.
6. **Full suite:** `33/33` Rust tests (`0` warnings), `Δ^{10} == 0` across all 12 row variables, `32/32` Stage 5 `with_record_only` circuit tampers, `24/24` default + Stage 5 `test-tx.mjs` runs, `0 B` diff on frozen `onchain/tx.mjs` / `l1_plonk.rs` / `outer_whir_plonk.rs`, and `22/22` live BCHN `v29.2.0` tampers PASS. *(No independent external review yet.)*

---

## 9. Tier A CashVM Superoptimization: 10-Input Universal Verifier (`94,266 B`, `5,734 B` Headroom)

With zero changes to Rust, proof format, or any universal `RT_PRE` commitment (`0 B` diff in `prover/` and `guests-rs/`), Tier A compresses the universal CashVM verifier (`onchain/tx.mjs`, `l1_plonk_air_cashvm.mjs`, `gkr4_cashvm.mjs`, `outer_kernels_m21.mjs`) from **`95,985 B` (`11` inputs, `91.55%` maxOp)** down to **`94,266 B` (`10` inputs, `89.72%` maxOp)** — expanding guaranteed Stage 4 covenant headroom under `100,000 B` by **`+42.8%`** (`4,015 B -> 5,734 B`), while keeping strict `sizeConstant: true` and `0 B` malleability:

- **On-chain SHA-256 `RC_AT(idx)` (`-1,183 B`) + `blob_air` / `blob_gkr4` dedup (`-377 B`):** Generates all `154` `DM-GL16` Poseidon2 round constants on chain (`SHA256("rec3-dm-gl16-rc-v1" || u32le(idx))[0..8]` LE, `0` rejections across `0..153`, bit-exact with `dm_gl16.rs`), derives `P_PK` multiples from `CODE_CORE`'s `id=2`, and shrinks `blob_air` `4,527 B -> 3,053 B` (`-1,474 B`) and `blob_gkr4` `811 B -> 725 B` (`-86 B`).
- **Surgical hot-loop un-outlining & `11 -> 10` input collapse:** Un-outlines `POW25` & `MK_POW` (`-808k` ops), packs `q1Unique`/`q2Unique` as 3-byte LE with `0x00`-padded `BIN2NUM` (`-29 B`), eliminates `IN 6` (`TREE_PRE`) by placing `Tree_pre` Merkle verification on `IN 7` and `Tree_pre` 21 base-K3 folds on `IN 9`, and replaces unreduced `MULE_RAW` with canonical `MULE_PK` across all leaf-accumulation loops (mathematically eliminating the `~6.7%` `CANON17` sign-bit completeness overflow on random proofs; `20/20` random-seed live-CTX proofs + `3/3` worst-case `(P-1)` tests PASS).
- **Live unmodified BCHN `v29.2.0-07576013c` (`--prod --token --reps 5`, `par=1`, `maxscriptcachesize=0`):**
  - Stage 3B-P2 `rust_rollup_pq_signed`: **`94,266 B`** (`10` in, `R = 120 B`), median **`19.61 ms`**, `89.68%` maxOp, `11/11` tampers REJECTED.
  - Stage 5 `rust_private_pool` (Full ZK): **`94,266 B`** (`10` in, `R = 120 B`), median **`19.47 ms`**, `89.69%` maxOp, `11/11` tampers REJECTED.
  - Stage 5 `rust_private_rollup` (Full ZK): **`94,266 B`** (`10` in, `R = 120 B`), median **`19.46 ms`**, `89.72%` maxOp, `11/11` tampers REJECTED.
  - Default `test-tx.mjs`: `24/24` 4-VM runs + `56/56` tampers + `37/37` Stage 3B tampers PASS; signed off by internal CashVM security critic (`PASS`). *(No independent external review yet.)*

---

## 10. Multi-Chunk Binary-Tree IVC (`L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K`, up to `K = 64` Chunks / `262,080` Cycles)

Multi-chunk binary-tree IVC lifts the single-chunk `6,143`-cycle ceiling to arbitrary-length compiled safe `#![no_std]` Rust binaries up to **`K = 64` chunks (`262,080` RV32IM cycles + `8,192` native Poseidon2 compressions)** at **`>= 128.31 bits`** calculated E2E conservative `[BCIKS20]` Johnson (`pow <= 28`), using a pure 3-tier `L1_PLONK` stack (**zero `WCPU` layers**, ONE `160`-constraint `l1_plonk.rs` AIR across every folding tier) and leaving the existing `94,266 B` 1-tx verifier (`onchain/tx.mjs`, `l1_plonk.rs`, `outer_whir_plonk.rs`) **100% untouched** (zero regressions).

### 3-Tier Pure-`L1_PLONK` Architecture & Exact Row Counts
- **Tier 0 — Leaf Chunk Prover (`L0B_CHUNK_P2`, `8,192 × 64`, `m0 = 19`, Non-ZK, `142.6600 b`):**
  - `rows 0..4,095` (`4,095` RV32IM exec cycles, `C_PAUSED = 61` freeze state) + `rows 4,096..5,119` (`128 × 8` native `SYSCALL_POSEIDON2_COMPRESS`) + `rows 5,120..5,631` (`128 × 4` `STATE_IN` `DM-GL16` hash of `32` regs + `992` RW RAM words) + `rows 5,632..6,143` (`128 × 4` `STATE_OUT` `DM-GL16` hash) + `rows 6,144..8,191` (`512 × 4` `BOOT` ROM + RO `.rodata < 0x0002_0000`).
  - Hardened with degree-1 `addr_j` factoring (`128*blk_hi`, verified `Δ^{10} == 0` across all 13 variables), `state_in_s0 * col[48+j] == 0`, strict `halted_in/halted_out/paused/exit_code` boundary constraints, hardware RO `.rodata` write protection on both stores and `SYSCALL_POSEIDON2_COMPRESS`, and `WRITE_OUT` uniqueness on the single halting transition chunk.
  - WHIR (`3-ary DM-GL16`, 2 rounds): `lb0 = 7, K = [5, 5], ds = [2], Q = [36, 24], cap_d3 = 2, mf = 9, pow = 28` -> **`142.6600 b`**.
- **Tier 1 — Unified Binary Folding Tier (`IVC_PLONK_128K`, `131,072 × (32w + 8p)`, `m_w = 22`, Non-ZK, `140.9800 b`):**
  - Parameterized `l1_plonk.rs` (`LOG_ROWS = 17`, `lb0 = 7, K_w = [5, 4, 4], K_pre = 3, ds = [2, 2], Q = [34, 24, 20], cap_d3 = 3, mf = 8, pow = 28` -> **`140.9800 b`**).
  - **`IVC_LEAF2`:** **`80,134 / 131,072` rows (`61.1%`, `+50,938` spare)** — verifies `2 × L0B_CHUNK_P2`, enforces `L.state_out == R.state_in`, `elf_boot_hash`, `ctx`, `io_in`, `halted` chaining, `io_out` uniqueness, and outputs `DM-GL16`-compressed `node_stmt_hash`.
  - **`IVC_NODE2`:** **`118,273 / 131,072` rows (`90.2%`, `+12,799` spare)** — verifies `2 × IVC_PLONK_128K` (`LEAF2` or `NODE2`), enforces inductive `v_self_hash` pinning on both non-leaf children (`(1 - is_leaf_j) * (child_v_self - v_self) == 0`) and identical state/IO chaining.
- **Tier 2 — On-Chain Root Wrapper (`IVC_ROOT_64K` / `L1_PLONK_64K`, `65,536 × (32w + 8p)`, `m_w = 21`, Non-ZK, `128.3298 b`):**
  - **`IVC_ROOT_64K`:** **`59,498 / 65,536` prod rows (`90.8%`, `+6,038` spare; `59,572 / 65,536` dev8)** — verifies `1 × IVC_PLONK_128K` (`LEAF2` for `K = 2`, `NODE2` for `K ∈ {4, 8, 16, 32, 64}`), anchors `state_in == INIT_STATE_HASH`, `v_self_hash == RT_PRE_NODE2`, `halted_out == 1`, `exit_code == 0`, and emits canonical `128 B` `PubStmt16` (`PROG_HASH_GL16`, `pc_init = 0x0001_0000`, `exit_code`, `io_hash`, live CashToken `CTX`).
  - Outer 2-tree SHA-256 WHIR (`outer_whir_plonk.rs`, `PLONK64_PARAMS`): `LOG_ROWS = 16, M_w = 21, M_pre = 19, LB0 = 10, K = [5/3, 4, 4], ds = [2, 2], H = [26, 25, 23], Q = [21, 16, 14], mf = 8 (256 EFs = 6,144 B), pow = 28` -> **`128.3298 b`**.
  - **Universal `RT_PRE_IVC_PROD`:** `543b647b4f46079f07c3953c1cd86cc6a4ea2f14813053d209c6724e899aee25` (100% bit-for-bit identical across ALL multi-chunk ELFs and ALL `K ∈ {2, 4, 8, 16, 32, 64}`!).

### Calculated E2E Conservative `[BCIKS20]` Johnson Union Bounds (`pow <= 28`)

| Chunks `K` | Max RV32IM Cycles | Max Native Poseidon2 Calls | Proofs in Tree (`L0B + 128K + 64K`) | Calculated E2E Conservative Johnson |
|---:|---:|---:|---|---:|
| `2` | `8,190` | `256` | `2 + 1 + 1` | **`128.3294 bits`** |
| `4` | `16,380` | `512` | `4 + 3 + 1` | **`128.3288 bits`** |
| **`8`** | **`32,760`** | **`1,024`** | **`8 + 7 + 1`** | **`128.3277 bits`** |
| **`16`** | **`65,520`** | **`2,048`** | **`16 + 15 + 1`** | **`128.3253 bits`** |
| `32` | `131,040` | `4,096` | `32 + 31 + 1` | **`128.3206 bits`** |
| **`64`** | **`262,080`** | **`8,192`** | **`64 + 63 + 1`** | **`128.3113 bits`** |

### On-Chain 2-Transaction Atomic CashToken Custody & Permissionless CSV Revert (`onchain/tx-ivc.mjs`)
- **Split Vault vs. Helper Locks (Input-Reordering Immune):**
  - **`R_VAULT` (`61 B <= 75 B` bare-P2S):** Spendable **ONLY** at `INPUTINDEX == 0` (`INPUTINDEX NOT VERIFY`). Enforces all `IN 1..8` carry exact `R_HELPER` and zero CashTokens (`UTXOTOKENCATEGORY == empty`), preventing TX 1 input-reordering vault theft or token burns.
  - **`R_HELPER` (`62 B <= 201 B` bare-P2S):** Spendable **ONLY** at `INPUTINDEX > 0` (`INPUTINDEX 0 GREATERTHAN VERIFY`) and strictly binds `0 UTXOBYTECODE == R_VAULT`.
- **`TX 1` (`80,715 B <= 100,000 B`, `9` inputs, `maxOp = 94.03%–94.65%`, `maxUnl = 9,786 B`):** Spends `R_VAULT` at `IN 0` + `8 × R_HELPER` at `IN 1..8`, verifies all 4 unsharded pruned Merkle trees (`Tree_w H=26`, `Tree_pre H=26`, `Tree1 H=25`, `Tree2 H=23`), all leaf folds, and all `14` `FINAL_EVAL(256)` queries. `TX 1 IN 0 (TX1_HUB)` also evaluates `aux24_w = EVAL_FINAL_MLE(256) * W_final` and `t_val = EVAL_SHIFT_T(r_zc, r_sh)` directly (`89.11%` opCost), computes `commit1 = SHA256("ivc64-t1" || roots96 || SHA256(SHARED) || SHA256(a_final) || outs168)` (where `outs168 = [tw0.S, tw1.S, tp.S, t10.S, t11.S, aux24_w, t_val]`), derives `redeemStage2 = 0x20 || commit1 || push1(61) || R_VAULT || rStage2Suf` (`278 B`; `291 B` w/ `{bindNftCommitment: true}`), and locks all `4` outputs to standard **`35 B` P2SH32** (`0xaa 0x20 || HASH256(redeemStage2) || 0x87`) while preserving exact Vault CashToken + satoshis on `OUT 0` and enforcing zero tokens on `OUT 1..3`.
- **`TX 2` (`31,886 B <= 100,000 B`, `4` inputs, `R_STAGE2 = 35 B` P2SH32, `maxOp = 94.82%–94.83%`, `maxUnl = 9,937 B <= 10,000 B`):** Primary branch (`selector = 1`) spends TX 1's `4` P2SH32 outputs at 0-conf (confirming in the **exact same block**), carries **ONE single `6,144 B` copy of `a_final` split disjointly across its 4 inputs (`1,408 + 256 + 192 + 4,288 = 6,144 B`, `0 B` duplicate ballast)** concatenated once by `HEAD` for `commit1` & Fiat-Shamir `OBS`, pins `PROG_HASH_GL16` inside `redeemStage2`, enforces `exit_code == 0`, verifies `GKR4(L=16)` (`8,280 B`), `L1_PLONK_AIR`, `ZC(16)`, `Shift(16)`, `WHIR R0/R1/R2/Fin(8)`, and binds TX 2's final recipient CashToken outputs via live `CTX`. `sizeConstant: true`, `0 B` malleability.
- **Permissionless `CSV = 6` Revert Path (Anti-Freeze & Anti-Minting-Clone Custody Recovery):** If an attacker broadcasts a forged TX 1 with a fake `commit1` to stall the Vault in `R_STAGE2`, anyone can broadcast a permissionless `632 B` revert transaction (`selector = 0`, `IN 0` only, `TXINPUTCOUNT <= 2`, `TXOUTPUTCOUNT <= 2`, `1 OUTPUTTOKENCATEGORY == empty` when `TXOUTPUTCOUNT == 2` preventing Minting-NFT cloning) after `6` confirmations (`6 OP_CHECKSEQUENCEVERIFY`), restoring exact Vault satoshis + CashToken NFT/FT back to `R_VAULT` with `0` satoshi loss to the Vault.
- **Optional Stateful CashToken NFT Commitment Binding (`{bindNftCommitment: true}`, `+13 B` Pattern A):** Both `tx.mjs` (`R`: `120 B -> 133 B <= 201 B`) and `tx-ivc.mjs` (`redeemStage2`: `278 B -> 291 B`, `R_VAULT` stays `61 B`, `R_STAGE2` stays `35 B` P2SH32) accept `{bindNftCommitment: true}` (default `false` so stateless mode stays bit-exact), adding `0 INPUTBYTECODE 58 SPLIT NIP 40 SPLIT DROP 0 UTXOTOKENCOMMITMENT EQUALVERIFY` (`+13 B`) to bind the spent Vault UTXO's 40-byte CashToken NFT commitment directly to `io_hash_gl16` (`pub96[56..96]`, at offset `2 + 56 = 58` of `0 INPUTBYTECODE`).

### 1-TX vs. 2-TX `L1_PLONK_64K` Mathematical Boundary
Under the conservative `[BCIKS20]` Johnson proximity bound with strict `pow <= 28`, **`101,764 B`** is the true 1-transaction wire floor for `L1_PLONK_64K` across 2-, 3-, and 4-round outer WHIR parameter sweeps (`> 100,000 B` BCH standard tx cap), and eliminating `SHARED` via `fs_seed` challenge re-squeezing pushes total CashVM opCost from `~74.8M` to `~89.2M` ops — exceeding BCH-2026's hard `100 KB` transaction budget (`(100,000 + 41) × 800 ≈ 79.9M` ops). Consequently, the atomic 2-TX architecture (`80,715 B + 31,886 B = 112,601 B`, `0-conf` same-block settlement) is the genuine mathematical boundary for `L1_PLONK_64K` under conservative `[BCIKS20]` Johnson until tighter formally verified Reed–Solomon proximity bounds (`better.codes` / `DKT26`) land.

### Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` Results (`onchain/node-smoke-ivc.mjs --prod --token --reps 5`)

| Safe Rust `#![no_std]` Guest ELF | Workload | `K` / Cycles / P2 / ROM | Prod Prove (`pow=28`) / Peak RSS | Pinned `PROG_HASH_GL16` (in `278 B` `redeemStage2`) | Atomic 2-TX Size (`9+4 = 13` in) | `bchStdPatched` Max Op (TX1 / TX2) | BCHN `par=1` 1-Block Connect (`5/5` median) | Live Tampers + CSV=6 Revert (Policy + Consensus) |
|---|---|---|---:|---|---:|---:|---:|---|
| **`rust_rollup_pq_32tx.elf`** | 32-tx / 16-acct Poseidon2 Merkle Rollup + **4 independent 128-bit PQ `WOTS+C` (`EUF-CMA`, key-rotating, `CTX`)** committee sigs | `K = 8` / `16,367` cyc / `840` P2 / `849` ROM | `1,357.2 s` (`352.7 s` precomp + `1,004.5 s` prove) / `7.44 GiB` | `3572a723d4e01456...` | **`80,715 B + 31,886 B = 112,601 B`** (`0-conf` same-block!) | `94.03%` / `94.82%` | **`22.59 ms`** (`22.10–23.52 ms`) | **`18/18` REJECTED** + CSV=6 Revert MINED |
| **`rust_spv_header_chain.elf`** | **4-Header Bitcoin/BCH Double-SHA-256 PoW SPV Chain Verifier** (real FIPS 180-4 `dSHA256`, `prevBlockHash`, `nBits` PoW, monotonic `nTime`, live `CTX`) | `K = 16` / `61,229` cyc / `3` P2 / `808` ROM | `2,579.1 s` (`340.5 s` precomp + `2,238.6 s` prove) / `6.49 GiB` | `7215e1483391d319...` | **`80,715 B + 31,886 B = 112,601 B`** (`0-conf` same-block!) | `94.65%` / `94.83%` | **`26.37 ms`** (`23.10–29.70 ms`) | **`18/18` REJECTED** + CSV=6 Revert MINED |

*(Note: Proving times include the one-time universal static `Prod128` precomputation `~340–353 s` and ran politely at `RAYON_NUM_THREADS=8..12` while other builds ran concurrently on the host; all node runs are on a local regtest network mined past `CSVHeight = 576`; security bounds are calculated protocol soundness only and have not had an independent external audit.)*
