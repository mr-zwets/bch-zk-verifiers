# Stage 3 (`REC3-RV32IM-v1`) — Post-Quantum Recursive `RV32IM` ELF Settlement on Bitcoin Cash (BCH-2026)

## Executive Summary

Stage 3 (`REC3-RV32IM-v1`) proves and natively settles **real compiled RISC-V (`RV32IM`) ELF binaries** (`rollup_transfer.elf`, `fibonacci.elf`) on **unmodified Bitcoin Cash (BCH-2026 / Upgrade 12)** at **128.63-bit conservative `[BCIKS20]` Johnson soundness** in **one single block**, using a **3-transaction chained CashTokens `TCAT` capability-progression covenant (`TX 1 -> TX 2 -> TX 3`)** with **zero dummy padding**, **zero malleability**, and **three 70 B bare-P2S locking scripts (`<= 201 B`)** with **zero hash cycle**.

| Metric | Measured (`PROD`, 128.63b Johnson) | BCH-2026 Limit | Status |
|---|---|---|---|
| End-to-End Provable Soundness | **128.63 bits** (Inner `131.48b` + Outer `128.84b`) | `>= 128.00 bits` | PASS |
| Outer Recursive AIR | `770` constraints on `8,192 x 64` (`OUTER_N_NEXT=32`, `DEG_ZC=9`) | Bit-exact vs Rust `parity.air_v` | PASS |
| Bare-P2S Locking Bytecodes | `R_tx1 = 70 B`, `R_tx2 = 70 B`, `R_tx3 = 70 B` | `<= 201 B` | PASS |
| **`TX 1`** (`12` inputs) | **`89,988 B`** (`maxUnl = 9,495 B`, `maxOp = 98.18%`, `maxHash = 36.6%`) | `<= 100,000 B`, `<= 10,000 B`, `< 100%` | PASS |
| **`TX 2`** (`9` inputs) | **`66,164 B`** (`maxUnl = 9,990 B`, `maxOp = 97.47%`, `maxHash = 81.5%`) | `<= 100,000 B`, `<= 10,000 B`, `< 100%` | PASS |
| **`TX 3`** (`8` inputs) | **`69,286 B`** (`maxUnl = 9,938 B`, `maxOp = 99.08%`, `maxHash = 15.7%`) | `<= 100,000 B`, `<= 10,000 B`, `< 100%` | PASS |
| Total Chained Settlement | **`225,438 B`** (`29` inputs across `3` chained 0-conf txs in **1 block**) | `<= 3 x 100,000 B` | PASS |
| Dummy Padding / Malleability | **`0 B` dummy padding**, **`0 B` malleability** (`sizeConstant: true`) | `0 B` | PASS |
| 4-VM Real-Proof Matrix | **`5/5` chains x `3` txs x `4` VMs = `580/580` input checks PASS** | `100%` across `bchStd`, `bchCons`, `bchStdPatched`, `bchConsPatched` | PASS |
| Adversarial Tamper Suite | **`54/54` (`test-tx.mjs`) + `13/13` live BCHN `v29.1.0` REJECTED** | `100%` script rejection | PASS |
| Live Unmodified BCHN `v29.1.0` (`--prod --token`) | **`225,438 B` (3-tx 0-conf chain in 1 block), `45.34 ms` (`rollup`) / `45.69 ms` (`fib`)** | `<= 3 x 100 KB`, `par=1` | **PASS** |

---

## 1. Unforgeable Stateless `TCAT` CashTokens Capability-Progression Architecture

Because CashVM has no `OP_PARENTTX`, a plain bare-P2S multi-tx handoff would allow an attacker to bypass `TX 1` or `TX 2` by funding `R_tx2` or `R_tx3` directly from a P2PKH wallet. Stage 3 closes this completely using a **strict monotonic CashTokens capability-progression covenant** (`0x02` minting baton -> `0x01` mutable ticket -> `32 B` immutable ticket -> **burned**) with **zero hash cycle**:

1. **Zero-Cycle Compilation Order:**
   - Compile `R_tx3(TCAT)` (`70 B`) first.
   - Compile `R_tx2(TCAT, R_tx3)` (`70 B`) second, pinning `R_tx3` inside `CODE_CORE_TX2`.
   - Compile `R_tx1(TCAT, R_tx2)` (`70 B`) third, pinning `R_tx2` inside `CODE_CORE_TX1`.
2. **Genesis (`TCAT` Mint):**
   - Spends a single `vout=0` outpoint to mint ONE perpetual `TCAT || 0x02` minting baton (`amount = 0`, `commitment = 0x`, `1,000 sats`) locked to `R_tx1`.
3. **`TX 1` (`R_tx1`, `12` inputs, `89,988 B`):**
   - **Inputs:** `IN 0` requires `UTXOTOKENCATEGORY(0) == TCAT || 0x02`, `amount == 0`, `commitment == 0x`; `IN 1..11` require `UTXOTOKENCATEGORY(i) == 0x`.
   - **Verification:** Runs `CHK_IC` (canonical check on `InnerChalRv32`, `5,069 B`), `RV32_EVAL` (direct CashVM RV32IM AIR + Leaf), `INPUB_A/B`, `P3_PREP` (`preEq37`, `preOutMe`), `PRE_EQ8`, `PRE_W`, `PRE_SP`, `ROM0`, `P2a`, `P3_1`, `P3_3`, and full `TREE-0` (`23` leaves across `IN 10` & `IN 11`).
   - **State Commitment (`H_1`):** Commits `SHA256("rec3-tx1-v1" || pubStmt_180B || hIc || hOe || rZc_312B || alphaAir_24B || p2a || p3_1 || p3_3 || rom0 || eqGkr || inpubP3b || t0Sum48 || hT0Params || hPreEq37 || hPreOutMe || hWBlob || hSpBlob)`.
   - **Outputs:** `OUT 0` preserves exact `R_tx1` + `TCAT || 0x02` + `amount == 0` + `commitment == 0x` + `OUTPUTVALUE(0) == UTXOVALUE(0)`; `OUT 1` enforces `R_tx2` + `TCAT || 0x01` (exact `33 B` mutable) + `amount == 0` + `commitment == H_1` + `OUTPUTVALUE(1) >= 1,000`; `OUT >= 2` forbids category `TCAT`.
4. **`TX 2` (`R_tx2`, `9` inputs, `66,164 B`):**
   - **Inputs:** `IN 0` requires `UTXOTOKENCATEGORY(0) == TCAT || 0x01` (exact `33 B` mutable), `amount == 0`, and verifies `H_1 == UTXOTOKENCOMMITMENT(0)`; `IN 1..8` require `UTXOTOKENCATEGORY(i) == 0x`.
   - **Verification:** Runs `ROM1`, `INIT`, `P3_2`, `P3_4`, `P3_5`, `P3_6`, `P3_7`, and `TREE-1p0` (first `8` leaves of `TREE-1`).
   - **State Commitment (`H_2`):** Commits `SHA256("rec3-tx2-v1" || pubStmt_180B || hIc || hOe || rZc_312B || alphaAir_24B || p2 || p3_1to7 || t0Sum48 || hT0Params || t1_0.out48 || hT1Params || hPreEq37 || hPreOutMe)`.
   - **Outputs:** `OUT 0` enforces `R_tx3` + `TCAT` (exact `32 B` immutable) + `amount == 0` + `commitment == H_2` + `OUTPUTVALUE(0) >= 1,000`; `OUT >= 1` forbids category `TCAT`.
5. **`TX 3` (`R_tx3`, `8` inputs, `69,286 B`):**
   - **Inputs:** `IN 0` requires `UTXOTOKENCATEGORY(0) == TCAT` (exact `32 B` immutable), `amount == 0`, and verifies `H_2 == UTXOTOKENCOMMITMENT(0)`; `IN 1..7` forbid category `TCAT` (allowing a separate-category settlement CashToken NFT+FT on `IN 1`!).
   - **Verification:** Runs full outer WHIR Fiat-Shamir + PoW + Deg-9 Zerocheck + Deg-2 Shift Sumcheck + Rounds 0/1/2 + Final MLE + `P0a`, `P0b`, `P1a`, `P1b`, `P3_8`, `TREE-2` (all `13` leaves in 1 shard), `TREE-1p1` (remaining `8` leaves) + `HORNER(64)`, verifies `eq(tau, rZc) * (P0 + P1 + P2 + P3) == zc_claim`, **burns `TCAT`** (ALL outputs `0..TXOUTPUTCOUNT-1` forbid category `TCAT`), and enforces `PubStmtBytes[148..180] == HFN_CTX()`!

**Security Properties Proven by Construction & Tested Adversarially:**
- **No P2PKH ticket forgery** at `R_tx2` or `R_tx3` (requires `TCAT || 0x01` or `TCAT` immutable minted exclusively by `R_tx1`'s baton).
- **No step-skipping** (`TX 1`'s `33 B` `0x01` ticket is rejected by `TX 3`, which requires exact `32 B` immutable `TCAT`).
- **No replay / ticket retention** (`TX 3` enforces ZERO outputs carry `TCAT`, permanently burning the ticket).
- **No Vault contention** during `TX 1` and `TX 2` (`TX 3` has `~30.7 KB` free under `100 KB` for Stage 4 application covenants!).

---

## 2. Per-Input Size & Op-Cost Tables (`PROD`, `rollup_transfer.elf`, CashToken NFT+FT, `bchStdPatched`)

### `TX 1` — `89,988 B`, `12` Inputs, `R_tx1 = 70 B`, `fee = 109,000 sats` (`1.211 sat/B`)

| Input | Role | Unlocking (B) | Op-Cost | Budget | Op % | Hash % | Status |
|---:|---|---:|---:|---:|---:|---:|---|
| 0 | `TX1_HEAD + CHK_IC + P3_PREP` | `3,802` | `2,794,936` | `3,074,400` | `90.91%` | `36.6%` | PASS |
| 1 | `CC1 + INPUB_A + P3_1` | `9,495` | `7,422,324` | `7,628,800` | `97.29%` | `6.5%` | PASS |
| 2 | `RV32_EVAL` (AIR + Leaf) | `8,824` | `6,896,025` | `7,092,000` | `97.24%` | `5.1%` | PASS |
| 3 | `INPUB_B` | `7,011` | `5,154,369` | `5,641,600` | `91.36%` | `3.5%` | PASS |
| 4 | `PRE_EQ8` | `4,988` | `3,792,947` | `4,023,200` | `94.28%` | `10.5%` | PASS |
| 5 | `PRE_W` | `6,851` | `5,226,692` | `5,513,600` | `94.80%` | `7.7%` | PASS |
| 6 | `PRE_SP` | `6,414` | `4,524,214` | `5,164,000` | `87.61%` | `8.2%` | PASS |
| 7 | `ROM0` (`P2bc` mode 0) | `9,302` | `7,338,570` | `7,474,400` | `98.18%` | `5.7%` | PASS |
| 8 | `P2a` | `8,710` | `6,764,031` | `7,000,800` | `96.62%` | `4.6%` | PASS |
| 9 | `P3_3` (PubSqz + GKR L0) | `6,147` | `4,727,657` | `4,950,400` | `95.50%` | `9.2%` | PASS |
| 10 | `TREE-0p0` (`12` leaves) | `9,153` | `7,055,299` | `7,355,200` | `95.92%` | `13.6%` | PASS |
| 11 | `TREE-0p1` (`11` leaves) | `8,506` | `6,575,457` | `6,837,600` | `96.17%` | `13.8%` | PASS |
| **Total** | **`12` inputs** | **`max 9,495`** | **`68,272,521`** | **`71,756,000`** | **`max 98.18%`** | **`max 36.6%`** | **12/12 PASS** |

### `TX 2` — `66,164 B`, `9` Inputs, `R_tx2 = 70 B`, `fee = 80,000 sats` (`1.209 sat/B`)

| Input | Role | Unlocking (B) | Op-Cost | Budget | Op % | Hash % | Status |
|---:|---|---:|---:|---:|---:|---:|---|
| 0 | `TX2_HEAD + H_1 + H_2` | `1,255` | `899,911` | `1,036,800` | `86.80%` | `81.5%` | PASS |
| 1 | `CC2 + P3_7` (SH/WHIR) | `6,062` | `4,440,500` | `4,882,400` | `90.95%` | `8.7%` | PASS |
| 2 | `ROM1` (`P2bc` mode 1) | `9,990` | `7,597,761` | `8,024,800` | `94.68%` | `4.9%` | PASS |
| 3 | `INIT` (`P2bc` mode 2) | `9,705` | `7,599,195` | `7,796,800` | `97.47%` | `5.1%` | PASS |
| 4 | `P3_2` (Init + PubAbs) | `7,559` | `5,741,378` | `6,080,000` | `94.43%` | `7.0%` | PASS |
| 5 | `P3_4` (GKR SC 36 rds) | `9,430` | `7,178,154` | `7,576,800` | `94.74%` | `5.6%` | PASS |
| 6 | `P3_5` (GKR Child 6L) | `6,414` | `4,930,714` | `5,164,000` | `95.48%` | `8.2%` | PASS |
| 7 | `P3_6` (ZC Init/SC/Trm) | `9,076` | `7,017,896` | `7,293,600` | `96.22%` | `5.8%` | PASS |
| 8 | `TREE-1p0` (`8` leaves) | `6,130` | `4,613,490` | `4,936,800` | `93.45%` | `14.9%` | PASS |
| **Total** | **`9` inputs** | **`max 9,990`** | **`50,018,999`** | **`52,792,000`** | **`max 97.47%`** | **`max 81.5%`** | **9/9 PASS** |

### `TX 3` — `69,286 B`, `8` Inputs, `R_tx3 = 70 B`, `fee = 83,000 sats` (`1.198 sat/B`)

| Input | Role | Unlocking (B) | Op-Cost | Budget | Op % | Hash % | Status |
|---:|---|---:|---:|---:|---:|---:|---|
| 0 | `TX3_HEAD + SHIFT_T + CTX + BURN` | `8,358` | `6,443,127` | `6,719,200` | `95.89%` | `14.6%` | PASS |
| 1 | `CC3 + HORNER32 + W0 + P3_8` | `8,504` | `6,592,286` | `6,836,000` | `96.43%` | `7.1%` | PASS |
| 2 | `P0a` (Poseidon2 Rows 0–1) | `9,938` | `7,797,409` | `7,983,200` | `97.67%` | `4.8%` | PASS |
| 3 | `P0b` (Poseidon2 Rows 2–4) | `8,128` | `6,442,852` | `6,535,200` | `98.59%` | `6.1%` | PASS |
| 4 | `P1a` (Inner Tree 0) | `9,142` | `7,252,767` | `7,346,400` | `98.73%` | `4.5%` | PASS |
| 5 | `P1b` (Inner Tree 0 Root + Tree 1) | `8,890` | `7,079,407` | `7,144,800` | `99.08%` | `4.8%` | PASS |
| 6 | `TREE-2` (`13` leaves, 1 shard) | `8,889` | `7,016,388` | `7,144,000` | `98.21%` | `15.5%` | PASS |
| 7 | `TREE-1p1` (`8` leaves) + `HORNER64` | `6,997` | `5,533,655` | `5,630,400` | `98.28%` | `14.3%` | PASS |
| **Total** | **`8` inputs** | **`max 9,938`** | **`54,157,891`** | **`55,339,200`** | **`max 99.08%`** | **`max 15.5%`** | **8/8 PASS** |

---

## 3. Compiled On-Chain Artifacts (`onchain/out/*.hex`, `PROD`, Default `TCAT`)

Exported via `node onchain/encode.mjs --prod`:

| Artifact | Size (B) | SHA-256 Digest |
|---|---:|---|
| `R_tx1.hex` | `70` | `h0 = 82634fc37ed3568c79856d786a57fae227a8fd8279293f9fe3ec8ad6c88b997f` |
| `R_tx2.hex` | `70` | `h0 = 03b68272c54f108166031f9e4d65e38c7367fd1f923cc2a0f5502afb5645875a` |
| `R_tx3.hex` | `70` | `h0 = dd440882bd365c138cee35f1de36bbe0f63f7220bb63f9596f6d433a91f842d0` |
| `code_core_tx1.hex` | `7,185` | Pinned in `R_tx1` (`12` inputs) |
| `code_core_tx2.hex` | `6,059` | Pinned in `R_tx2` (`9` inputs) |
| `code_core_tx3.hex` | `8,379` | Pinned in `R_tx3` (`8` inputs) |
| `blob_airK.hex` | `3,200` | `44e656bfbaef8bb2a8df06d3587e45a284300ca95811483467c5af111e29847c` |
| `blob_p0a.hex` | `3,517` | `05df90c234755088fd29585c3ac9afe3f0aee5862b6de0c7e7ed4a5b4ca52fa2` |
| `blob_p0b.hex` | `4,108` | `4ac65f51691b26186b3d7e453c110b333355f08df8df154d30075f26fd6e9fcb` |
| `blob_p1a.hex` | `1,531` | `f595bcbb6e6c15905d99235fc5aed68b8e8eb0f44b82bc0c274398477a79edd0` |
| `blob_p1b.hex` | `1,878` | `4a11309444a6d721850bf29106ebbc4d7add2c00b991b900a0a2121136dd2f3e` |
| `blob_p2a.hex` | `2,412` | `a72b3a91a5fbdae456a61c929576491d10249772db49aa38aa88b3577cd2534f` |
| `blob_p2bc.hex` | `6,411` | `7d0843732ebaa0855705d5cae94644c552358e7a0a00ea0e79e30db36bfa6207` |
| `blob_p3a.hex` | `7,556` | `c03839f184108156cff25ec04d1dad8fe3fa5676b1f1e7b11d0486a38aecb5e9` |
| `blob_p3b.hex` | `7,636` | `6389dd67de44991a0bb495de212447d3d07145472e0958d0cbc37ed2e4730318` |
| `blob_rv32Air.hex` | `4,181` | `cc1d9794a64e64678f828d7755c6bb1d3f6cffc5010a90ac443a66f1520f688c` |
| `blob_rv32Leaf.hex` | `2,116` | `185b88f606ba89cde84a629e11179d8465325dd0a6967a8a6967af8684a298df` |
| `blob_pubRow.hex` | `712` | `d2dc1400e2a3ca5446c1287be2ce7e76392cb70966d9b46222fc22b7eb5f7e50` |
| `blob_inpubA.hex` | `1,799` | `e175bbd7e5f42e539a9d7ad081f3edb0a47881f60c1931fc918b9a38aab2f581` |
| `blob_inpubB.hex` | `520` | `0f444ce66892ea481a6222544a4558491288b60455df78e5d81c31bcf5b54a9d` |

---

## 4. Verification Matrix & Adversarial Test Results

### 4.1 Real-Proof 4-VM Matrix (`node onchain/test-tx.mjs`)

| Fixture | Guest ELF | Mode | Outputs | `TX 1` (B / maxOp) | `TX 2` (B / maxOp) | `TX 3` (B / maxOp) | 4 VMs (`29` in) |
|---|---|---|---|---:|---:|---:|---|
| `rollup DEV8 1-out-tok` | `rollup_transfer.elf` | `pow=8` | 1-out NFT+FT | `89,988` (`98.2%`) | `66,349` (`97.4%`) | `69,488` (`98.7%`) | **4/4 PASS** |
| `fib DEV8 1-out-tok` | `fibonacci.elf` | `pow=8` | 1-out NFT+FT | `89,988` (`98.2%`) | `66,349` (`97.5%`) | `69,488` (`98.7%`) | **4/4 PASS** |
| `rollup DEV8 2-output` | `rollup_transfer.elf` | `pow=8` | 2-out (NFT+FT + BCH) | `89,988` (`98.2%`) | `66,349` (`97.5%`) | `69,522` (`98.7%`) | **4/4 PASS** |
| `rollup PROD 1-out-tok` | `rollup_transfer.elf` | **`prod` (`128.63b`)** | 1-out NFT+FT | `89,988` (`98.2%`) | `66,164` (`97.5%`) | `69,286` (`99.1%`) | **4/4 PASS** |
| `fib PROD 1-out-tok` | `fibonacci.elf` | **`prod` (`128.63b`)** | 1-out NFT+FT | `89,988` (`98.2%`) | `66,164` (`97.4%`) | `69,286` (`99.0%`) | **4/4 PASS** |

- **CashVM Kernel Unit Tests:** `6/6` PASS (`FOLD_T0_BASE_K5`, `FOLD_EXT_K4`, `PACK_FP + FINAL_EVAL`, `EVAL_FINAL_MLE`, `EVAL_SHIFT_T_13`, `EVAL_W0_REC`).
- **Rust Outer AIR 770-Constraint Parity:** `5/5` real proofs **100% bit-exact** against Rust `parity.air_v`.
- **Adversarial Tamper Suite (`test-tx.mjs`):** **`54/54` REJECTED** on both `bchStdPatched` & `bchConsPatched`:
  - `25/25` `TCAT` capability-progression & burn attacks (forged P2PKH tickets at `R_tx2` & `R_tx3`, step-skip `0x01 -> TX 3`, unburned `TCAT` in `TX 3`, baton drain/downgrade/theft, wrong locks, dust `< 1,000`, wrong `H_1`/`H_2`, extra `TCAT` outputs, worker token smuggling).
  - `9/9` `CTX` & `PubStmtBytes` attacks (output value, NFT commitment, extra output, `PROG_HASH_GL16`, `pc_init`, `exit_code`, `pub_in`, `pub_out`, reserved padding byte).
  - `20/20` pinned code blob, `INNER_CHAL`, outer WHIR, Merkle sibling, zero-pad (`0 B` malleability), and cross-tx intermediate attacks.

### 4.2 `node-smoke.mjs --dry-run` Results (`PROD` + CashTokens NFT+FT)

- `node onchain/node-smoke.mjs --program rollup --prod --token --dry-run`: **PASS** (`Genesis 298 B`, `Funding 2,509 B`, `TX 1 89,988 B`, `TX 2 66,164 B`, `TX 3 69,286 B`, `13/13` tampers REJECTED on `bchStdPatched` & `bchConsPatched`).
- `node onchain/node-smoke.mjs --program fib --prod --token --dry-run`: **PASS** (`Genesis 298 B`, `Funding 2,509 B`, `TX 1 89,988 B`, `TX 2 66,164 B`, `TX 3 69,286 B`, `13/13` tampers REJECTED on `bchStdPatched` & `bchConsPatched`).

---

## 5. Live Unmodified BCHN `v29.1.0` Regtest Verification (Host Execution)

> **PASSED 100%** on stock `Bitcoin Cash Node Daemon version v29.1.0-b31ed10b4` (`regtest`, `-acceptnonstdtxn=0`, `upgrade12activationheight=0`, `par=1`, `maxscriptcachesize=0`, `minrelaytxfee=1000 sat/kB`).

| Check | `rollup_transfer.elf` (`--prod --token`) | `fibonacci.elf` (`--prod --token`) |
|---|---|---|
| Bare-P2S policy probe (`201 B` allowed / `202 B` rejected) | **PASS** (`64: scriptpubkey` at `202 B`) | **PASS** (`64: scriptpubkey` at `202 B`) |
| `TCAT` Genesis (`db0613b9...`) + Worker Funding mined | **PASS** (`TCAT \|\| 0x02` locked to `70 B` `R_tx1`) | **PASS** (`TCAT \|\| 0x02` locked to `70 B` `R_tx1`) |
| 0-conf `TX 1 -> TX 2 -> TX 3` mempool & **1-block mine** | **PASS** (`89,988 + 66,164 + 69,286 = 225,438 B`; `txids 82bb623d... / bbebc306... / 05c53884...`) | **PASS** (`89,988 + 66,164 + 69,286 = 225,438 B`; `txids 48a0fbe9... / e49f3bec... / c71fa347...`) |
| Fresh-UTXO `validateblocktemplate` (`5` reps, `par=1`, `29` txins) | **PASS — `45.34 ms` median** (`45.20–45.53 ms`, wall `49.08 ms`) | **PASS — `45.69 ms` median** (`45.22–47.06 ms`, wall `49.25 ms`) |
| Fresh-UTXO `submitblock` 1-block connect | **PASS** (`ACCEPTED` at height `110`, `2efe38e9...`) | **PASS** (`ACCEPTED` at height `110`, `76423149...`) |
| Live-UTXO `13/13` tampers (policy + consensus script failures) | **13/13 REJECTED** (`OP_EQUALVERIFY` / `OP_NUMEQUALVERIFY` / `OP_VERIFY` + `blk-bad-inputs`) | **13/13 REJECTED** (`OP_EQUALVERIFY` / `OP_NUMEQUALVERIFY` / `OP_VERIFY` + `blk-bad-inputs`) |

### 5.2 Three-Tier BCH Comparison (`Standard` vs. `Consensus-Valid Nonstandard` vs. `bch-spec`)

Same `128.63`-bit conservative `[BCIKS20]` Johnson `REC3-RV32IM-v1` proof (`rollup_transfer.elf` & `fibonacci.elf`, `--prod --token`, `0` ELF bytes on L1, `0 B` dummy padding, `0 B` malleability) measured across all three BCH limit tiers:

| BCH Tier | Txs | Inputs | Total Size | Lock `R` | `TCAT`? | Live BCHN `v29.1.0` / VM Result |
|---|---:|---:|---:|---:|---|---|
| **Standard today (`<= 100 KB` relay, `10 KB` in)** | `3` (1 block) | `29` | **`225,438 B`** | `70 B` × 3 | Yes | **LIVE BCHN `v29.1.0`:** 0-conf relay & 1-block mine, `45.34 ms` (rollup) / `45.69 ms` (fib), `13/13` tampers rejected |
| **Nonstandard today (`<= 1 MB` consensus, `10 KB` in)** | **`1`** | **`26`** | **`222,085 B`** | **`72 B`** | **None** | **LIVE BCHN `v29.1.0`:** `-acceptnonstdtxn=0` rejects ONLY `"64: tx-size"`; consensus `submitblock` ACCEPTED in **`49.38 ms`** (rollup) / **`46.81 ms`** (fib), `10/10` live tampers rejected (`blk-bad-inputs`); `-acceptnonstdtxn=1` relays & mines (`txids ef5a9a0e... / 2e6806ba...`) |
| **`bch-spec` (`100 KB` inputs, `base=10,000`)** | **`1`** | **`7`** | **`148,411 B`** (`-34.2%`) | **`70 B`** | **None** | **Patched `createVirtualMachineBchSpec(false)`:** `7/7` PASS (`95.85%`, max `97.75%`), `13/13` tampers rejected *(under `TXv5 base=41`, `800 ops/B` density floor is `208.7 KB`)* |

---

## 6. Reproduction Commands

```bash
cd bch-zk-verifiers/stark/recursive-rv32im

# 1. Compile & export PROD locking bytecodes + pinned blobs into onchain/out/*.hex
node onchain/encode.mjs --prod

# 2. Run full 4-VM E2E matrix + 6 kernel units + 5 Rust parity checks + 54 adversarial tampers
node onchain/test-tx.mjs

# 3. Offline dry-run smoke checks (PROD + CashToken NFT/FT)
node onchain/node-smoke.mjs --program rollup --prod --token --dry-run
node onchain/node-smoke.mjs --program fib    --prod --token --dry-run

# 4. Live unmodified BCHN v29.1.0 regtest smoke checks — Standard 3-Tx TCAT (1 block + 13 live tampers)
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke.mjs --program rollup --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke.mjs --program fib    --prod --token --reps 5

# 5. Live unmodified BCHN v29.1.0 regtest smoke checks — 1-Tx Consensus-Valid Nonstandard (222.1 KB, 26 inputs, 10 live tampers)
node onchain/test-nonstd.mjs
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke-nonstd.mjs --program rollup --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke-nonstd.mjs --program fib    --prod --token --reps 5

# 6. Proposed bch-spec (100 KB per-input limit) 1-Tx measurement (148.4 KB, 7 inputs, 13 tampers)
node onchain/test-bchspec.mjs
```
