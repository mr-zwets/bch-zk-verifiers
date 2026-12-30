# Stage 4: Prover-Agnostic BCH-2026 CashTokens Rollup Vault & Bridge Covenant

End-to-end validity-rollup L1 bridge architecture on unmodified **Bitcoin Cash (BCH-2026 / Upgrade 12)**, completely decoupled from the underlying validity prover via a **32-byte CashToken `ProofTicket` NFT**. Any verifier that can mint a `verifierCat` immutable NFT with commitment `ticketDigest` into `ProofTicketGate` can settle batches against `RollupVault` with zero changes to the custody contracts.

## Architecture Overview

### 1. Prover-Agnostic Custody Layer (`contracts/`, CashScript Speedrun `#27` structs + `cashcheck` Z3)
Four CashScript Speedrun contracts form a closed CashTokens covenant system:
- **`RollupVault.cash`** (`1,796 B` CashIR / `3,542 B` stock; `4,002 B` P2SH32 redeemScript): Holds the singleton mutable `vaultCat` NFT carrying the 104-byte `VaultState` struct (`version`, `mode`, `batchId`, `l2StateRoot`, `exitRoot`, `reserved`, `claimedMask`, `claimedPad`) plus all bridged BCH (`>= 2,000` sat dust floor). Exposes 4 paths:
  - `settleBatch(...)` — consumes a 32-byte `ProofTicket` NFT at `IN 1` (burned automatically), sweeps up to `4` `DepositInbox` + `2` `ForcedExitQueue` UTXOs, pays up to `6` P2PKH withdrawals, emits a 46-byte `OP_RETURN` DA beacon (`BCHRLP1 || 0x01 || oldBatchId || sha256(daBlob)`), and advances `batchId -> batchId + 1`.
  - `enterEscapeByCensorship(...)` — permissionlessly flips `mode = 0 -> 1 (ESCAPE)` if any valid `ForcedExitQueue` UTXO remains unincluded for `T_FORCE_EXIT = 144` blocks (~24h), refunding the user's `200,000` sat bond.
  - `enterEscapeByInactivity()` — permissionlessly flips `mode = 0 -> 1` if the vault is idle for `T_INACTIVITY_ESCAPE = 4,320` blocks (~30d).
  - `escapeWithdraw(...)` — permissionless 3-`OP_SHA256` depth-2 paired-leaf Merkle payout in `ESCAPE` mode for all 8 accounts (including Sequencer `Account 0`), enforced by an 8-bit monotonic `claimedMask`.
- **`DepositInbox.cash`** (`96 B` IR / `132 B` stock): Locks user L1 deposits (`>= 10,000` sats) for atomic sweep into `settleBatch`, with a `T_DEPOSIT_REFUND = 144`-block user-signed refund path.
- **`ForcedExitQueue.cash`** (`129 B` IR / `182 B` stock): Locks `>= 200,000` sat anti-spam bond for censorship-resistant forced exits (`include`, `triggerEscape` at `144` blocks, `cancel` at `288` blocks).
- **`ProofTicketGate.cash`** (`105 B` IR / `136 B` stock): Single-use gate holding the 32-byte `ProofTicket` NFT (`consume` at `IN 1` of `settleBatch`, or `burnStale` after `T_TICKET_STALE = 144` blocks).

### 2. Verifier Minting Split (`../onchain/tx-ivc.mjs`)
- **`R_VAULT_SEQ`** (`105 B` bare-P2S): Fast sequencer lane holding a `verifierCat` minting NFT, authenticated by top-level Schnorr `OP_CHECKSIGVERIFY` before `OP_INVOKE`.
- **`R_VAULT_PUB`** (`61 B` bare-P2S): Permissionless fallback lane holding a `verifierCat` minting NFT; requires a `0.05 BCH` (`5,000,000` sat) bond on `TX 1 OUT 0` refundable on honest `TX 2` (`OUT 2`) or slashable as a permissionless bounty after `CSV = 6` blocks if `TX 1` stalls.
- **`VerifierMintGate`** (`57 B`): Shared CashVM guard inside `TX 2` verifying `OUT 0` renews the minting NFT back to `R_VAULT` (`>= 20,000` sats), `OUT 1` mints a `cap=none`, `32 B` `ProofTicket` NFT carrying `pub_out`, and optional `OUT 2` (`R_VAULT_PUB` only) carries zero tokens.

### 3. Lean `#![no_std]` Rust RV32IM Bridge Guest (`../guests-rs/src/rollup_bridge.rs`)
- Compiles strictly inside unmodified `bch-reccpu` `RT_PRE_IVC_PROD` (**zero prover AIR changes**):
  - **`4,044 B`** (`rom = 898 / 1,024` words, `init = 1,011 / 1,024` words, `.bss = 0 B`, RW RAM `< 2 KB <= 3,968 B`).
  - **195,844 cycles** (`256 B` DA, 2 deposits, 2 forced exits [1 valid + 1 Case-2 bond slash], 4 L2 transfers, 2 L2 withdrawals) and **244,963 cycles** (`768 B` DA stress test) — strictly inside `262,080` cycles (`K = 64` chunks).
  - Enforces the **two-case forced-exit slashing rule** (invalid/pre-aged/zero-balance forced exits forfeit their `200,000` sat bond to Sequencer `Account 0` with zero payout, defeating censorship-griefing).
  - Verifies the exact live `TX 2` `CTX` preimage (`n_out = 2` for `SEQ` or `n_out = 3` for `PUB`) against compile-time pinned `(vaultCat, ticketGateHash, sequencerExitPkh)` (Acyclic Genesis DAG).

## Verification Status (Honest Scope)
- **Z3 Bounded Bytecode Verification (`cashcheck`, Z3 `5.1.0`):**
  - `cashcheck verify rollup.system.cash --strict --obligations --match-mode full`: **18/18 checks PROVED**, **11/11 proof obligations PROVED** (`0 FAILED`, `0 NOT PROVED`, `0 COUNTEREXAMPLE`, `10.5s`), covering compiled CashVM bytecode up to `10 × 13` transactions (which covers 100% of the consensus-reachable `<= 9 × 9` transactions in this system). Note: `cashcheck` is a Z3-based bytecode verifier, not Lean 4 and not an independent third-party audit.
  - `cashcheck verify-genesis rollup.system.cash --deploy rollup.deploy.json --bundle setup-txs.json --check-relay`: **VERIFIED** (`0` relay policy violations).
- **VM & Differential Testing:**
  - `test/test-rollup-vault.mjs`: **14/14 positive txs PASS**, **30/30 adversarial exploits REJECTED** on both canonical stock `RollupVault` and full CashIR v2 (`--ir`) differential builds.
  - `test/test-verifier-mint-gate.mjs`: **16/16 tampers REJECTED** across all 4 `libauth` BCH-2026 VMs (`R_VAULT_SEQ`, `R_VAULT_PUB`, `CSV = 6` bounty revert, and `TX 1 -> TX 2 -> TX 3` handoff).
  - `test/test-rust-bridge-parity.mjs`: **2/2 3-way Rust ↔ JS ↔ CashScript parity PASS** (`SEQ` + `PUB` 768 B DA) + **8/8 negative guest tampers REJECTED**.
- **Live Unmodified BCHN `v29.2.0` Regtest (`test/node-smoke-rollup-vault.mjs --dev8`):**
  - **5/5 phases PASSED** against stock `bitcoind` (`v29.2.0`, `-acceptnonstdtxn=0`, `upgrade12activationheight=0`, `par=1`, `maxscriptcachesize=0`):
    1. Live Acyclic Genesis DAG (`rom = 898/1,024`, `init = 1,011/1,024`).
    2. Live `DepositInbox` (2) + `ForcedExitQueue` (1 valid + 1 Case-2 bond-slashable).
    3. Real `K = 64` Multi-Chunk IVC proof (`195,844` RV32IM cycles, `85,920 B` outer proof) + **0-conf same-block `TX 1 -> TX 2 -> TX 3` settlement mined in ONE single block**: `TX 1` = `80,813 B` (`9` ins) + `TX 2` = `32,315 B` (`4` ins) + `TX 3` = `6,194 B` (`7` ins, `6` outs) = **`119,322 B` total**, verified single-threaded in **`16.92 ms`** (`20 txins`).
    4. Live `R_VAULT_PUB` `0.05 BCH` bond: `CSV = 6` revert rejected at `5` confs (`non-BIP68-final`), mined at `6` confs (restored `20,000` sats + minting NFT to `R_VAULT_PUB`, slashed `4,999,000` sat bounty to reverter).
    5. Live Censorship Escape: `enterEscapeByCensorship` rejected at `age = 143` (`non-BIP68-final`), mined at `age = 144` (`mode = 0 -> 1`, bond refunded), all 4 funded accounts (`1, 2, 3, 0`) drained via `escapeWithdraw` Merkle payouts leaving exact `2,000` sats (`MIN_VAULT_SATS`), and double-claim of Account 1 rejected (`OP_NUMEQUALVERIFY`).

## BCH-2028 Protocol Friction Notes
Concrete measurements from wiring a full CashTokens rollup vault around a recursive validity proof on BCH-2026:
1. **100 KB standard transaction relay cap:** `TX 1` (`80,813 B`) + `TX 2` (`32,315 B`) + `TX 3` (`6,194 B`) must chain across 3 transactions (2 for the 64K IVC verifier + 1 for `RollupVault.settleBatch`). Raising the standard relay policy cap above `120–150 KB` (no consensus fork required) would allow collapsing `TX 1 + TX 2` and eventually merging `TX 2 + TX 3` once tighter formally verified RS proximity bounds land.
2. **10,000 B `scriptSig` standardness limit:** `TX 2 IN 2` sits at `9,854 B` (`146 B` headroom) and `RollupVault.settleBatch` `IN 0` reaches `5,257 B` (stock) / `3,511 B` (CashIR) with `1,024 B` DA. Keeping `RollupVault` redeemScript compact (`<= 5,500 B`) is critical for carrying large inline DA blobs.
3. **201 B bare-P2S standardness cap:** `R_VAULT_SEQ` (`105 B`) and `R_VAULT_PUB` (`61 B`) fit comfortably inside `201 B`, and keeping `OP_CHECKSIGVERIFY` top-level in `R_VAULT_SEQ` avoids `OP_INVOKE` `coveredBytecode` ambiguity across script interpreters.
4. **No `OP_CHECKTEMPLATEVERIFY` / multi-input loop ergonomics in CashScript:** Guarded constant-slot nested `if` ladders (`MAX_DEP = 4, MAX_FORC = 2, MAX_WDR = 6`) are required to keep symbolic execution (`cashcheck` Z3) tractable (`~600` paths vs `> 4,096` for un-nested conditionals) while keeping script size under `4 KB`.

## Reproduction Commands

```bash
# 1. Compile CashScript Speedrun contracts (CashIR + stock)
node bch-zk-verifiers/stark/bch-reccpu/rollup-vault/scripts/compile.mjs

# 2. Run Milestone 1 VM positive/adversarial + CashIR differential suite
node bch-zk-verifiers/stark/bch-reccpu/rollup-vault/test/test-rollup-vault.mjs

# 3. Run cashcheck Z3 formal bytecode & genesis verification
cd bch-zk-verifiers/stark/bch-reccpu/rollup-vault
node /path/to/cashcheck/packages/verification/dist/cashcheck-cli.js verify rollup.system.cash \
  --strict --obligations --match-mode full --write-pool --z3 $(which z3)
node /path/to/cashcheck/packages/verification/dist/cashcheck-cli.js verify-genesis rollup.system.cash \
  --deploy rollup.deploy.json --bundle setup-txs.json --check-relay

# 4. Run Milestone 2 VerifierMintGate 4-VM tamper suite (pass cached dev8 proof dir)
node bch-zk-verifiers/stark/bch-reccpu/rollup-vault/test/test-verifier-mint-gate.mjs <ivc-proof-dir>

# 5. Run Milestone 3 cross-language Rust <-> JS <-> CashScript parity + negative guest suite
node bch-zk-verifiers/stark/bch-reccpu/rollup-vault/test/test-rust-bridge-parity.mjs

# 6. Run full 5-phase live unmodified BCHN v29.2.0 regtest lifecycle
BCHN_BIN=~/BCH-infra/bchn/bin node bch-zk-verifiers/stark/bch-reccpu/rollup-vault/test/node-smoke-rollup-vault.mjs --dev8
```
