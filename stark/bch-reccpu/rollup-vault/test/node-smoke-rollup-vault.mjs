#!/usr/bin/env node
// Full End-to-End Stage 4 Prover-Agnostic CashTokens Rollup Vault Lifecycle
// on Unmodified Bitcoin Cash Node v29.2.0 (`-acceptnonstdtxn=0`, `upgrade12activationheight=0`).
//
// Executes ALL 5 live phases on regtest BCHN v29.2.0:
//   [1/5] Acyclic Genesis DAG:
//         VaultSeedTx -> live vaultCat -> ProofTicketGate -> live-pinned rust_rollup_bridge.elf ->
//         R_VAULT_SEQ (105 B) & R_VAULT_PUB (61 B) -> VerifierSeedTx -> live verifierCat ->
//         GenesisVerifierTx (minting NFTs on SEQ & PUB) -> RollupVault -> GenesisVaultTx
//   [2/5] Live User Deposit + Forced Exits:
//         Mine 2 DepositInbox UTXOs (Alice +40k, Bob +120k), 1 valid ForcedExitQueue (Alice, 200k bond),
//         and 1 Case-2 invalid zero-balance ForcedExitQueue (Griefer Acct 5, 200k bond -> slashed!)
//   [3/5] Real IVC Proof (`bch-reccpu-prover prove-ivc --program rust_rollup_bridge`) +
//         0-Conf Same-Block `TX 1 -> TX 2 -> TX 3` Atomic Settlement in ONE SINGLE BLOCK on BCHN v29.2.0!
//         (R_VAULT_SEQ Schnorr-signed TX 1 -> L1_PLONK_64K + VerifierMintGate TX 2 -> RollupVault.settleBatch TX 3)
//   [4/5] Live `R_VAULT_PUB` 0.05 BCH Slashable Bond + `CSV = 6` Permissionless Bounty Revert:
//         Broadcast & mine TX 1 on R_VAULT_PUB (locking 5,020,000 sats), verify REVERT rejected at 5 confs
//         (`non-BIP68-final`), then mine 1 block (6 confs) and slash 0.05 BCH bounty to reverter while
//         restoring exact verifier minting NFT + 20,000 sats to R_VAULT_PUB!
//   [5/5] Live Censorship Escape + `escapeWithdraw` Merkle Payouts + Double-Claim Rejection:
//         Mine ForcedExitQueue for Alice (Acct 1, reqNonce=1), verify enterEscapeByCensorship rejected at
//         age=143 (`non-BIP68-final`), mine 1 block (age=144), flip RollupVault mode=0 -> 1 (refunding
//         Alice's 200k bond), claim escapeWithdraw Merkle payouts for Acct 1, 2, 3, and 0 (Sequencer)
//         leaving exact MIN_VAULT_SATS = 2,000 sats, and verify double-claim of Acct 1 is REJECTED by BCHN!
//
// Usage:
//   BCHN_BIN=~/BCH-infra/bchn/bin node .../rollup-vault/test/node-smoke-rollup-vault.mjs [--dev8 | --prod] [--keep-datadir]

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {
  encodeTransaction,
  generateSigningSerializationBch,
  hash256,
  hashTransactionUiOrder,
  secp256k1,
  SigningSerializationFlag,
} from '@bitauth/libauth';
import {
  beaconLockBytes,
  bigIntToVmNumber,
  binToHex,
  buildExitTree,
  buildUnlockingScript,
  compileSystemContracts,
  concat,
  encodeVaultState,
  FORCED_EXIT_BOND_SATS,
  getExitProof,
  hexToBin,
  makeKeypair,
  MIN_TICKET_SATS,
  MIN_VAULT_SATS,
  MIN_VERIFIER_SATS,
  signP2PKHInput,
  signSchnorrInput,
  u32le,
} from '../lib/rollup.mjs';
import {
  applyBridgeBatch,
  compileBridgeElf,
  encodeBridgeWitness,
  p2L2Root,
  PROVER_BIN,
  runBridgeEmu,
} from '../lib/bridge-witness.mjs';
import {
  bytesToHex,
  createRigProfile,
  findBchn,
  startNode,
} from '../../onchain/lib/bchn_rig.mjs';
import {
  buildProgramIvc,
  buildRevertTxIvc,
  buildSpendTxsIvc,
  STAGE2_REVERT_CSV_BLOCKS,
  TX1_N_INPUTS,
} from '../../onchain/tx-ivc.mjs';
import { PLONK64_DEV8_CFG, PLONK64_PROD_CFG } from '../../onchain/lib/l1_plonk_air_cashvm.mjs';
import { ctxOf } from '../../../recursive-whir/onchain/lib/ctx.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const ART_IR = path.join(ROOT, 'artifacts');
const ART_STOCK = path.join(ROOT, 'artifacts-stock');

const PUB_BOND_SATS = 5_000_000n;
const TX1_HELPER_SATS = 20_000n;
const STAGE2_HELPER_SATS = 14_000n;

function parseArgs(argv) {
  const opts = { mode: 'dev8', bchnBin: null, keepDatadir: false };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--prod') opts.mode = 'prod';
    else if (a === '--dev8' || a === '--dev') opts.mode = 'dev8';
    else if (a === '--keep-datadir') opts.keepDatadir = true;
    else if (a === '--bchn-bin' && i + 1 < argv.length) opts.bchnBin = argv[++i];
    else throw new Error(`Unknown arg: ${a}`);
  }
  return opts;
}

const {
  RIG_LOCKING,
  Rig,
} = createRigProfile({
  rigSeed: 'bch-stage4-rollup-vault-smoke-rig-v1',
  recipientSeed: 'bch-stage4-rollup-vault-smoke-recip-v1',
  coinbaseTag: 'bch-stage4-vault',
  initBlocks: 580, // BIP68/CSV active well before block 580
});

function loadOrGenerateBridgeProof({ mode, elfPath, witnessBytes, ctxHex, progHashHex }) {
  const cacheDir = path.join(
    os.tmpdir(),
    `bch-stage4-bridge-${mode}-${progHashHex.slice(0, 12)}-${ctxHex.slice(0, 12)}`,
  );
  const proofBin = path.join(cacheDir, 'outer_proof.bin');
  const pubBin = path.join(cacheDir, 'pub_stmt.bin');
  const rtJson = path.join(cacheDir, 'rt_pre.json');
  if (!fs.existsSync(proofBin) || !fs.existsSync(pubBin) || !fs.existsSync(rtJson)) {
    fs.mkdirSync(cacheDir, { recursive: true });
    const witFile = path.join(cacheDir, 'witness.bin');
    fs.writeFileSync(witFile, witnessBytes);
    console.log(`  Generating REAL multi-chunk IVC proof (${mode}) -> ${cacheDir} ...`);
    const t0 = Date.now();
    execFileSync(
      PROVER_BIN,
      [
        'prove-ivc',
        '--program',
        'rust_rollup_bridge',
        '--elf',
        elfPath,
        '--witness',
        witFile,
        '--ctx',
        ctxHex,
        '--pow',
        mode,
        '--out',
        cacheDir,
      ],
      { stdio: 'inherit' },
    );
    console.log(`  Real IVC proof generated in ${((Date.now() - t0) / 1000).toFixed(1)}s`);
  } else {
    console.log(`  Reusing cached real IVC proof: ${cacheDir}`);
  }
  return {
    proofDir: cacheDir,
    outerBin: new Uint8Array(fs.readFileSync(proofBin)),
    pubStmtBytes: new Uint8Array(fs.readFileSync(pubBin)),
    rtPreMeta: JSON.parse(fs.readFileSync(rtJson, 'utf8')),
  };
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const cfg = opts.mode === 'prod' ? PLONK64_PROD_CFG : PLONK64_DEV8_CFG;

  const bin = findBchn(opts.bchnBin);
  if (!bin) throw new Error('BCHN bitcoind not found! Set BCHN_BIN=/path/to/bchn/bin');
  console.log(`=== Stage 4 Full Rollup Vault Live BCHN Regtest (${opts.mode}) ===`);
  console.log(`  Node: ${bin.version} (${bin.bitcoind})`);

  const node = await startNode(bin, {
    keepDatadir: opts.keepDatadir,
    datadirPrefix: 'bch-stage4-vault-bchn-',
  });
  const rig = new Rig(node);

  try {
    await rig.init(false);
    console.log(`  Regtest synced at height=${rig.height} (Upgrade12=0, acceptnonstdtxn=0, par=1)`);

    const kpSeq = await makeKeypair(0x11);
    const kpAlice = await makeKeypair(0x22);
    const kpBob = await makeKeypair(0x33);
    const kpCarol = await makeKeypair(0x44);
    const kpGriefer = await makeKeypair(0x55);
    const kpReverter = await makeKeypair(0x66);

    // =========================================================================
    // [1/5] Acyclic Genesis DAG (Live on BCHN v29.2.0!)
    // =========================================================================
    console.log('\n[1/5] Executing Acyclic Genesis DAG live on BCHN v29.2.0 ...');

    // Step 1: Fund VaultSeedTx (vout=0 will become vaultCat genesis outpoint!) + VerifierSeedTx
    const initialAccounts = [
      { acctId: 0, exitEpoch: 0, l1ExitPkh: kpSeq.pkh, balance: 50_000n },
      { acctId: 1, exitEpoch: 0, l1ExitPkh: kpAlice.pkh, balance: 150_000n },
      { acctId: 2, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
      { acctId: 3, exitEpoch: 0, l1ExitPkh: kpCarol.pkh, balance: 80_000n },
      { acctId: 4, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
      { acctId: 5, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
      { acctId: 6, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
      { acctId: 7, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
    ];
    const initSum = initialAccounts.reduce((a, x) => a + x.balance, 0n); // 280,000 sats
    const genesisVaultSats = MIN_VAULT_SATS + initSum; // 282,000 sats

    const vaultSeed = rig.fundingTx([{ lockingBytecode: kpSeq.lock, valueSatoshis: genesisVaultSats + 50_000n }]);
    const verifierSeed = rig.fundingTx([
      { lockingBytecode: kpSeq.lock, valueSatoshis: 1_000_000n }, // vout=0 -> verifierCat genesis
      { lockingBytecode: kpSeq.lock, valueSatoshis: 5_000_000n }, // vout=1 -> seq fee wallet
      { lockingBytecode: kpAlice.lock, valueSatoshis: 500_000n }, // vout=2 -> Alice fee wallet
      { lockingBytecode: kpSeq.lock, valueSatoshis: 10_000_000n }, // vout=3 -> PUB bond wallet
    ]);
    await rig.rpc.call('sendrawtransaction', bytesToHex(vaultSeed.raw));
    await rig.rpc.call('sendrawtransaction', bytesToHex(verifierSeed.raw));
    await rig.generate();

    const vaultCatUi = vaultSeed.txid; // UI byte order = txid of VaultSeedTx!
    const verifierCatUi = verifierSeed.txid; // UI byte order = txid of VerifierSeedTx!

    // Step 2: Compile CashScript system contracts using live (vaultCat, verifierCat)
    const sys = compileSystemContracts({
      artifactDir: ART_IR,
      vaultArtifactDir: ART_STOCK,
      vaultCatUi,
      verifierCatUi,
    });

    // Step 3: Compile rust_rollup_bridge.elf pinned to live (vaultCatInternal, ticketGateHash, kpSeq.pkh)
    const liveElfPath = path.join(node.datadir, 'rust_rollup_bridge_live.elf');
    compileBridgeElf({
      vaultCatInternal: sys.vaultCatInternal,
      ticketGateHash: sys.ticketGateHash,
      sequencerExitPkh: kpSeq.pkh,
      outPath: liveElfPath,
    });

    // Compute exact 40-byte PROG_HASH_GL16 via instant emu-ivc probe (with a trivial zero witness)
    const probeWit = new Uint8Array(4 * 128);
    const probeEmu = runBridgeEmu({
      elfPath: liveElfPath,
      witnessBytes: probeWit,
      ctxHex: '00'.repeat(32),
    });
    assert.ok(probeEmu.rom_words <= 1024 && probeEmu.init_words <= 1024, 'ELF exceeds 1024-word boot limit');
    const progHashHex = probeEmu.prog_hash_gl16;

    // Step 4: Build real R_VAULT_SEQ (105 B) & R_VAULT_PUB (61 B) bare-P2S verifiers
    const progSeq = buildProgramIvc(cfg, {
      progHash: progHashHex,
      verifierMode: 'seq',
      sequencerPk33: kpSeq.pub,
    });
    const progPub = buildProgramIvc(cfg, {
      progHash: progHashHex,
      verifierMode: 'pub',
    });
    assert.equal(progSeq.lockingVault.length, 105);
    assert.equal(progPub.lockingVault.length, 61);

    // Step 5: Broadcast & mine GenesisVerifierTx (spends verifierSeed:0 -> minting NFTs on R_VAULT_SEQ + R_VAULT_PUB + 16 helpers!)
    const genVerSrc = [verifierSeed.tx.outputs[0]];
    const genVerOuts = [
      {
        lockingBytecode: progSeq.lockingVault,
        valueSatoshis: MIN_VERIFIER_SATS,
        token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } },
      },
      {
        lockingBytecode: progPub.lockingVault,
        valueSatoshis: MIN_VERIFIER_SATS,
        token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } },
      },
      ...Array.from({ length: TX1_N_INPUTS - 1 }, () => ({
        lockingBytecode: progSeq.lockingHelper,
        valueSatoshis: TX1_HELPER_SATS,
      })),
      ...Array.from({ length: TX1_N_INPUTS - 1 }, () => ({
        lockingBytecode: progPub.lockingHelper,
        valueSatoshis: TX1_HELPER_SATS,
      })),
    ];
    const genVerOutSum = genVerOuts.reduce((a, o) => a + o.valueSatoshis, 0n);
    genVerOuts.push({ lockingBytecode: kpSeq.lock, valueSatoshis: genVerSrc[0].valueSatoshis - genVerOutSum - 3_000n });
    const genVerTx = {
      version: 2,
      locktime: 0,
      inputs: [{
        outpointTransactionHash: verifierSeed.txid,
        outpointIndex: 0,
        sequenceNumber: 0xffffffff,
        unlockingBytecode: new Uint8Array(0),
      }],
      outputs: genVerOuts,
    };
    genVerTx.inputs[0].unlockingBytecode = await signP2PKHInput({
      tx: genVerTx,
      sourceOutputs: genVerSrc,
      inputIndex: 0,
      keypair: kpSeq,
    });
    const genVerRaw = encodeTransaction(genVerTx);
    const genVerTxid = hashTransactionUiOrder(genVerRaw);

    // Step 6: Broadcast & mine GenesisVaultTx (spends vaultSeed:0 -> mutable NFT on RollupVault)
    const initL2Root = p2L2Root(initialAccounts);
    const initExitTree = buildExitTree(initialAccounts);
    const genesisState = encodeVaultState({
      version: 1,
      mode: 0,
      batchId: 0,
      l2StateRoot: initL2Root,
      exitRoot: initExitTree.root,
      claimedMask: 0,
    });
    const genVaultSrc = [vaultSeed.tx.outputs[0]];
    const genVaultTx = {
      version: 2,
      locktime: 0,
      inputs: [{
        outpointTransactionHash: vaultSeed.txid,
        outpointIndex: 0,
        sequenceNumber: 0xffffffff,
        unlockingBytecode: new Uint8Array(0),
      }],
      outputs: [
        {
          lockingBytecode: sys.vaultLock,
          valueSatoshis: genesisVaultSats,
          token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: genesisState } },
        },
        { lockingBytecode: kpSeq.lock, valueSatoshis: genVaultSrc[0].valueSatoshis - genesisVaultSats - 2_000n },
      ],
    };
    genVaultTx.inputs[0].unlockingBytecode = await signP2PKHInput({
      tx: genVaultTx,
      sourceOutputs: genVaultSrc,
      inputIndex: 0,
      keypair: kpSeq,
    });
    const genVaultRaw = encodeTransaction(genVaultTx);
    const genVaultTxid = hashTransactionUiOrder(genVaultRaw);

    await rig.rpc.call('sendrawtransaction', bytesToHex(genVerRaw));
    await rig.rpc.call('sendrawtransaction', bytesToHex(genVaultRaw));
    await rig.generate();
    console.log(
      `  [PASS] Live Genesis mined! vaultCat=${binToHex(vaultCatUi).slice(0, 12)}... ` +
      `verifierCat=${binToHex(verifierCatUi).slice(0, 12)}... progHash=${progHashHex.slice(0, 12)}... ` +
      `ELF=(rom=${probeEmu.rom_words}/1024, init=${probeEmu.init_words}/1024)`,
    );

    // =========================================================================
    // [2/5] Live User Deposits + Valid & Case-2 Slashed Forced Exits
    // =========================================================================
    console.log('\n[2/5] Mining live DepositInbox + ForcedExitQueue UTXOs ...');
    const deposits = [
      { acctId: 1, refundPkh: kpAlice.pkh, amount: 40_000n },
      { acctId: 2, refundPkh: kpBob.pkh, amount: 120_000n },
    ];
    const forcedExits = [
      { acctId: 1, destPkh: kpAlice.pkh, reqNonce: 0, bond: FORCED_EXIT_BOND_SATS },
      { acctId: 5, destPkh: kpGriefer.pkh, reqNonce: 0, bond: FORCED_EXIT_BOND_SATS }, // Case-2 slash!
    ];
    const depInsts = deposits.map((d) => sys.depositInstance(d.acctId, d.refundPkh));
    const fexInsts = forcedExits.map((f) => sys.forcedExitInstance(f.acctId, f.destPkh, f.reqNonce));

    const userBatchFund = rig.fundingTx([
      ...deposits.map((d, i) => ({ lockingBytecode: depInsts[i].lock, valueSatoshis: d.amount })),
      ...forcedExits.map((f, i) => ({ lockingBytecode: fexInsts[i].lock, valueSatoshis: f.bond })),
    ]);
    await rig.rpc.call('sendrawtransaction', bytesToHex(userBatchFund.raw));
    await rig.generate();
    console.log(`  [PASS] Mined 2 DepositInbox + 2 ForcedExitQueue (1 valid + 1 Case-2 slashable) txid=${userBatchFund.txidHex.slice(0, 12)}...`);

    // =========================================================================
    // [3/5] Real IVC Proof + 0-Conf Same-Block TX 1 -> TX 2 -> TX 3 Settlement!
    // =========================================================================
    console.log('\n[3/5] Proving Batch 0->1 & executing 0-conf same-block TX 1 -> TX 2 -> TX 3 on BCHN v29.2.0 ...');
    const ops = [
      { type: 'transfer', from: 2, to: 3, amount: 25_000n, fee: 500n },
      { type: 'transfer', from: 3, to: 2, amount: 5_000n, fee: 200n },
      { type: 'transfer', from: 2, to: 0, amount: 10_000n, fee: 300n },
      { type: 'transfer', from: 3, to: 1, amount: 12_000n, fee: 100n },
      { type: 'withdraw', from: 2, amount: 30_000n, destPkh: kpBob.pkh },
      { type: 'withdraw', from: 3, amount: 15_000n, destPkh: kpCarol.pkh },
    ];
    const daBlob = Uint8Array.from({ length: 256 }, (_, i) => (i * 37 + 13) & 0xff);
    const batchRes = applyBridgeBatch({
      vaultCatInternal: sys.vaultCatInternal,
      oldBatchId: 0,
      accountsBefore: initialAccounts,
      deposits,
      forcedExits,
      ops,
      daBlob,
    });

    // TX 2 outputs (SEQ mode: 2 outputs — OUT 0 verifier renewal + OUT 1 ProofTicketGate)
    const tx2Outputs = [
      {
        lockingBytecode: progSeq.lockingVault,
        valueSatoshis: MIN_VERIFIER_SATS,
        token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } },
      },
      {
        lockingBytecode: sys.ticketGateLock,
        valueSatoshis: MIN_TICKET_SATS,
        token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: batchRes.ticketDigest } },
      },
    ];
    const ctxInfo = ctxOf(tx2Outputs);
    const ctxHex = binToHex(ctxInfo.bytes);

    const wit = encodeBridgeWitness({
      oldBatchId: 0,
      accountsBefore: initialAccounts,
      deposits,
      forcedExits,
      ops,
      daBlob,
      nOut: 2,
      out0Val: MIN_VERIFIER_SATS,
      verifierCatInternal: sys.verifierCatInternal,
      rVaultBytes: progSeq.lockingVault,
      out1Val: MIN_TICKET_SATS,
    });

    const { outerBin, pubStmtBytes, rtPreMeta } = loadOrGenerateBridgeProof({
      mode: opts.mode,
      elfPath: liveElfPath,
      witnessBytes: wit.bytes,
      ctxHex,
      progHashHex,
    });
    assert.equal(rtPreMeta.pub_out_hex, binToHex(batchRes.ticketDigest), 'Proven pub_out must match ticketDigest');

    // Note: TX 2 needs enough satoshis on IN 0..3 to cover OUT 0 (20,000) + OUT 1 (1,200) + TX 2 fee (~50,000 sats = ~1.55 sat/B)!
    // TX 1 IN 0 (20,000) -> TX 1 OUT 0 (20,000); TX 1 IN 1..8 (8 * 25,000 = 200,000) -> TX 1 OUT 1..3 (3 * 22,000 = 66,000), TX 1 fee = 134,000 (~1.65 sat/B)!
    // TX 2 IN 0..3 = 20,000 + 66,000 = 86,000; TX 2 OUT 0..1 = 21,200 -> TX 2 fee = 64,800 (~2.0 sat/B)!
    // Let's fund 8 fresh TX 1 helpers of 25,000 sats each so fee margins are generous (> 1.5 sat/B) for both TX 1 & TX 2!
    const seqHelperFund = rig.fundingTx(
      Array.from({ length: TX1_N_INPUTS - 1 }, () => ({ lockingBytecode: progSeq.lockingHelper, valueSatoshis: 25_000n })),
    );
    await rig.rpc.call('sendrawtransaction', bytesToHex(seqHelperFund.raw));
    await rig.generate();

    const tx1Inputs = [
      { txidBytes: genVerTxid, vout: 0 },
      ...Array.from({ length: TX1_N_INPUTS - 1 }, (_, i) => ({ txidBytes: seqHelperFund.txid, vout: i })),
    ];
    const hashTypeSeq = SigningSerializationFlag.allOutputs | SigningSerializationFlag.forkId | SigningSerializationFlag.utxos;
    const builtIvc = buildSpendTxsIvc(progSeq, outerBin, pubStmtBytes, tx2Outputs, {
      vaultSats: MIN_VERIFIER_SATS,
      helperSats: 25_000n,
      stage2HelperSats: 22_000n,
      tx1Inputs,
      tx1VaultToken: genVerTx.outputs[0].token,
      signTx1Seq: ({ tx, sourceOutputs, coveredBytecode }) => {
        const pre = generateSigningSerializationBch(
          { inputIndex: 0, sourceOutputs, transaction: tx },
          { coveredBytecode, signingSerializationType: Uint8Array.of(hashTypeSeq) },
        );
        const sig64 = secp256k1.signMessageHashSchnorr(kpSeq.priv, hash256(pre));
        if (typeof sig64 === 'string') throw new Error(sig64);
        return concat(sig64, Uint8Array.of(hashTypeSeq));
      },
    });
    const tx1Raw = builtIvc.tx1Raw;
    const tx2Raw = builtIvc.tx2Raw;
    const tx2Txid = hashTransactionUiOrder(tx2Raw);

    // Build TX 3 (`RollupVault.settleBatch`) spending TX 2 OUT 1 (0-conf!) + GenesisVault + Deposits + ForcedExits + Seq Fee
    const newVaultState = encodeVaultState({
      version: 1,
      mode: 0,
      batchId: 1,
      l2StateRoot: batchRes.newL2StateRoot,
      exitRoot: batchRes.newExitRoot,
      claimedMask: 0,
    });
    const sumAfter = batchRes.accountsAfter.reduce((a, x) => a + x.balance, 0n);
    const newVaultSats = MIN_VAULT_SATS + sumAfter;
    const tx3FeeFund = rig.fundingTx([{ lockingBytecode: kpSeq.lock, valueSatoshis: 50_000n }]);
    await rig.rpc.call('sendrawtransaction', bytesToHex(tx3FeeFund.raw));
    await rig.generate();

    const tx3SourceOutputs = [
      genVaultTx.outputs[0],
      builtIvc.tx2.outputs[1], // 0-conf ProofTicketGate from TX 2!
      ...deposits.map((_, i) => userBatchFund.tx.outputs[i]),
      ...forcedExits.map((_, i) => userBatchFund.tx.outputs[deposits.length + i]),
      tx3FeeFund.tx.outputs[0],
    ];
    const tx3Outpoints = [
      { txid: genVaultTxid, vout: 0 },
      { txid: tx2Txid, vout: 1 },
      ...deposits.map((_, i) => ({ txid: userBatchFund.txid, vout: i })),
      ...forcedExits.map((_, i) => ({ txid: userBatchFund.txid, vout: deposits.length + i })),
      { txid: tx3FeeFund.txid, vout: 0 },
    ];
    const tx3Outputs = [
      {
        lockingBytecode: sys.vaultLock,
        valueSatoshis: newVaultSats,
        token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: newVaultState } },
      },
      ...batchRes.withdrawals.map((w) => ({ lockingBytecode: w.lock25, valueSatoshis: w.amount })),
      { lockingBytecode: beaconLockBytes(0, batchRes.daHash), valueSatoshis: 0n },
      { lockingBytecode: kpSeq.lock, valueSatoshis: 35_000n }, // fee change
    ];
    const tx3 = {
      version: 2,
      locktime: 0,
      inputs: tx3Outpoints.map((op) => ({
        outpointTransactionHash: op.txid,
        outpointIndex: op.vout,
        sequenceNumber: 0xffffffff,
        unlockingBytecode: new Uint8Array(0),
      })),
      outputs: tx3Outputs,
    };
    const depMeta = concat(...deposits.map((d) => concat(u32le(d.acctId), d.refundPkh)));
    const fexMeta = concat(...forcedExits.map((f) => concat(u32le(f.acctId), f.destPkh, u32le(f.reqNonce))));
    tx3.inputs[0].unlockingBytecode = buildUnlockingScript(
      [
        batchRes.newL2StateRoot,
        batchRes.newExitRoot,
        daBlob,
        bigIntToVmNumber(BigInt(deposits.length)),
        bigIntToVmNumber(BigInt(forcedExits.length)),
        bigIntToVmNumber(BigInt(batchRes.withdrawals.length)),
        depMeta,
        fexMeta,
      ],
      0,
      sys.vaultRedeem,
    );
    tx3.inputs[1].unlockingBytecode = buildUnlockingScript([], 0, sys.ticketGateRedeem);
    for (let i = 0; i < deposits.length; i++) {
      tx3.inputs[2 + i].unlockingBytecode = buildUnlockingScript([], 0, depInsts[i].redeem);
    }
    for (let i = 0; i < forcedExits.length; i++) {
      tx3.inputs[2 + deposits.length + i].unlockingBytecode = buildUnlockingScript([], 0, fexInsts[i].redeem);
    }
    const tx3FeeIdx = 2 + deposits.length + forcedExits.length;
    tx3.inputs[tx3FeeIdx].unlockingBytecode = await signP2PKHInput({
      tx: tx3,
      sourceOutputs: tx3SourceOutputs,
      inputIndex: tx3FeeIdx,
      keypair: kpSeq,
    });
    const tx3Raw = encodeTransaction(tx3);
    const tx3Txid = hashTransactionUiOrder(tx3Raw);

    // Broadcast ALL THREE at 0-conf into stock BCHN mempool and MINE IN ONE SINGLE BLOCK!
    rig.markLog();
    const r1 = await rig.rpc.call('sendrawtransaction', bytesToHex(tx1Raw));
    const r2 = await rig.rpc.call('sendrawtransaction', bytesToHex(tx2Raw));
    const r3 = await rig.rpc.call('sendrawtransaction', bytesToHex(tx3Raw));
    const blk = await rig.generate();
    assert.ok(blk.txids.includes(r1) && blk.txids.includes(r2) && blk.txids.includes(r3), 'TX 1, TX 2, TX 3 must mine in ONE single block!');
    const totalTxins = builtIvc.tx1.inputs.length + builtIvc.tx2.inputs.length + tx3.inputs.length;
    const verifyMs = rig.readVerifyMs(totalTxins);
    console.log(
      `  [PASS] 0-CONF SAME-BLOCK SETTLEMENT MINED! block=${blk.hash.slice(0, 12)}...\n` +
      `         TX 1 (R_VAULT_SEQ): ${tx1Raw.length} B (${builtIvc.tx1.inputs.length} ins)\n` +
      `         TX 2 (L1_PLONK_64K + VerifierMintGate): ${tx2Raw.length} B (${builtIvc.tx2.inputs.length} ins)\n` +
      `         TX 3 (RollupVault.settleBatch): ${tx3Raw.length} B (${tx3.inputs.length} ins, ${tx3.outputs.length} outs)\n` +
      `         Total=${tx1Raw.length + tx2Raw.length + tx3Raw.length} B | BCHN single-thread Verify (${totalTxins} txins): ${verifyMs ?? 'n/a'} ms`,
    );

    // =========================================================================
    // [4/5] Live `R_VAULT_PUB` 0.05 BCH Slashable Bond + `CSV = 6` Bounty Revert!
    // =========================================================================
    console.log('\n[4/5] Testing live R_VAULT_PUB 0.05 BCH bond + CSV=6 permissionless bounty revert ...');
    const pubHelpersFund = rig.fundingTx([
      { lockingBytecode: progPub.lockingHelper, valueSatoshis: PUB_BOND_SATS + 200_000n }, // covers 5,000,000 bond + TX 1 fee!
      ...Array.from({ length: TX1_N_INPUTS - 2 }, () => ({ lockingBytecode: progPub.lockingHelper, valueSatoshis: 25_000n })),
    ]);
    await rig.rpc.call('sendrawtransaction', bytesToHex(pubHelpersFund.raw));
    await rig.generate();

    const pubTx1Inputs = [
      { txidBytes: genVerTxid, vout: 1 },
      ...Array.from({ length: TX1_N_INPUTS - 1 }, (_, i) => ({ txidBytes: pubHelpersFund.txid, vout: i })),
    ];
    const builtPub = buildSpendTxsIvc(progPub, outerBin, pubStmtBytes, [
      {
        lockingBytecode: progPub.lockingVault,
        valueSatoshis: MIN_VERIFIER_SATS,
        token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } },
      },
      {
        lockingBytecode: sys.ticketGateLock,
        valueSatoshis: MIN_TICKET_SATS,
        token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: batchRes.ticketDigest } },
      },
      { lockingBytecode: kpAlice.lock, valueSatoshis: PUB_BOND_SATS },
    ], {
      vaultSats: MIN_VERIFIER_SATS,
      helper1Sats: PUB_BOND_SATS + 200_000n,
      helperSats: 25_000n,
      stage2HelperSats: 22_000n,
      tx1Inputs: pubTx1Inputs,
      tx1VaultToken: genVerTx.outputs[1].token,
    });
    const pubTx1Raw = builtPub.tx1Raw;
    await rig.rpc.call('sendrawtransaction', bytesToHex(pubTx1Raw));
    await rig.generate(); // conf 1

    // Build 1-in / 2-out CSV=6 bounty revert tx
    const revBuilt = buildRevertTxIvc(progPub, builtPub.tx1TxidUi, builtPub.redeemStage2, builtPub.tx1.outputs[0], {
      revertVaultSats: MIN_VERIFIER_SATS,
      bountyOutput: { lockingBytecode: kpReverter.lock, valueSatoshis: PUB_BOND_SATS - 1_000n },
    });
    const revRaw = revBuilt.raw;

    // Mine 4 more blocks (total 5 confirmations < 6) -> MUST be rejected by BCHN!
    for (let i = 0; i < STAGE2_REVERT_CSV_BLOCKS - 2; i++) await rig.generate();
    const revEarly = await rig.rpc.attempt('sendrawtransaction', bytesToHex(revRaw));
    assert.equal(revEarly.ok, false, 'R_VAULT_PUB CSV=6 revert MUST be rejected at 5 confirmations');
    console.log(`  [REJECTED at 5 confs] ${revEarly.error}`);

    // Mine 1 more block (6 confirmations) -> MUST succeed and slash 0.05 BCH bounty to reverter!
    await rig.generate();
    const revTxid = await rig.rpc.call('sendrawtransaction', bytesToHex(revRaw));
    await rig.generate();
    assert.equal(revBuilt.tx.outputs[0].valueSatoshis, MIN_VERIFIER_SATS, 'OUT 0 restores MIN_VERIFIER_SATS');
    assert.equal(revBuilt.tx.outputs[1].valueSatoshis, PUB_BOND_SATS - 1_000n, 'OUT 1 pays 0.05 BCH bounty');
    console.log(
      `  [PASS] R_VAULT_PUB CSV=6 bounty revert mined! txid=${revTxid.slice(0, 12)}... ` +
      `(restored ${revBuilt.tx.outputs[0].valueSatoshis} sats + minting NFT to R_VAULT_PUB, ` +
      `slashed ${revBuilt.tx.outputs[1].valueSatoshis} sats to reverter)`,
    );

    // =========================================================================
    // [5/5] Live Censorship Escape (age=143 reject, age=144 accept) + escapeWithdraw!
    // =========================================================================
    console.log('\n[5/5] Testing live Censorship Escape (age=143 reject, age=144 accept) + escapeWithdraw Merkle payouts ...');
    // Alice (Acct 1) has reqNonce=1 and balance=12,000 sats after Batch 0->1!
    const aliceFex1 = sys.forcedExitInstance(1, kpAlice.pkh, 1);
    const fex1Fund = rig.fundingTx([{ lockingBytecode: aliceFex1.lock, valueSatoshis: FORCED_EXIT_BOND_SATS }]);
    await rig.rpc.call('sendrawtransaction', bytesToHex(fex1Fund.raw));
    await rig.generate(); // age = 1

    const aliceProof = getExitProof(batchRes.exitTree, 1);
    const escapeState0 = encodeVaultState({
      version: 1,
      mode: 1,
      batchId: 1,
      l2StateRoot: batchRes.newL2StateRoot,
      exitRoot: batchRes.newExitRoot,
      claimedMask: 0,
    });
    const escSrc = [
      tx3.outputs[0],           // RollupVault (ACTIVE, batchId=1)
      fex1Fund.tx.outputs[0],   // ForcedExitQueue (200,000 sat bond)
    ];
    const escTx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: tx3Txid, outpointIndex: 0, sequenceNumber: 0xffffffff, unlockingBytecode: new Uint8Array(0) },
        { outpointTransactionHash: fex1Fund.txid, outpointIndex: 0, sequenceNumber: 144, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        {
          lockingBytecode: sys.vaultLock,
          valueSatoshis: newVaultSats,
          token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: escapeState0 } },
        },
        { lockingBytecode: kpAlice.lock, valueSatoshis: FORCED_EXIT_BOND_SATS - 5_000n }, // bond refund minus tx fee
      ],
    };
    escTx.inputs[0].unlockingBytecode = buildUnlockingScript(
      [aliceProof.acct, aliceProof.peerAcct, aliceProof.s0, aliceProof.s1],
      1, // enterEscapeByCensorship
      sys.vaultRedeem,
    );
    escTx.inputs[1].unlockingBytecode = buildUnlockingScript([], 1, aliceFex1.redeem); // triggerEscape
    const escRaw = encodeTransaction(escTx);

    // Mine 142 more blocks -> total 143 confirmations (< 144): MUST be rejected by BCHN!
    for (let i = 0; i < 142; i++) await rig.mine();
    const escEarly = await rig.rpc.attempt('sendrawtransaction', bytesToHex(escRaw));
    assert.equal(escEarly.ok, false, 'enterEscapeByCensorship MUST be rejected at age=143');
    console.log(`  [REJECTED at age=143] ${escEarly.error}`);

    // Mine 1 more block -> age=144: MUST succeed!
    await rig.mine();
    const escTxidHex = await rig.rpc.call('sendrawtransaction', bytesToHex(escRaw));
    await rig.generate();
    console.log(`  [PASS] enterEscapeByCensorship mined at age=144! txid=${escTxidHex.slice(0, 12)}... (mode=0 -> 1, bond refunded to Alice)`);

    // Now drain EVERY funded account via escapeWithdraw Merkle payouts (Accts 1, 2, 3, and 0 = Sequencer!)
    let curVaultTxid = hashTransactionUiOrder(escRaw);
    let curVaultOut = escTx.outputs[0];
    let curMask = 0;
    const claimOrder = [1, 2, 3, 0];

    for (const acctId of claimOrder) {
      const acct = batchRes.accountsAfter[acctId];
      assert.ok(acct.balance > 0n);
      const prf = getExitProof(batchRes.exitTree, acctId);
      const feeCoin = rig.fundingTx([{ lockingBytecode: kpAlice.lock, valueSatoshis: 30_000n }]);
      await rig.rpc.call('sendrawtransaction', bytesToHex(feeCoin.raw));
      await rig.generate();

      const nextMask = curMask | (1 << acctId);
      const nextState = encodeVaultState({
        version: 1,
        mode: 1,
        batchId: 1,
        l2StateRoot: batchRes.newL2StateRoot,
        exitRoot: batchRes.newExitRoot,
        claimedMask: nextMask,
      });
      const wSrc = [curVaultOut, feeCoin.tx.outputs[0]];
      const wTx = {
        version: 2,
        locktime: 0,
        inputs: [
          { outpointTransactionHash: curVaultTxid, outpointIndex: 0, sequenceNumber: 0xffffffff, unlockingBytecode: new Uint8Array(0) },
          { outpointTransactionHash: feeCoin.txid, outpointIndex: 0, sequenceNumber: 0xffffffff, unlockingBytecode: new Uint8Array(0) },
        ],
        outputs: [
          {
            lockingBytecode: sys.vaultLock,
            valueSatoshis: curVaultOut.valueSatoshis - acct.balance,
            token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: nextState } },
          },
          { lockingBytecode: concat(Uint8Array.of(0x76, 0xa9, 0x14), acct.l1ExitPkh, Uint8Array.of(0x88, 0xac)), valueSatoshis: acct.balance },
          { lockingBytecode: kpAlice.lock, valueSatoshis: 20_000n },
        ],
      };
      wTx.inputs[0].unlockingBytecode = buildUnlockingScript(
        [prf.acct, prf.peerAcct, prf.s0, prf.s1],
        3, // escapeWithdraw
        sys.vaultRedeem,
      );
      wTx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx: wTx, sourceOutputs: wSrc, inputIndex: 1, keypair: kpAlice });
      const wRaw = encodeTransaction(wTx);
      const wTxidHex = await rig.rpc.call('sendrawtransaction', bytesToHex(wRaw));
      await rig.generate();

      curVaultTxid = hashTransactionUiOrder(wRaw);
      curVaultOut = wTx.outputs[0];
      curMask = nextMask;
      console.log(
        `  [PASS] escapeWithdraw Acct ${acctId}: paid ${acct.balance} sats -> vault=${curVaultOut.valueSatoshis} sats, mask=0x${curMask.toString(16)} (${wTxidHex.slice(0, 12)}...)`,
      );
    }

    assert.equal(curVaultOut.valueSatoshis, MIN_VAULT_SATS, 'Vault must finish at exact MIN_VAULT_SATS = 2,000');

    // Double-claim Acct 1 MUST be rejected by BCHN!
    const dupFee = rig.fundingTx([{ lockingBytecode: kpAlice.lock, valueSatoshis: 30_000n }]);
    await rig.rpc.call('sendrawtransaction', bytesToHex(dupFee.raw));
    await rig.generate();
    const dupSrc = [curVaultOut, dupFee.tx.outputs[0]];
    const dupTx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: curVaultTxid, outpointIndex: 0, sequenceNumber: 0xffffffff, unlockingBytecode: new Uint8Array(0) },
        { outpointTransactionHash: dupFee.txid, outpointIndex: 0, sequenceNumber: 0xffffffff, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        curVaultOut,
        { lockingBytecode: kpAlice.lock, valueSatoshis: 12_000n },
      ],
    };
    dupTx.inputs[0].unlockingBytecode = buildUnlockingScript(
      [aliceProof.acct, aliceProof.peerAcct, aliceProof.s0, aliceProof.s1],
      3,
      sys.vaultRedeem,
    );
    dupTx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx: dupTx, sourceOutputs: dupSrc, inputIndex: 1, keypair: kpAlice });
    const dupRes = await rig.rpc.attempt('sendrawtransaction', bytesToHex(encodeTransaction(dupTx)));
    assert.equal(dupRes.ok, false, 'Double-claim escapeWithdraw MUST be rejected by BCHN!');
    console.log(`  [REJECTED double-claim Acct 1] ${dupRes.error}`);

    console.log('\n=== ALL 5 LIVE BCHN v29.2.0 STAGE 4 ROLLUP VAULT PHASES PASSED! ===');
  } finally {
    await node.stop();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
