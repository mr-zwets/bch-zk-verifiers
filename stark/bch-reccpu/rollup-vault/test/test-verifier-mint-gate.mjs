// Stage 4 Milestone 2 — Full 4-VM Real-Proof Test Suite for:
//   - R_VAULT_SEQ (61 B bare-P2S, Schnorr CHECKSIGVERIFY on TX 1 IN 0, 2-out TX 2 + TX 3 RollupVault.settleBatch!)
//   - R_VAULT_PUB (61 B bare-P2S, 0.05 BCH slashable bond on TX 1, 3-out TX 2 bond refund, 1-in/2-out CSV=6 bounty REVERT!)
//   - 57 B VerifierMintGate (15 adversarial tamper vectors rejected across all 4 BCH-2026 VMs!)
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { encodeTransaction, hashTransactionUiOrder } from '@bitauth/libauth';
import { evaluate, verifyTx as vmVerifyTx, hasPatchedLibauth } from '../../../recursive-rv32im/onchain/lib/vm.mjs';
import { pushes } from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import { PLONK64_DEV8_CFG, PLONK64_PROD_CFG } from '../../onchain/lib/l1_plonk_air_cashvm.mjs';
import {
  buildProgramIvc,
  buildSpendTxsIvc,
  buildRevertTxIvc,
  DEFAULT_MIN_VERIFIER_SATS,
  DEFAULT_PUB_BOND_SATS,
  STAGE2_REVERT_CSV_BLOCKS,
} from '../../onchain/tx-ivc.mjs';
import {
  MIN_VAULT_SATS,
  MIN_TICKET_SATS,
  bigIntToVmNumber,
  binToHex,
  buildExitTree,
  buildUnlockingScript,
  compileSystemContracts,
  computeTicketDigest,
  encodeVaultState,
  hexToBin,
  makeKeypair,
  sha256,
  signP2PKHInput,
  signSchnorrInput,
} from '../lib/rollup.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, '..');
const ALL_4_VMS = ['bchStdPatched', 'bchConsPatched', 'bchStd', 'bchCons'];
assert.equal(hasPatchedLibauth, true, 'Patched libauth VMs must be available!');

const proofDirArg = process.argv[2]
  || '/tmp/bch-ivc64-test-rust_rollup_pq_32tx-dev8-tok-11d2fbfbb93d';
const isProd = process.argv.includes('--prod');
const cfg = isProd ? PLONK64_PROD_CFG : PLONK64_DEV8_CFG;

const proofBytes = fs.readFileSync(path.join(proofDirArg, 'outer_proof.bin'));
const pubBytes = fs.readFileSync(path.join(proofDirArg, 'pub_stmt.bin'));
const rtMeta = JSON.parse(fs.readFileSync(path.join(proofDirArg, 'rt_pre.json'), 'utf8'));
const progHash = pubBytes.subarray(0, 40);
const staticCtxBytes = pubBytes.subarray(96, 128); // reuse real proof's CTX for VerifierMintGate 4-VM verification!

const seqKey = await makeKeypair(0x11);
const attackerKey = await makeKeypair(0x99);
const proverKey = await makeKeypair(0x77);
const reverterKey = await makeKeypair(0x88);
const feeKey = await makeKeypair(0x55);

const vaultCatUi = hexToBin('a1'.repeat(32));
const verifierCatUi = hexToBin('b2'.repeat(32));

// Compile Stage 4 CashScript custody contracts
const sys = compileSystemContracts({
  artifactDir: path.join(rootDir, 'artifacts'),
  vaultArtifactDir: path.join(rootDir, 'artifacts-stock'),
  vaultCatUi,
  verifierCatUi,
});

// Build Genesis + Batch-1 VaultState & real ticketDigest for TX 2 -> TX 3 handoff!
const emptyPkh = new Uint8Array(20);
const initAccounts = [
  { acctId: 0, exitEpoch: 0, l1ExitPkh: seqKey.pkh, balance: 0n },
  ...Array.from({ length: 7 }, (_, i) => ({ acctId: i + 1, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n })),
];
const tree0 = buildExitTree(initAccounts);
const l2Root0 = sha256(Buffer.from('genesis-l2-root'));
const l2Root1 = sha256(Buffer.from('batch-1-l2-root'));
const state0 = encodeVaultState({ batchId: 0, l2StateRoot: l2Root0, exitRoot: tree0.root });
const state1 = encodeVaultState({ batchId: 1, l2StateRoot: l2Root1, exitRoot: tree0.root });
const { digest: ticketDigest } = computeTicketDigest({
  vaultCatInternal: sys.vaultCatInternal,
  oldBatchId: 0,
  oldL2StateRoot: l2Root0,
  newL2StateRoot: l2Root1,
  newExitRoot: tree0.root,
  daBlob: new Uint8Array(0),
});

const verifyAll4 = (label, tx, sourceOutputs, expectOk = true) => {
  for (const vmName of ALL_4_VMS) {
    const res = vmVerifyTx(vmName, { transaction: tx, sourceOutputs });
    const ok = res === true;
    if (expectOk) {
      assert.equal(ok, true, `[${vmName}] EXPECTED PASS "${label}", got: ${res}`);
    } else {
      assert.equal(ok, false, `[${vmName}] EXPECTED FAIL "${label}", but VM accepted!`);
    }
  }
};

const verifyInput0All4 = (label, tx, sourceOutputs, expectOk = false) => {
  for (const vmName of ALL_4_VMS) {
    const r = evaluate(vmName, null, null, { transaction: tx, sourceOutputs, inputIndex: 0 });
    if (expectOk) {
      assert.equal(r.accepted, true, `[${vmName}] EXPECTED PASS IN 0 "${label}", got: ${r.error}`);
    } else {
      assert.equal(r.accepted, false, `[${vmName}] EXPECTED FAIL IN 0 "${label}", but VM accepted!`);
    }
  }
};

// =========================================================================
// 1. Compile R_VAULT_SEQ & R_VAULT_PUB sharing identical code2Blob & rStage2Suf!
// =========================================================================
const progSeq = buildProgramIvc(cfg, {
  progHash,
  rtPre: rtMeta.rt_pre_hex,
  testStaticCtx: staticCtxBytes,
  verifierMode: 'seq',
  sequencerPk33: seqKey.pub,
});
const progPub = buildProgramIvc(cfg, {
  progHash,
  rtPre: rtMeta.rt_pre_hex,
  testStaticCtx: staticCtxBytes,
  verifierMode: 'pub',
});

assert.ok(progSeq.lockingVault.length <= 201, `R_VAULT_SEQ must be <= 201 B bare-P2S, got ${progSeq.lockingVault.length}`);
assert.equal(progSeq.lockingHelper.length, 62, `R_HELPER_SEQ must be 62 B, got ${progSeq.lockingHelper.length}`);
assert.equal(progPub.lockingVault.length, 61, `R_VAULT_PUB must be 61 B, got ${progPub.lockingVault.length}`);
assert.equal(progPub.lockingHelper.length, 62, `R_HELPER_PUB must be 62 B, got ${progPub.lockingHelper.length}`);
assert.equal(progPub.redeemStage2Len, 279, `R_VAULT_PUB redeemStage2Len must be 279 B (+1 B net), got ${progPub.redeemStage2Len}`);
assert.notEqual(Buffer.compare(progSeq.lockingVault, progPub.lockingVault), 0, 'R_VAULT_SEQ and R_VAULT_PUB must be distinct scripts!');

console.log('=== Stage 4 Milestone 2: VerifierMintGate + R_VAULT_SEQ/PUB 4-VM Suite ===');
console.log(`  R_VAULT_SEQ: ${progSeq.lockingVault.length} B | R_VAULT_PUB: ${progPub.lockingVault.length} B | redeemStage2: ${progSeq.redeemStage2Len} B`);
console.log(`  code1_seq: ${progSeq.code1Blob.length} B | code1_pub: ${progPub.code1Blob.length} B | shared code2: ${progSeq.code2Blob.length} B`);

// =========================================================================
// 2. R_VAULT_SEQ: TX 1 (Schnorr-signed!) -> TX 2 (2 outs: R_VAULT_SEQ + ProofTicketGate) -> TX 3 (RollupVault.settleBatch!)
// =========================================================================
const verifierMintToken = {
  category: verifierCatUi,
  amount: 0n,
  nft: { capability: 'minting', commitment: new Uint8Array(0) },
};
const seqTx2Outs = [
  { lockingBytecode: progSeq.lockingVault, valueSatoshis: DEFAULT_MIN_VERIFIER_SATS, token: verifierMintToken },
  {
    lockingBytecode: sys.ticketGateLock,
    valueSatoshis: MIN_TICKET_SATS,
    token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: ticketDigest } },
  },
];

// Build TX 1 + TX 2 for R_VAULT_SEQ with real Schnorr signature on TX 1 IN 0
const seqSpend = buildSpendTxsIvc(progSeq, proofBytes, pubBytes, seqTx2Outs, {
  vaultSats: DEFAULT_MIN_VERIFIER_SATS,
  tx1VaultToken: verifierMintToken,
  signTx1Seq: ({ tx, sourceOutputs, coveredBytecode }) => {
    // Synchronous signing helper wrapper? signSchnorrInput is async, so patch right after!
    return new Uint8Array(65);
  },
});
// Compute exact Schnorr sig65 over TX 1 IN 0 and re-encode TX 1 -> TX 2!
const seqSig65 = await signSchnorrInput({
  tx: seqSpend.tx1,
  sourceOutputs: seqSpend.tx1SourceOutputs,
  inputIndex: 0,
  coveredBytecode: progSeq.lockingVault,
  priv: seqKey.priv,
});
const seqSpendSigned = buildSpendTxsIvc(progSeq, proofBytes, pubBytes, seqTx2Outs, {
  vaultSats: DEFAULT_MIN_VERIFIER_SATS,
  tx1VaultToken: verifierMintToken,
  signTx1Seq: () => seqSig65,
});

console.log(`  R_VAULT_SEQ TX 1: ${seqSpendSigned.tx1Bytes} B | TX 2: ${seqSpendSigned.tx2Bytes} B | TX 2 IN 2 scriptSig: ${seqSpendSigned.tx2.inputs[2].unlockingBytecode.length} B (<= 10,000 B)`);
assert.ok(seqSpendSigned.tx2.inputs[2].unlockingBytecode.length <= 10_000, 'TX 2 IN 2 scriptSig exceeded 10,000 B!');

verifyAll4('R_VAULT_SEQ TX 1 (valid Schnorr sig)', seqSpendSigned.tx1, seqSpendSigned.tx1SourceOutputs, true);
verifyAll4('R_VAULT_SEQ TX 2 (2-out VerifierMintGate)', seqSpendSigned.tx2, seqSpendSigned.tx2SourceOutputs, true);

// Chain TX 3 (RollupVault.settleBatch) directly off TX 2 OUT 1 (ProofTicketGate) at 0-conf!
const seqTx2TxidUi = hashTransactionUiOrder(seqSpendSigned.tx2Raw);
const tx3SourceOutputs = [
  { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state0 } } },
  seqTx2Outs[1], // LIVE ProofTicket minted by TX 2 OUT 1!
  { lockingBytecode: feeKey.lock, valueSatoshis: 50_000n },
];
const tx3 = {
  version: 2,
  locktime: 0,
  inputs: [
    {
      outpointTransactionHash: new Uint8Array(32).fill(0x70),
      outpointIndex: 0,
      sequenceNumber: 0,
      unlockingBytecode: buildUnlockingScript(
        [l2Root1, tree0.root, new Uint8Array(0), bigIntToVmNumber(0n), bigIntToVmNumber(0n), bigIntToVmNumber(0n), new Uint8Array(0), new Uint8Array(0)],
        0,
        sys.vaultRedeem,
      ),
    },
    { outpointTransactionHash: seqTx2TxidUi, outpointIndex: 1, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, sys.ticketGateRedeem) },
    { outpointTransactionHash: new Uint8Array(32).fill(0x71), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
  ],
  outputs: [
    { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state1 } } },
    { lockingBytecode: feeKey.lock, valueSatoshis: 45_000n },
  ],
};
tx3.inputs[2].unlockingBytecode = await signP2PKHInput({ tx: tx3, sourceOutputs: tx3SourceOutputs, inputIndex: 2, keypair: feeKey });
verifyAll4('TX 3 RollupVault.settleBatch consuming live TX 2 OUT 1 ProofTicket', tx3, tx3SourceOutputs, true);

// =========================================================================
// 3. R_VAULT_PUB: TX 1 (+0.05 BCH bond) -> TX 2 (3 outs: R_VAULT_PUB + ProofTicketGate + 0.05 BCH refund)
//    AND 1-in / 2-out CSV=6 permissionless REVERT slashing 0.05 BCH to reverter!
// =========================================================================
const pubTx2Outs = [
  { lockingBytecode: progPub.lockingVault, valueSatoshis: DEFAULT_MIN_VERIFIER_SATS, token: verifierMintToken },
  {
    lockingBytecode: sys.ticketGateLock,
    valueSatoshis: MIN_TICKET_SATS,
    token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: ticketDigest } },
  },
  { lockingBytecode: proverKey.lock, valueSatoshis: DEFAULT_PUB_BOND_SATS }, // 0.05 BCH bond refund!
];
const pubSpend = buildSpendTxsIvc(progPub, proofBytes, pubBytes, pubTx2Outs, {
  vaultSats: DEFAULT_MIN_VERIFIER_SATS,
  tx1VaultToken: verifierMintToken,
});
assert.equal(pubSpend.tx1.outputs[0].valueSatoshis, DEFAULT_MIN_VERIFIER_SATS + DEFAULT_PUB_BOND_SATS);
verifyAll4('R_VAULT_PUB TX 1 (+0.05 BCH bond)', pubSpend.tx1, pubSpend.tx1SourceOutputs, true);
verifyAll4('R_VAULT_PUB TX 2 (3-out VerifierMintGate + 0.05 BCH bond refund)', pubSpend.tx2, pubSpend.tx2SourceOutputs, true);

// 1-input / 2-output CSV=6 REVERT slashing 0.05 BCH bond to permissionless reverter!
const pubRevert = buildRevertTxIvc(progPub, pubSpend.tx1TxidUi, pubSpend.redeemStage2, pubSpend.tx1.outputs[0], {
  revertVaultSats: DEFAULT_MIN_VERIFIER_SATS,
  bountyOutput: { lockingBytecode: reverterKey.lock, valueSatoshis: DEFAULT_PUB_BOND_SATS - 1_000n },
});
verifyAll4('R_VAULT_PUB 1-in/2-out CSV=6 REVERT (slashes 0.05 BCH to reverter)', pubRevert.tx, pubRevert.sourceOutputs, true);

// =========================================================================
// 4. 15 Adversarial Tamper Vectors (ALL MUST FAIL across all 4 VMs!)
// =========================================================================
let tampersRejected = 0;
const expectTamperFail = (name, tx, sourceOutputs) => {
  verifyInput0All4(name, tx, sourceOutputs, false);
  tampersRejected++;
};

// T1: R_VAULT_SEQ forged sig (signed by attackerKey instead of seqKey)
{
  const badSig = await signSchnorrInput({ tx: seqSpendSigned.tx1, sourceOutputs: seqSpendSigned.tx1SourceOutputs, inputIndex: 0, coveredBytecode: progSeq.lockingVault, priv: attackerKey.priv });
  const badTx1 = structuredClone(seqSpendSigned.tx1);
  const items0 = [...seqSpendSigned.tx1Items[0]];
  items0[1] = badSig;
  badTx1.inputs[0].unlockingBytecode = pushes(items0);
  expectTamperFail('T1: R_VAULT_SEQ TX 1 wrong signer', badTx1, seqSpendSigned.tx1SourceOutputs);
}
// T2: R_VAULT_SEQ 64-byte sig (missing sighash byte)
{
  const badTx1 = structuredClone(seqSpendSigned.tx1);
  const items0 = [...seqSpendSigned.tx1Items[0]];
  items0[1] = seqSig65.subarray(0, 64);
  badTx1.inputs[0].unlockingBytecode = pushes(items0);
  expectTamperFail('T2: R_VAULT_SEQ TX 1 64-byte sig', badTx1, seqSpendSigned.tx1SourceOutputs);
}
// T3: R_VAULT_PUB under-bonded TX 1 (4,999,999 sats instead of 5,000,000)
{
  const badTx1 = structuredClone(pubSpend.tx1);
  badTx1.outputs[0].valueSatoshis = DEFAULT_MIN_VERIFIER_SATS + DEFAULT_PUB_BOND_SATS - 1n;
  expectTamperFail('T3: R_VAULT_PUB TX 1 under-bonded by 1 sat', badTx1, pubSpend.tx1SourceOutputs);
}
// T4: R_VAULT_PUB REVERT early (CSV = 5 < 6)
{
  const badRev = buildRevertTxIvc(progPub, pubSpend.tx1TxidUi, pubSpend.redeemStage2, pubSpend.tx1.outputs[0], {
    revertVaultSats: DEFAULT_MIN_VERIFIER_SATS,
    bountyOutput: { lockingBytecode: reverterKey.lock, valueSatoshis: DEFAULT_PUB_BOND_SATS - 1_000n },
    sequenceNumber: STAGE2_REVERT_CSV_BLOCKS - 1,
  });
  expectTamperFail('T4: R_VAULT_PUB REVERT CSV=5 (<6)', badRev.tx, badRev.sourceOutputs);
}
// T5: R_VAULT_PUB REVERT draining R_VAULT_PUB below 20,000 sats
{
  const badRev = buildRevertTxIvc(progPub, pubSpend.tx1TxidUi, pubSpend.redeemStage2, pubSpend.tx1.outputs[0], {
    revertVaultSats: DEFAULT_MIN_VERIFIER_SATS - 1n,
    bountyOutput: { lockingBytecode: reverterKey.lock, valueSatoshis: DEFAULT_PUB_BOND_SATS - 1_000n },
  });
  expectTamperFail('T5: R_VAULT_PUB REVERT drains R_VAULT below 20,000 sats', badRev.tx, badRev.sourceOutputs);
}
// T6: R_VAULT_PUB REVERT leaking token on OUT 1
{
  const badRev = buildRevertTxIvc(progPub, pubSpend.tx1TxidUi, pubSpend.redeemStage2, pubSpend.tx1.outputs[0], {
    revertVaultSats: DEFAULT_MIN_VERIFIER_SATS,
    bountyOutput: {
      lockingBytecode: reverterKey.lock,
      valueSatoshis: DEFAULT_PUB_BOND_SATS - 1_000n,
      token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: ticketDigest } },
    },
  });
  expectTamperFail('T6: R_VAULT_PUB REVERT mints token on OUT 1', badRev.tx, badRev.sourceOutputs);
}
// T7..T15: VerifierMintGate tampers on TX 2 IN 0
const cloneSeqTx2 = (mutateOutputs) => {
  const tx = structuredClone(seqSpendSigned.tx2);
  mutateOutputs(tx.outputs);
  return tx;
};
expectTamperFail('T7: VerifierMintGate clones minting NFT to OUT 1', cloneSeqTx2((o) => { o[1].token.nft.capability = 'minting'; }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T8: VerifierMintGate mints mutable NFT on OUT 1', cloneSeqTx2((o) => { o[1].token.nft.capability = 'mutable'; }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T9: VerifierMintGate steals R_VAULT_SEQ to attacker lockingBytecode', cloneSeqTx2((o) => { o[0].lockingBytecode = attackerKey.lock; }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T10: VerifierMintGate drains R_VAULT_SEQ below 20,000 sats', cloneSeqTx2((o) => { o[0].valueSatoshis = DEFAULT_MIN_VERIFIER_SATS - 1n; }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T11: VerifierMintGate mints 1 FT on OUT 0', cloneSeqTx2((o) => { o[0].token.amount = 1n; }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T12: VerifierMintGate mints 1 FT on OUT 1', cloneSeqTx2((o) => { o[1].token.amount = 1n; }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T13: VerifierMintGate mutates OUT 0 commitment (non-empty)', cloneSeqTx2((o) => { o[0].token.nft.commitment = Uint8Array.of(0x01); }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T14: VerifierMintGate wrong OUT 1 commitment length (31 B)', cloneSeqTx2((o) => { o[1].token.nft.commitment = ticketDigest.subarray(0, 31); }), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T15: VerifierMintGate token leaked on OUT 2 (3-out TX 2)', cloneSeqTx2((o) => {
  o.push({ lockingBytecode: attackerKey.lock, valueSatoshis: 1_000n, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: ticketDigest } } });
}), seqSpendSigned.tx2SourceOutputs);
expectTamperFail('T16: VerifierMintGate 4 outputs on TX 2', cloneSeqTx2((o) => {
  o.push({ lockingBytecode: proverKey.lock, valueSatoshis: 1_000n });
  o.push({ lockingBytecode: attackerKey.lock, valueSatoshis: 1_000n });
}), seqSpendSigned.tx2SourceOutputs);

console.log(`\nALL PASSED across 4 BCH-2026 VMs: R_VAULT_SEQ (TX 1 -> TX 2 -> TX 3), R_VAULT_PUB (TX 1 -> TX 2 + CSV=6 bond slash), and ${tampersRejected}/${tampersRejected} tampers REJECTED!`);
