// Stage 4 Milestone 1 — Complete BCH-2026 VM Positive, Adversarial Exploit, IR-vs-Stock Differential,
// cashcheck Recorded Pool Generator, and Genesis Bundle Generator.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createVirtualMachineBch2026, encodeDataPush } from '@bitauth/libauth';
import {
  MIN_VAULT_SATS,
  MIN_DEPOSIT_SATS,
  FORCED_EXIT_BOND_SATS,
  MIN_TICKET_SATS,
  MIN_VERIFIER_SATS,
  T_DEPOSIT_REFUND,
  T_FORCE_EXIT,
  T_FORCE_CANCEL,
  T_INACTIVITY_ESCAPE,
  T_TICKET_STALE,
  beaconLockBytes,
  bigIntToVmNumber,
  binToHex,
  buildExitTree,
  buildUnlockingScript,
  compileSystemContracts,
  computeTicketDigest,
  concat,
  encodeRecordedLine,
  encodeTransaction,
  encodeVaultState,
  getExitProof,
  hashTransaction,
  hexToBin,
  makeKeypair,
  p2pkhLock,
  p2sh32FromRedeem,
  sha256,
  signP2PKHInput,
  signSchnorrInput,
  u32le,
} from '../lib/rollup.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, '..');
const vm = createVirtualMachineBch2026(true);

const HEADER = `${JSON.stringify({
  cashcheck: 'transactions',
  version: 1,
  about: 'Transactions of tests, for cashcheck. They have public keys, signatures, all other arguments and the names of tests, but no private keys.',
})}\n`;

const outpoint = (b) => new Uint8Array(32).fill(b);
const verifyTx = (tx, sourceOutputs) => vm.verify({ transaction: tx, sourceOutputs });

async function runSuite({ label, artifactDir, vaultArtifactDir, recordLines = null, writeGenesis = false }) {
  console.log(`\n=== Running Stage 4 VM Suite [${label}] ===`);

  const vaultCatUi = hexToBin('a1'.repeat(32));
  const verifierCatUi = hexToBin('b2'.repeat(32));

  const sys = compileSystemContracts({ artifactDir, vaultArtifactDir, vaultCatUi, verifierCatUi });
  console.log(`  RollupVault redeemScript: ${sys.vaultRedeem.length} B (budget <= 5,500 B)`);
  assert.ok(sys.vaultRedeem.length <= 5500, `RollupVault redeemScript too large: ${sys.vaultRedeem.length}`);

  const seqKey = await makeKeypair(0x11);
  const aliceKey = await makeKeypair(0x22);
  const bobKey = await makeKeypair(0x33);
  const carolKey = await makeKeypair(0x44);
  const feeKey = await makeKeypair(0x55);

  const emptyPkh = new Uint8Array(20);
  const initAccounts = [
    { acctId: 0, exitEpoch: 0, l1ExitPkh: seqKey.pkh, balance: 0n },
    { acctId: 1, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
    { acctId: 2, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
    { acctId: 3, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
    { acctId: 4, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
    { acctId: 5, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
    { acctId: 6, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
    { acctId: 7, exitEpoch: 0, l1ExitPkh: emptyPkh, balance: 0n },
  ];
  const tree0 = buildExitTree(initAccounts);
  const l2Root0 = sha256(Buffer.from('genesis-l2-root'));
  const state0 = encodeVaultState({ batchId: 0, l2StateRoot: l2Root0, exitRoot: tree0.root });

  // Write genesis bundle & deploy.json for `cashcheck verify-genesis --check-relay`
  if (writeGenesis) {
    const dummyVerifierSeqLock = concat(hexToBin('51'), new Uint8Array(60).fill(0x61)); // 61 B placeholder bare-P2S
    const dummyVerifierPubLock = concat(hexToBin('52'), new Uint8Array(60).fill(0x61)); // 61 B distinct bare-P2S
    const genesisVaultTx = {
      version: 2,
      locktime: 0,
      inputs: [{ outpointTransactionHash: vaultCatUi, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(100).fill(0x51) }],
      outputs: [{
        lockingBytecode: sys.vaultLock,
        valueSatoshis: MIN_VAULT_SATS,
        token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state0 } },
      }],
    };
    const genesisVerifierTx = {
      version: 2,
      locktime: 0,
      inputs: [{ outpointTransactionHash: verifierCatUi, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(100).fill(0x51) }],
      outputs: [
        { lockingBytecode: dummyVerifierSeqLock, valueSatoshis: MIN_VERIFIER_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } } },
        { lockingBytecode: dummyVerifierSeqLock, valueSatoshis: MIN_VERIFIER_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } } },
        { lockingBytecode: dummyVerifierPubLock, valueSatoshis: MIN_VERIFIER_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } } },
        { lockingBytecode: dummyVerifierPubLock, valueSatoshis: MIN_VERIFIER_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array(0) } } },
      ],
    };
    const deploy = {
      schemaVersion: 1,
      system: 'RollupBridge',
      network: 'mainnet',
      categories: {
        vault: { id: binToHex(vaultCatUi) },
        verifier: { id: binToHex(verifierCatUi) },
      },
      params: {
        depositSuffix: binToHex(sys.depositSuffix),
        fexSuffix: binToHex(sys.fexSuffix),
        sampleDepAcctId: binToHex(u32le(1)),
        sampleDepRefundPkh: binToHex(aliceKey.pkh),
        sampleFexAcctId: binToHex(u32le(5)),
        sampleFexDestPkh: binToHex(bobKey.pkh),
        sampleFexNonce: binToHex(u32le(0)),
      },
      externals: {
        VerifierSeq: binToHex(dummyVerifierSeqLock),
        VerifierPub: binToHex(dummyVerifierPubLock),
      },
    };
    const bundle = {
      txs: [
        { rawHex: binToHex(encodeTransaction(genesisVaultTx)) },
        { rawHex: binToHex(encodeTransaction(genesisVerifierTx)) },
      ],
    };
    fs.writeFileSync(path.join(rootDir, 'rollup.deploy.json'), `${JSON.stringify(deploy, null, 2)}\n`);
    fs.writeFileSync(path.join(rootDir, 'setup-txs.json'), `${JSON.stringify(bundle, null, 2)}\n`);
  }

  let passed = 0;
  let rejected = 0;
  const expectPass = (name, tx, sourceOutputs, record = true) => {
    const res = verifyTx(tx, sourceOutputs);
    assert.equal(res, true, `[${label}] EXPECTED PASS "${name}", got: ${res}`);
    passed++;
    if (record && recordLines) recordLines.push(encodeRecordedLine({ tx, sourceOutputs, tests: [name] }));
  };
  const expectFail = (name, tx, sourceOutputs) => {
    const res = verifyTx(tx, sourceOutputs);
    assert.notEqual(res, true, `[${label}] EXPECTED FAIL "${name}", but VM accepted!`);
    rejected++;
  };

  // =========================================================================
  // 1. settleBatch — Empty keep-alive batch (0 dep, 0 forc, 0 wdr, 0 DA)
  // =========================================================================
  const l2Root1 = sha256(Buffer.from('batch-1-l2-root'));
  const state1 = encodeVaultState({ batchId: 1, l2StateRoot: l2Root1, exitRoot: tree0.root });
  const { digest: dig1 } = computeTicketDigest({
    vaultCatInternal: sys.vaultCatInternal,
    oldBatchId: 0,
    oldL2StateRoot: l2Root0,
    newL2StateRoot: l2Root1,
    newExitRoot: tree0.root,
    daBlob: new Uint8Array(0),
  });
  {
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state0 } } },
      { lockingBytecode: sys.ticketGateLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: dig1 } } },
      { lockingBytecode: feeKey.lock, valueSatoshis: 50_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: outpoint(1), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([l2Root1, tree0.root, new Uint8Array(0), bigIntToVmNumber(0n), bigIntToVmNumber(0n), bigIntToVmNumber(0n), new Uint8Array(0), new Uint8Array(0)], 0, sys.vaultRedeem) },
        { outpointTransactionHash: outpoint(2), outpointIndex: 1, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, sys.ticketGateRedeem) },
        { outpointTransactionHash: outpoint(3), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state1 } } },
        { lockingBytecode: feeKey.lock, valueSatoshis: 45_000n },
      ],
    };
    tx.inputs[2].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 2, keypair: feeKey });
    expectPass('settleBatch: empty keep-alive batch', tx, sourceOutputs);
  }

  // =========================================================================
  // 2. settleBatch — MAX CAPACITY (4 deposits, 2 forced exits, 6 withdrawals, 1024 B DA, 46 B beacon, change, fee = 9 in x 9 out!)
  // =========================================================================
  const dep1 = sys.depositInstance(1, aliceKey.pkh);
  const dep2 = sys.depositInstance(2, bobKey.pkh);
  const dep3 = sys.depositInstance(3, carolKey.pkh);
  const dep4 = sys.depositInstance(4, aliceKey.pkh);
  const fex1 = sys.forcedExitInstance(5, bobKey.pkh, 0);
  const fex2 = sys.forcedExitInstance(6, carolKey.pkh, 0);

  const deposits = [
    { acctId: 1, refundPkh: aliceKey.pkh, amount: 100_000n, inst: dep1 },
    { acctId: 2, refundPkh: bobKey.pkh, amount: 200_000n, inst: dep2 },
    { acctId: 3, refundPkh: carolKey.pkh, amount: 150_000n, inst: dep3 },
    { acctId: 4, refundPkh: aliceKey.pkh, amount: 50_000n, inst: dep4 },
  ];
  const forcedExits = [
    { acctId: 5, destPkh: bobKey.pkh, reqNonce: 0, bond: FORCED_EXIT_BOND_SATS, inst: fex1 },
    { acctId: 6, destPkh: carolKey.pkh, reqNonce: 0, bond: FORCED_EXIT_BOND_SATS, inst: fex2 },
  ];
  const withdrawals = [
    { lock25: aliceKey.lock, amount: 10_000n },
    { lock25: bobKey.lock, amount: 20_000n },
    { lock25: carolKey.lock, amount: 30_000n },
    { lock25: aliceKey.lock, amount: 40_000n },
    { lock25: bobKey.lock, amount: 50_000n },
    { lock25: carolKey.lock, amount: 60_000n },
  ];
  const daBlobMax = new Uint8Array(1024).fill(0xab);
  const accounts2 = [
    { acctId: 0, exitEpoch: 0, l1ExitPkh: seqKey.pkh, balance: 400_000n },
    { acctId: 1, exitEpoch: 0, l1ExitPkh: aliceKey.pkh, balance: 50_000n },
    { acctId: 2, exitEpoch: 0, l1ExitPkh: bobKey.pkh, balance: 130_000n },
    { acctId: 3, exitEpoch: 0, l1ExitPkh: carolKey.pkh, balance: 60_000n },
    { acctId: 4, exitEpoch: 0, l1ExitPkh: aliceKey.pkh, balance: 50_000n },
    { acctId: 5, exitEpoch: 1, l1ExitPkh: bobKey.pkh, balance: 0n },
    { acctId: 6, exitEpoch: 1, l1ExitPkh: carolKey.pkh, balance: 0n },
    { acctId: 7, exitEpoch: 0, l1ExitPkh: seqKey.pkh, balance: 0n },
  ];
  const tree2 = buildExitTree(accounts2);
  const l2Root2 = sha256(Buffer.from('batch-2-l2-root'));
  const state2 = encodeVaultState({ batchId: 2, l2StateRoot: l2Root2, exitRoot: tree2.root });
  const { digest: dig2, daHash: daHash2 } = computeTicketDigest({
    vaultCatInternal: sys.vaultCatInternal,
    oldBatchId: 1,
    oldL2StateRoot: l2Root1,
    newL2StateRoot: l2Root2,
    newExitRoot: tree2.root,
    daBlob: daBlobMax,
    deposits,
    forcedExits,
    withdrawals,
  });
  const depMetaMax = concat(...deposits.map((d) => concat(u32le(d.acctId), d.refundPkh)));
  const fexMetaMax = concat(...forcedExits.map((f) => concat(u32le(f.acctId), f.destPkh, u32le(f.reqNonce))));
  const beacon2 = beaconLockBytes(1, daHash2);
  assert.equal(beacon2.length, 46, 'OP_RETURN beacon must be 46 bytes');
  const vaultVal2 = MIN_VAULT_SATS + 500_000n + 400_000n - 210_000n; // 692,000 sats (= 2,000 + 690,000 accounts!)

  const buildMaxSettleTx = async ({
    daBlob = daBlobMax,
    vaultOutVal = vaultVal2,
    ticketDigest = dig2,
    ticketLock = sys.ticketGateLock,
    beaconOut = beacon2,
    extraTokenOut = null,
    feeLock = feeKey.lock,
  } = {}) => {
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state1 } } },
      { lockingBytecode: ticketLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: ticketDigest } } },
      ...deposits.map((d) => ({ lockingBytecode: d.inst.lock, valueSatoshis: d.amount })),
      ...forcedExits.map((f) => ({ lockingBytecode: f.inst.lock, valueSatoshis: f.bond })),
      { lockingBytecode: feeLock, valueSatoshis: 50_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        {
          outpointTransactionHash: outpoint(10),
          outpointIndex: 0,
          sequenceNumber: 0,
          unlockingBytecode: buildUnlockingScript(
            [l2Root2, tree2.root, daBlob, bigIntToVmNumber(4n), bigIntToVmNumber(2n), bigIntToVmNumber(6n), depMetaMax, fexMetaMax],
            0,
            sys.vaultRedeem,
          ),
        },
        { outpointTransactionHash: outpoint(11), outpointIndex: 1, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, sys.ticketGateRedeem) },
        ...deposits.map((d, i) => ({ outpointTransactionHash: outpoint(12 + i), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, d.inst.redeem) })),
        ...forcedExits.map((f, i) => ({ outpointTransactionHash: outpoint(16 + i), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, f.inst.redeem) })),
        { outpointTransactionHash: outpoint(18), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: vaultOutVal, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state2 } } },
        ...withdrawals.map((w) => ({ lockingBytecode: w.lock25, valueSatoshis: w.amount })),
        { lockingBytecode: beaconOut, valueSatoshis: 0n },
        { lockingBytecode: feeKey.lock, valueSatoshis: 40_000n, ...(extraTokenOut ? { token: extraTokenOut } : {}) },
      ],
    };
    tx.inputs[8].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 8, keypair: feeKey });
    return { tx, sourceOutputs };
  };

  {
    const { tx, sourceOutputs } = await buildMaxSettleTx();
    console.log(`  Max TX 3 IN 0 scriptSig (1,024 B DA): ${tx.inputs[0].unlockingBytecode.length} B (limit <= 10,000 B)`);
    assert.ok(tx.inputs[0].unlockingBytecode.length < 10_000, 'TX 3 IN 0 scriptSig >= 10,000 B');
    assert.equal(tx.inputs.length, 9);
    assert.equal(tx.outputs.length, 9);
    // Keep max-capacity 4-distinct-DepositInbox / 2-distinct-ForcedExitQueue VM test unrecorded for cashcheck's single-address-per-contract model;
    // the 1-deposit + 1-forced-exit + 1-withdrawal test right below records both sweep() and include() cleanly!
    expectPass('settleBatch: max capacity 9in x 9out + 1024B DA + 46B beacon', tx, sourceOutputs, false);
  }

  // =========================================================================
  // 2b. settleBatch — Single-instance DepositInbox.sweep + ForcedExitQueue.include + withdrawal (recorded for cashcheck!)
  // =========================================================================
  {
    const singleDep = [deposits[0]];
    const singleForc = [forcedExits[0]];
    const singleWdr = [withdrawals[0]];
    const { digest: digSingle, daHash: daHashSingle } = computeTicketDigest({
      vaultCatInternal: sys.vaultCatInternal,
      oldBatchId: 1,
      oldL2StateRoot: l2Root1,
      newL2StateRoot: l2Root2,
      newExitRoot: tree2.root,
      daBlob: Buffer.from('batch-2-compact-da'),
      deposits: singleDep,
      forcedExits: singleForc,
      withdrawals: singleWdr,
    });
    const depMeta1 = concat(u32le(singleDep[0].acctId), singleDep[0].refundPkh);
    const fexMeta1 = concat(u32le(singleForc[0].acctId), singleForc[0].destPkh, u32le(singleForc[0].reqNonce));
    const singleVaultOut = MIN_VAULT_SATS + singleDep[0].amount + singleForc[0].bond - singleWdr[0].amount;
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state1 } } },
      { lockingBytecode: sys.ticketGateLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: digSingle } } },
      { lockingBytecode: singleDep[0].inst.lock, valueSatoshis: singleDep[0].amount },
      { lockingBytecode: singleForc[0].inst.lock, valueSatoshis: singleForc[0].bond },
      { lockingBytecode: feeKey.lock, valueSatoshis: 50_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        {
          outpointTransactionHash: outpoint(19),
          outpointIndex: 0,
          sequenceNumber: 0,
          unlockingBytecode: buildUnlockingScript(
            [l2Root2, tree2.root, Buffer.from('batch-2-compact-da'), bigIntToVmNumber(1n), bigIntToVmNumber(1n), bigIntToVmNumber(1n), depMeta1, fexMeta1],
            0,
            sys.vaultRedeem,
          ),
        },
        { outpointTransactionHash: outpoint(20), outpointIndex: 1, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, sys.ticketGateRedeem) },
        { outpointTransactionHash: outpoint(21), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, singleDep[0].inst.redeem) },
        { outpointTransactionHash: outpoint(22), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, singleForc[0].inst.redeem) },
        { outpointTransactionHash: outpoint(23), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: singleVaultOut, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state2 } } },
        { lockingBytecode: singleWdr[0].lock25, valueSatoshis: singleWdr[0].amount },
        { lockingBytecode: beaconLockBytes(1, daHashSingle), valueSatoshis: 0n },
        { lockingBytecode: feeKey.lock, valueSatoshis: 45_000n },
      ],
    };
    tx.inputs[4].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 4, keypair: feeKey });
    expectPass('settleBatch: 1 deposit + 1 forced exit + 1 withdrawal + 46B beacon', tx, sourceOutputs, true);
  }

  // Adversarial settleBatch checks
  {
    // 1-sat underpayment
    const { tx, sourceOutputs } = await buildMaxSettleTx({ vaultOutVal: vaultVal2 - 1n });
    expectFail('adversarial: settleBatch 1-sat underpayment', tx, sourceOutputs);
  }
  {
    // 1-bit tampered ticketDigest
    const badDig = Uint8Array.from(dig2);
    badDig[0] ^= 1;
    const { tx, sourceOutputs } = await buildMaxSettleTx({ ticketDigest: badDig });
    expectFail('adversarial: settleBatch tampered ticketDigest', tx, sourceOutputs);
  }
  {
    // daBlob > 1,024 B
    const { tx, sourceOutputs } = await buildMaxSettleTx({ daBlob: new Uint8Array(1025) });
    expectFail('adversarial: settleBatch daBlob 1025 B overflow', tx, sourceOutputs);
  }
  {
    // ProofTicket NFT leaked on change output instead of burned
    const { tx, sourceOutputs } = await buildMaxSettleTx({
      extraTokenOut: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: dig2 } },
    });
    expectFail('adversarial: settleBatch ProofTicket leak on change output', tx, sourceOutputs);
  }
  {
    // Wrong ticketGateLock on IN 1 (attacker P2PKH holding verifier NFT)
    const { tx, sourceOutputs } = await buildMaxSettleTx({ ticketLock: aliceKey.lock });
    tx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 1, keypair: aliceKey });
    expectFail('adversarial: settleBatch non-ProofTicketGate IN 1', tx, sourceOutputs);
  }
  {
    // Malformed OP_RETURN beacon (wrong prefix 0x6a28 instead of 0x6a2c)
    const badBeacon = Uint8Array.from(beacon2);
    badBeacon[1] = 0x28;
    const { tx, sourceOutputs } = await buildMaxSettleTx({ beaconOut: badBeacon });
    expectFail('adversarial: settleBatch malformed OP_RETURN beacon', tx, sourceOutputs);
  }
  {
    // DepositInbox.sweep() smuggling into unchanged batchId
    const depSingle = sys.depositInstance(1, aliceKey.pkh);
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state1 } } },
      { lockingBytecode: sys.ticketGateLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: dig2 } } },
      { lockingBytecode: depSingle.lock, valueSatoshis: MIN_DEPOSIT_SATS },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: outpoint(20), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
        { outpointTransactionHash: outpoint(21), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
        { outpointTransactionHash: outpoint(22), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([], 0, depSingle.redeem) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: MIN_VAULT_SATS, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state1 } } },
      ],
    };
    expectFail('adversarial: DepositInbox.sweep unchanged batchId', tx, sourceOutputs);
  }

  // =========================================================================
  // 3. DepositInbox.refund & ForcedExitQueue.cancel & ProofTicketGate.burnStale
  // =========================================================================
  {
    const sourceOutputs = [{ lockingBytecode: dep1.lock, valueSatoshis: 100_000n }];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [{ outpointTransactionHash: outpoint(30), outpointIndex: 0, sequenceNumber: T_DEPOSIT_REFUND, unlockingBytecode: new Uint8Array(0) }],
      outputs: [{ lockingBytecode: aliceKey.lock, valueSatoshis: 99_000n }],
    };
    const sig = await signSchnorrInput({ tx, sourceOutputs, inputIndex: 0, coveredBytecode: dep1.redeem, priv: aliceKey.priv });
    tx.inputs[0].unlockingBytecode = buildUnlockingScript([aliceKey.pub, sig], 1, dep1.redeem);
    expectPass('DepositInbox.refund: age=144 succeeds', tx, sourceOutputs);

    // age = 143 fails
    const txEarly = structuredClone(tx);
    txEarly.inputs[0].sequenceNumber = T_DEPOSIT_REFUND - 1;
    const sigEarly = await signSchnorrInput({ tx: txEarly, sourceOutputs, inputIndex: 0, coveredBytecode: dep1.redeem, priv: aliceKey.priv });
    txEarly.inputs[0].unlockingBytecode = buildUnlockingScript([aliceKey.pub, sigEarly], 1, dep1.redeem);
    expectFail('adversarial: DepositInbox.refund age=143', txEarly, sourceOutputs);
  }

  {
    const sourceOutputs = [{ lockingBytecode: fex1.lock, valueSatoshis: FORCED_EXIT_BOND_SATS }];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [{ outpointTransactionHash: outpoint(31), outpointIndex: 0, sequenceNumber: T_FORCE_CANCEL, unlockingBytecode: new Uint8Array(0) }],
      outputs: [{ lockingBytecode: bobKey.lock, valueSatoshis: FORCED_EXIT_BOND_SATS - 1_000n }],
    };
    const sig = await signSchnorrInput({ tx, sourceOutputs, inputIndex: 0, coveredBytecode: fex1.redeem, priv: bobKey.priv });
    tx.inputs[0].unlockingBytecode = buildUnlockingScript([bobKey.pub, sig], 2, fex1.redeem);
    expectPass('ForcedExitQueue.cancel: age=288 succeeds', tx, sourceOutputs);

    // age = 287 fails
    const txEarly = structuredClone(tx);
    txEarly.inputs[0].sequenceNumber = T_FORCE_CANCEL - 1;
    const sigEarly = await signSchnorrInput({ tx: txEarly, sourceOutputs, inputIndex: 0, coveredBytecode: fex1.redeem, priv: bobKey.priv });
    txEarly.inputs[0].unlockingBytecode = buildUnlockingScript([bobKey.pub, sigEarly], 2, fex1.redeem);
    expectFail('adversarial: ForcedExitQueue.cancel age=287', txEarly, sourceOutputs);
  }

  {
    const sourceOutputs = [
      { lockingBytecode: sys.ticketGateLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: dig2 } } },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [{ outpointTransactionHash: outpoint(32), outpointIndex: 0, sequenceNumber: T_TICKET_STALE, unlockingBytecode: buildUnlockingScript([], 1, sys.ticketGateRedeem) }],
      outputs: [{ lockingBytecode: feeKey.lock, valueSatoshis: 800n }],
    };
    expectPass('ProofTicketGate.burnStale: age=144 succeeds', tx, sourceOutputs);

    // age = 143 fails
    const txEarly = structuredClone(tx);
    txEarly.inputs[0].sequenceNumber = T_TICKET_STALE - 1;
    expectFail('adversarial: ProofTicketGate.burnStale age=143', txEarly, sourceOutputs);

    // wrong commitment length (104 B) fails (Round-3 live cashcheck catch!)
    const badSo = [{ lockingBytecode: sys.ticketGateLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: state2 } } }];
    expectFail('adversarial: ProofTicketGate.burnStale 104 B commitment', tx, badSo);

    // minting NFT (33 B category) fails
    const mintSo = [{ lockingBytecode: sys.ticketGateLock, valueSatoshis: MIN_TICKET_SATS, token: { category: verifierCatUi, amount: 0n, nft: { capability: 'minting', commitment: dig2 } } }];
    expectFail('adversarial: ProofTicketGate.burnStale minting NFT', tx, mintSo);
  }

  // =========================================================================
  // 4. enterEscapeByCensorship + ForcedExitQueue.triggerEscape (with IN 2 fee input!)
  // =========================================================================
  const fexAlice = sys.forcedExitInstance(1, aliceKey.pkh, 0); // Account 1 has balance = 50,000, exitEpoch = 0
  const proof1 = getExitProof(tree2, 1);
  const state2Esc = encodeVaultState({ batchId: 2, mode: 1, l2StateRoot: l2Root2, exitRoot: tree2.root });

  const buildCensorEscapeTx = async ({ seqNum = T_FORCE_EXIT, bondVal = FORCED_EXIT_BOND_SATS, acct = proof1.acct, peerAcct = proof1.peerAcct, s0 = proof1.s0, s1 = proof1.s1, useCancelOnIn1 = false } = {}) => {
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: vaultVal2, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state2 } } },
      { lockingBytecode: fexAlice.lock, valueSatoshis: bondVal },
      { lockingBytecode: feeKey.lock, valueSatoshis: 10_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: outpoint(40), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([acct, peerAcct, s0, s1], 1, sys.vaultRedeem) },
        { outpointTransactionHash: outpoint(41), outpointIndex: 0, sequenceNumber: seqNum, unlockingBytecode: buildUnlockingScript([], 1, fexAlice.redeem) },
        { outpointTransactionHash: outpoint(42), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: vaultVal2, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state2Esc } } },
        { lockingBytecode: aliceKey.lock, valueSatoshis: bondVal },
        { lockingBytecode: feeKey.lock, valueSatoshis: 8_000n },
      ],
    };
    if (useCancelOnIn1) {
      const sig = await signSchnorrInput({ tx, sourceOutputs, inputIndex: 1, coveredBytecode: fexAlice.redeem, priv: aliceKey.priv });
      tx.inputs[1].unlockingBytecode = buildUnlockingScript([aliceKey.pub, sig], 2, fexAlice.redeem);
    }
    tx.inputs[2].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 2, keypair: feeKey });
    return { tx, sourceOutputs };
  };

  {
    const { tx, sourceOutputs } = await buildCensorEscapeTx();
    expectPass('enterEscapeByCensorship: aged ForcedExitQueue (age=144) succeeds', tx, sourceOutputs);
  }
  {
    // C1-C1: age = 143 fails
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ seqNum: T_FORCE_EXIT - 1 });
    expectFail('adversarial C1-C1: enterEscapeByCensorship age=143', tx, sourceOutputs);
  }
  {
    // C1-C1: sequenceNumber = 0xffffffff (BIP68 disabled!) fails
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ seqNum: 0xffffffff });
    expectFail('adversarial C1-C1: enterEscapeByCensorship BIP68 disabled (0xffffffff)', tx, sourceOutputs);
  }
  {
    // C1-C1: ForcedExitQueue.cancel() at IN 1 fails
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ seqNum: T_FORCE_CANCEL, useCancelOnIn1: true });
    expectFail('adversarial C1-C1: ForcedExitQueue.cancel() at IN 1', tx, sourceOutputs);
  }
  {
    // C1-C2: malformed 35-byte AccountLeaf fails auto-enforced struct length check
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ peerAcct: proof1.peerAcct.slice(0, 35) });
    expectFail('adversarial C1-C2: truncated 35 B peerAcct struct', tx, sourceOutputs);
  }
  {
    // C1-C4: bad Merkle sibling fails
    const badS0 = Uint8Array.from(proof1.s0);
    badS0[0] ^= 0xff;
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ s0: badS0 });
    expectFail('adversarial C1-C4: forged exitRoot Merkle proof', tx, sourceOutputs);
  }
  {
    // C1-C4: bond below 200,000 sats fails
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ bondVal: FORCED_EXIT_BOND_SATS - 1n });
    expectFail('adversarial C1-C4: ForcedExitQueue bond 199,999 sats', tx, sourceOutputs);
  }
  {
    // Zero-balance Account 5 cannot trigger censorship escape!
    const proof5 = getExitProof(tree2, 5);
    const { tx, sourceOutputs } = await buildCensorEscapeTx({ acct: proof5.acct, peerAcct: proof5.peerAcct, s0: proof5.s0, s1: proof5.s1 });
    expectFail('adversarial R2-C2: zero-balance account enterEscapeByCensorship', tx, sourceOutputs);
  }

  // =========================================================================
  // 5. enterEscapeByInactivity (T_INACTIVITY_ESCAPE = 4,320 blocks)
  // =========================================================================
  {
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: vaultVal2, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state2 } } },
      { lockingBytecode: feeKey.lock, valueSatoshis: 10_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: outpoint(50), outpointIndex: 0, sequenceNumber: T_INACTIVITY_ESCAPE, unlockingBytecode: buildUnlockingScript([], 2, sys.vaultRedeem) },
        { outpointTransactionHash: outpoint(51), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: vaultVal2, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: state2Esc } } },
        { lockingBytecode: feeKey.lock, valueSatoshis: 8_000n },
      ],
    };
    tx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 1, keypair: feeKey });
    expectPass('enterEscapeByInactivity: age=4320 succeeds', tx, sourceOutputs);

    const txEarly = structuredClone(tx);
    txEarly.inputs[0].sequenceNumber = T_INACTIVITY_ESCAPE - 1;
    txEarly.inputs[1].unlockingBytecode = await signP2PKHInput({ tx: txEarly, sourceOutputs, inputIndex: 1, keypair: feeKey });
    expectFail('adversarial: enterEscapeByInactivity age=4319', txEarly, sourceOutputs);
  }

  // =========================================================================
  // 6. escapeWithdraw — Full sequential exit of ALL non-zero accounts (0..4, incl. Account 0 sequencer!) + last-user 2,000-sat invariant!
  // =========================================================================
  let curVaultVal = vaultVal2;
  let curMask = 0;
  for (const acctObj of accounts2.filter((a) => a.balance > 0n)) {
    const p = getExitProof(tree2, acctObj.acctId);
    const oldSt = encodeVaultState({ batchId: 2, mode: 1, l2StateRoot: l2Root2, exitRoot: tree2.root, claimedMask: curMask });
    const nextMask = curMask | (1 << acctObj.acctId);
    const newSt = encodeVaultState({ batchId: 2, mode: 1, l2StateRoot: l2Root2, exitRoot: tree2.root, claimedMask: nextMask });
    const nextVaultVal = curVaultVal - acctObj.balance;

    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: curVaultVal, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: oldSt } } },
      { lockingBytecode: feeKey.lock, valueSatoshis: 10_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: outpoint(60 + acctObj.acctId), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([p.acct, p.peerAcct, p.s0, p.s1], 3, sys.vaultRedeem) },
        { outpointTransactionHash: outpoint(70 + acctObj.acctId), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: nextVaultVal, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: newSt } } },
        { lockingBytecode: p2pkhLock(acctObj.l1ExitPkh), valueSatoshis: acctObj.balance },
        { lockingBytecode: feeKey.lock, valueSatoshis: 8_000n },
      ],
    };
    tx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 1, keypair: feeKey });
    expectPass(`escapeWithdraw: Account ${acctObj.acctId} exits ${acctObj.balance} sats (mask ${curMask}->${nextMask})`, tx, sourceOutputs);

    // Double-claim immediately rejected!
    const dblSo = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: nextVaultVal + acctObj.balance, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: newSt } } },
      { lockingBytecode: feeKey.lock, valueSatoshis: 10_000n },
    ];
    const dblTx = structuredClone(tx);
    dblTx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx: dblTx, sourceOutputs: dblSo, inputIndex: 1, keypair: feeKey });
    expectFail(`adversarial: escapeWithdraw double-claim Account ${acctObj.acctId}`, dblTx, dblSo);

    // Wrong payout address rejected!
    const stealTx = structuredClone(tx);
    stealTx.outputs[1].lockingBytecode = feeKey.lock;
    stealTx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx: stealTx, sourceOutputs, inputIndex: 1, keypair: feeKey });
    expectFail(`adversarial: escapeWithdraw redirect Account ${acctObj.acctId} payout`, stealTx, sourceOutputs);

    curVaultVal = nextVaultVal;
    curMask = nextMask;
  }
  assert.equal(curVaultVal, MIN_VAULT_SATS, 'After ALL accounts withdraw, Vault must still hold exact MIN_VAULT_SATS (2,000)!');

  // Test Account 7 bit (1 << 7 = 128 — previously crashed bytes1(1<<7) in v1!)
  {
    const accts7 = accounts2.map((a) => (a.acctId === 7 ? { ...a, balance: 25_000n } : a));
    const tree7 = buildExitTree(accts7);
    const p7 = getExitProof(tree7, 7);
    const stOld = encodeVaultState({ batchId: 2, mode: 1, l2StateRoot: l2Root2, exitRoot: tree7.root, claimedMask: 0x7f });
    const stNew = encodeVaultState({ batchId: 2, mode: 1, l2StateRoot: l2Root2, exitRoot: tree7.root, claimedMask: 0xff });
    const sourceOutputs = [
      { lockingBytecode: sys.vaultLock, valueSatoshis: 27_000n, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: stOld } } },
      { lockingBytecode: feeKey.lock, valueSatoshis: 10_000n },
    ];
    const tx = {
      version: 2,
      locktime: 0,
      inputs: [
        { outpointTransactionHash: outpoint(80), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: buildUnlockingScript([p7.acct, p7.peerAcct, p7.s0, p7.s1], 3, sys.vaultRedeem) },
        { outpointTransactionHash: outpoint(81), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) },
      ],
      outputs: [
        { lockingBytecode: sys.vaultLock, valueSatoshis: 2_000n, token: { category: vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: stNew } } },
        { lockingBytecode: seqKey.lock, valueSatoshis: 25_000n },
      ],
    };
    tx.inputs[1].unlockingBytecode = await signP2PKHInput({ tx, sourceOutputs, inputIndex: 1, keypair: feeKey });
    expectPass('escapeWithdraw: Account 7 (bit 128, mask 0x7f->0xff) succeeds', tx, sourceOutputs);
  }

  console.log(`  [${label}] PASSED: ${passed} positive txs accepted, ${rejected} adversarial exploits rejected!`);
}

// Run BOTH: (1) Exact cashcheck artifact config (IR companions + stock RollupVault -> recorded pool + genesis bundle),
// AND (2) Full CashIR (--ir) differential check across all 4 contracts!
const recorded = [];
await runSuite({
  label: 'cashcheck-canonical (IR companions + stock RollupVault)',
  artifactDir: path.join(rootDir, 'artifacts'),
  vaultArtifactDir: path.join(rootDir, 'artifacts-stock'),
  recordLines: recorded,
  writeGenesis: true,
});

await runSuite({
  label: 'full-CashIR-v2 differential (--ir all 4 contracts)',
  artifactDir: path.join(rootDir, 'artifacts'),
  vaultArtifactDir: path.join(rootDir, 'artifacts'),
  recordLines: null,
  writeGenesis: false,
});

const recDir = path.join(rootDir, 'cashcheck-recorded');
fs.mkdirSync(recDir, { recursive: true });
fs.writeFileSync(path.join(recDir, '.gitignore'), '*\n');
fs.writeFileSync(path.join(recDir, 'rollup-vault.test.jsonl'), HEADER + recorded.join(''));
console.log(`\nWrote ${recorded.length} verified transactions to ${path.join(recDir, 'rollup-vault.test.jsonl')}`);
