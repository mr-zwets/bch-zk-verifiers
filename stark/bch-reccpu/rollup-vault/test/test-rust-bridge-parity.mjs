#!/usr/bin/env node
// Cross-Language Golden Parity & Negative Guest Test:
//   Rust RV32IM Guest (`rust_rollup_bridge.elf`) <-> JS (`lib/rollup.mjs` + `lib/bridge-witness.mjs`)
//   <-> CashScript (`RollupVault.cash` on `libauth` BCH-2026 VM) <-> `ctx.mjs` TX 2 CTX!
import assert from 'node:assert/strict';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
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
  hexToBin,
  makeKeypair,
  MIN_TICKET_SATS,
  MIN_VAULT_SATS,
  MIN_VERIFIER_SATS,
  p2pkhLock,
  signP2PKHInput,
  u32le,
} from '../lib/rollup.mjs';
import {
  applyBridgeBatch,
  compileBridgeElf,
  encodeBridgeWitness,
  p2L2Root,
  runBridgeEmu,
} from '../lib/bridge-witness.mjs';
import { ctxOf } from '../../../recursive-whir/onchain/lib/ctx.mjs';
import { VMS } from '../../../recursive-rv32im/onchain/lib/vm.mjs';
import { buildProgramIvc } from '../../onchain/tx-ivc.mjs';
import { PLONK64_DEV8_CFG } from '../../onchain/lib/l1_plonk_air_cashvm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const ART_IR = path.join(ROOT, 'artifacts');
const ART_STOCK = path.join(ROOT, 'artifacts-stock');

const assertEqHex = (a, b, label) => {
  const ha = typeof a === 'string' ? a : binToHex(a);
  const hb = typeof b === 'string' ? b : binToHex(b);
  assert.equal(ha, hb, `${label} mismatch:\n  got: ${ha}\n  exp: ${hb}`);
};

async function main() {
  console.log('=== Stage 4 Cross-Language Rust <-> JS <-> CashScript Parity Test ===');

  const kpSeq = await makeKeypair(0x11);
  const kpAlice = await makeKeypair(0x22);
  const kpBob = await makeKeypair(0x33);
  const kpCarol = await makeKeypair(0x44);
  const kpGriefer = await makeKeypair(0x55);

  // Distinct non-repeating deployment categories
  const vaultCatUi = hexToBin('0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20');
  const verifierCatUi = hexToBin('a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0');

  const sys = compileSystemContracts({
    artifactDir: ART_IR,
    vaultArtifactDir: ART_STOCK,
    vaultCatUi,
    verifierCatUi,
  });

  // Step 3 of Acyclic Genesis DAG: compile rust_rollup_bridge.elf pinned to live (vaultCat, ticketGateHash, seqExitPkh)
  const elfPath = compileBridgeElf({
    vaultCatInternal: sys.vaultCatInternal,
    ticketGateHash: sys.ticketGateHash,
    sequencerExitPkh: kpSeq.pkh,
  });
  console.log(`  Compiled pinned ELF: ${elfPath}`);

  // Build real bare-P2S R_VAULT_SEQ (105 B) & R_VAULT_PUB (61 B) locking bytecodes
  const dummyProgHash = new Uint8Array(40).fill(0x42);
  const dummyRtPre = new Uint8Array(32).fill(0x24);
  const progSeq = buildProgramIvc(PLONK64_DEV8_CFG, {
    rtPre: dummyRtPre,
    progHash: dummyProgHash,
    verifierMode: 'seq',
    sequencerPk33: kpSeq.pub,
  });
  const progPub = buildProgramIvc(PLONK64_DEV8_CFG, {
    rtPre: dummyRtPre,
    progHash: dummyProgHash,
    verifierMode: 'pub',
  });
  assert.equal(progSeq.lockingVault.length, 105, 'R_VAULT_SEQ must be 105 B');
  assert.equal(progPub.lockingVault.length, 61, 'R_VAULT_PUB must be 61 B');

  // Initial 8-account L2 state
  const makeInitialAccounts = () => [
    { acctId: 0, exitEpoch: 0, l1ExitPkh: kpSeq.pkh, balance: 50_000n },
    { acctId: 1, exitEpoch: 0, l1ExitPkh: kpAlice.pkh, balance: 150_000n },
    { acctId: 2, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
    { acctId: 3, exitEpoch: 0, l1ExitPkh: kpCarol.pkh, balance: 80_000n },
    { acctId: 4, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
    { acctId: 5, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
    { acctId: 6, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
    { acctId: 7, exitEpoch: 0, l1ExitPkh: new Uint8Array(20), balance: 0n },
  ];

  // Test Cases:
  //   1. R_VAULT_SEQ (n_out = 2, 105 B) with 2 deposits, 2 forced exits (1 valid + 1 Case-2 slash!), 4 transfers, 2 withdrawals, 256 B DA
  //   2. R_VAULT_PUB (n_out = 3, 61 B + bond refund) with MAX 1,024 B DA blob stress test!
  const cases = [
    {
      name: 'SEQ (n_out=2, 105 B, 2 dep + 2 fex [1 valid + 1 Case-2 slash] + 4 xfer + 2 wdr + 256 B DA)',
      nOut: 2,
      rVault: progSeq.lockingVault,
      out0Val: 20_000n,
      out1Val: MIN_TICKET_SATS,
      out2Val: 0n,
      out2Lock: new Uint8Array(25),
      daBlob: Uint8Array.from({ length: 256 }, (_, i) => (i * 37 + 13) & 0xff),
    },
    {
      name: 'PUB (n_out=3, 61 B + bond refund, 768 B DA blob stress test)',
      nOut: 3,
      rVault: progPub.lockingVault,
      out0Val: 25_000n,
      out1Val: 1_500n,
      out2Val: 5_000_000n,
      out2Lock: kpAlice.lock,
      daBlob: Uint8Array.from({ length: 768 }, (_, i) => (i * 73 + 5) & 0xff),
    },
  ];

  let lastGoodCase = null;

  for (const tc of cases) {
    const accountsBefore = makeInitialAccounts();
    const deposits = [
      { acctId: 1, refundPkh: kpAlice.pkh, amount: 40_000n }, // top-up existing
      { acctId: 2, refundPkh: kpBob.pkh, amount: 120_000n },  // initializes empty acct 2 pkh
    ];
    const forcedExits = [
      // Valid forced exit on acct 1 (balance 150k + 40k = 190k -> paid out, epoch 0 -> 1, bond 200k -> acct 0)
      { acctId: 1, destPkh: kpAlice.pkh, reqNonce: 0, bond: FORCED_EXIT_BOND_SATS },
      // Invalid Case-2 forced exit on zero-balance acct 5 -> NO payout, bond 200k slashed to acct 0!
      { acctId: 5, destPkh: kpGriefer.pkh, reqNonce: 0, bond: FORCED_EXIT_BOND_SATS },
    ];
    const ops = [
      { type: 'transfer', from: 2, to: 3, amount: 25_000n, fee: 500n },
      { type: 'transfer', from: 3, to: 2, amount: 5_000n, fee: 200n },
      { type: 'transfer', from: 2, to: 0, amount: 10_000n, fee: 300n },
      { type: 'transfer', from: 3, to: 1, amount: 12_000n, fee: 100n },
      { type: 'withdraw', from: 2, amount: 30_000n, destPkh: kpBob.pkh },
      { type: 'withdraw', from: 3, amount: 15_000n, destPkh: kpCarol.pkh },
    ];

    const res = applyBridgeBatch({
      vaultCatInternal: sys.vaultCatInternal,
      oldBatchId: 0,
      accountsBefore,
      deposits,
      forcedExits,
      ops,
      daBlob: tc.daBlob,
    });

    // Verify conservation of value in L2 accounts
    const sumBefore = accountsBefore.reduce((a, x) => a + x.balance, 0n);
    const sumDep = deposits.reduce((a, x) => a + x.amount, 0n);
    const sumBond = forcedExits.reduce((a, x) => a + x.bond, 0n);
    const sumWdr = res.withdrawals.reduce((a, x) => a + x.amount, 0n);
    const sumAfter = res.accountsAfter.reduce((a, x) => a + x.balance, 0n);
    assert.equal(sumBefore + sumDep + sumBond - sumWdr, sumAfter, 'L2 satoshi conservation');
    assert.equal(res.withdrawals.length, 3, '1 valid forced-exit + 2 L2 withdrawals');
    assert.equal(res.accountsAfter[1].exitEpoch, 1, 'forced-exit bumped acct 1 epoch');

    // Construct real TX 2 outputs and compute canonical ctxOf(tx2Outputs)
    const tx2Outputs = [
      {
        lockingBytecode: tc.rVault,
        valueSatoshis: tc.out0Val,
        token: {
          category: sys.verifierCatUi,
          amount: 0n,
          nft: { capability: 'minting', commitment: new Uint8Array(0) },
        },
      },
      {
        lockingBytecode: sys.ticketGateLock,
        valueSatoshis: tc.out1Val,
        token: {
          category: sys.verifierCatUi,
          amount: 0n,
          nft: { capability: 'none', commitment: res.ticketDigest },
        },
      },
    ];
    if (tc.nOut === 3) {
      tx2Outputs.push({ lockingBytecode: tc.out2Lock, valueSatoshis: tc.out2Val });
    }
    const ctxInfo = ctxOf(tx2Outputs);
    const ctxHex = binToHex(ctxInfo.bytes);

    // Encode witness & emulate Rust RV32IM ELF!
    const wit = encodeBridgeWitness({
      oldBatchId: 0,
      accountsBefore,
      deposits,
      forcedExits,
      ops,
      daBlob: tc.daBlob,
      nOut: tc.nOut,
      out0Val: tc.out0Val,
      verifierCatInternal: sys.verifierCatInternal,
      rVaultBytes: tc.rVault,
      out1Val: tc.out1Val,
      out2Val: tc.out2Val,
      out2Lock25: tc.out2Lock,
    });

    const emu = runBridgeEmu({ elfPath, witnessBytes: wit.bytes, ctxHex });
    assert.equal(emu.exit_code, 0, `${tc.name}: expected exit_code=0, got ${emu.exit_code}`);
    assert.ok(emu.rom_words <= 1024, `rom_words ${emu.rom_words} > 1024`);
    assert.ok(emu.init_words <= 1024, `init_words ${emu.init_words} > 1024`);
    assert.ok(emu.total_cycles <= 262080, `cycles ${emu.total_cycles} > 262080`);
    assert.ok(emu.k_chunks > 0 && emu.k_chunks <= 64, `k_chunks ${emu.k_chunks} > 64`);
    assertEqHex(emu.pub_out_hex, res.ticketDigest, `${tc.name}: Rust pub_out vs JS ticketDigest`);

    // 3-WAY PARITY: Now settle that EXACT Rust-computed ticketDigest through CashScript RollupVault.cash on libauth BCH-2026 VM!
    const oldState = encodeVaultState({
      version: 1,
      mode: 0,
      batchId: 0,
      l2StateRoot: res.oldL2StateRoot,
      exitRoot: buildExitTree(accountsBefore).root,
      claimedMask: 0,
    });
    const newState = encodeVaultState({
      version: 1,
      mode: 0,
      batchId: 1,
      l2StateRoot: res.newL2StateRoot,
      exitRoot: res.newExitRoot,
      claimedMask: 0,
    });

    const vaultInSats = MIN_VAULT_SATS + sumBefore;
    const vaultOutSats = MIN_VAULT_SATS + sumAfter;
    const depInsts = deposits.map((d) => sys.depositInstance(d.acctId, d.refundPkh));
    const fexInsts = forcedExits.map((f) => sys.forcedExitInstance(f.acctId, f.destPkh, f.reqNonce));

    const sourceOutputs = [
      {
        lockingBytecode: sys.vaultLock,
        valueSatoshis: vaultInSats,
        token: { category: sys.vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: oldState } },
      },
      {
        lockingBytecode: sys.ticketGateLock,
        valueSatoshis: tc.out1Val,
        token: { category: sys.verifierCatUi, amount: 0n, nft: { capability: 'none', commitment: hexToBin(emu.pub_out_hex) } },
      },
      ...deposits.map((d, i) => ({ lockingBytecode: depInsts[i].lock, valueSatoshis: d.amount })),
      ...forcedExits.map((f, i) => ({ lockingBytecode: fexInsts[i].lock, valueSatoshis: f.bond })),
      { lockingBytecode: kpSeq.lock, valueSatoshis: 50_000n }, // fee payer
    ];
    const outputs = [
      {
        lockingBytecode: sys.vaultLock,
        valueSatoshis: vaultOutSats,
        token: { category: sys.vaultCatUi, amount: 0n, nft: { capability: 'mutable', commitment: newState } },
      },
      ...res.withdrawals.map((w) => ({ lockingBytecode: w.lock25, valueSatoshis: w.amount })),
      { lockingBytecode: beaconLockBytes(0, res.daHash), valueSatoshis: 0n },
    ];
    const tx3 = {
      version: 2,
      locktime: 0,
      inputs: sourceOutputs.map((_, idx) => ({
        outpointTransactionHash: new Uint8Array(32).fill(0x70 + idx),
        outpointIndex: 0,
        sequenceNumber: 0xffffffff,
        unlockingBytecode: new Uint8Array(0),
      })),
      outputs,
    };

    // Build RollupVault.settleBatch unlock script using the Rust-emitted pub_out_hex ticket!
    const depMeta = concat(...deposits.map((d) => concat(u32le(d.acctId), d.refundPkh)));
    const fexMeta = concat(...forcedExits.map((f) => concat(u32le(f.acctId), f.destPkh, u32le(f.reqNonce))));

    tx3.inputs[0].unlockingBytecode = buildUnlockingScript(
      [
        res.newL2StateRoot,
        res.newExitRoot,
        tc.daBlob,
        bigIntToVmNumber(BigInt(deposits.length)),
        bigIntToVmNumber(BigInt(forcedExits.length)),
        bigIntToVmNumber(BigInt(res.withdrawals.length)),
        depMeta,
        fexMeta,
      ],
      0, // settleBatch
      sys.vaultRedeem,
    );
    tx3.inputs[1].unlockingBytecode = buildUnlockingScript([], 0, sys.ticketGateRedeem);
    for (let i = 0; i < deposits.length; i++) {
      tx3.inputs[2 + i].unlockingBytecode = buildUnlockingScript([], 0, depInsts[i].redeem);
    }
    for (let i = 0; i < forcedExits.length; i++) {
      tx3.inputs[2 + deposits.length + i].unlockingBytecode = buildUnlockingScript([], 0, fexInsts[i].redeem);
    }
    const feeIdx = 2 + deposits.length + forcedExits.length;
    tx3.inputs[feeIdx].unlockingBytecode = await signP2PKHInput({
      tx: tx3,
      sourceOutputs,
      inputIndex: feeIdx,
      keypair: kpSeq,
    });

    // Verify ALL inputs of TX 3 on libauth BCH-2026 standard VM!
    const vr = VMS.bchStd.verify({ sourceOutputs, transaction: tx3 });
    assert.equal(vr, true, `${tc.name}: RollupVault TX 3 verify failed: ${vr}`);

    console.log(
      `  [PASS] ${tc.name}\n` +
      `         rom=${emu.rom_words}/1024 init=${emu.init_words}/1024 cycles=${emu.total_cycles}/262080 K=${emu.k_chunks} p2=${emu.total_p2_calls} prog_hash=${emu.prog_hash_gl16.slice(0, 16)}...`,
    );

    if (!lastGoodCase) {
      lastGoodCase = { tc, accountsBefore, deposits, forcedExits, ops, wit, ctxHex };
    }
  }

  // Adversarial Negative Guest Tests (8/8 MUST return exit_code != 0!)
  const { tc, accountsBefore, deposits, forcedExits, ops, wit, ctxHex } = lastGoodCase;
  const negTests = [
    {
      name: 'tampered CTX limb',
      run: () => {
        const badCtx = hexToBin(ctxHex);
        badCtx[0] ^= 0x01;
        return runBridgeEmu({ elfPath, witnessBytes: wit.bytes, ctxHex: binToHex(badCtx) });
      },
    },
    {
      name: 'wrong PINNED_SEQ_EXIT_PKH on account 0',
      run: () => {
        const badAccts = accountsBefore.map((a) => ({ ...a, l1ExitPkh: Uint8Array.from(a.l1ExitPkh) }));
        badAccts[0].l1ExitPkh[0] ^= 0xff;
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore: badAccts, deposits, forcedExits, ops, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: tc.out0Val, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: tc.rVault, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
    {
      name: 'deposit amount < 10,000 sats',
      run: () => {
        const badDep = [{ ...deposits[0], amount: 9_999n }, deposits[1]];
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore, deposits: badDep, forcedExits, ops, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: tc.out0Val, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: tc.rVault, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
    {
      name: 'forced-exit bond < 200,000 sats',
      run: () => {
        const badFex = [{ ...forcedExits[0], bond: 199_999n }, forcedExits[1]];
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore, deposits, forcedExits: badFex, ops, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: tc.out0Val, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: tc.rVault, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
    {
      name: 'L2 transfer overdraft',
      run: () => {
        const badOps = [{ type: 'transfer', from: 2, to: 3, amount: 999_999n, fee: 0n }];
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore, deposits, forcedExits, ops: badOps, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: tc.out0Val, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: tc.rVault, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
    {
      name: 'L2 withdrawal < 1,000 sats',
      run: () => {
        const badOps = [{ type: 'withdraw', from: 2, amount: 999n, destPkh: kpBob.pkh }];
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore, deposits, forcedExits, ops: badOps, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: tc.out0Val, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: tc.rVault, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
    {
      name: 'TX 2 OUT 0 value < 20,000 sats',
      run: () => {
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore, deposits, forcedExits, ops, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: 19_999n, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: tc.rVault, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
    {
      name: 'TX 2 OUT 0 r_vault_len not in {61, 105}',
      run: () => {
        const badLock = concat(tc.rVault, Uint8Array.of(0x61)); // 106 B
        const w = encodeBridgeWitness({
          oldBatchId: 0, accountsBefore, deposits, forcedExits, ops, daBlob: tc.daBlob,
          nOut: tc.nOut, out0Val: tc.out0Val, verifierCatInternal: sys.verifierCatInternal,
          rVaultBytes: badLock, out1Val: tc.out1Val,
        });
        return runBridgeEmu({ elfPath, witnessBytes: w.bytes, ctxHex });
      },
    },
  ];

  for (const nt of negTests) {
    const r = nt.run();
    assert.notEqual(r.exit_code, 0, `Negative test "${nt.name}" unexpectedly succeeded!`);
    console.log(`  [REJECTED exit=${r.exit_code}] ${nt.name}`);
  }

  console.log(`\nALL PARITY & NEGATIVE GUEST CHECKS PASSED (2/2 3-way parity + ${negTests.length}/${negTests.length} tampers rejected)!`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
