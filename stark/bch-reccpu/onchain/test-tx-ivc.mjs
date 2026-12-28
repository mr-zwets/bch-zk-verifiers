// Comprehensive 4-VM E2E Real-Proof + Adversarial Tamper Test Suite for the
// 2-Transaction Atomic Multi-Chunk IVC Verifier (`onchain/tx-ivc.mjs`: `L1_PLONK_64K`,
// `TX 1 ~80.1 KB` + `TX 2 ~39.1 KB`, CashToken custody, live `CTX`, `CSV=6` revert, `128.3113 b` E2E at `K = 64`!).
//
// Usage:
//   node bch-zk-verifiers/stark/bch-reccpu/onchain/test-tx-ivc.mjs [--program rust_rollup_pq_32tx|rust_spv_header_chain] [--prod|--dev8] [--token] [--proof-dir <dir>]
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';
import {ctxOf} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {PLONK64_PROD_CFG, PLONK64_DEV8_CFG} from './lib/l1_plonk_air_cashvm.mjs';
import {
  buildProgramIvc, buildSpendTxsIvc, buildRevertTxIvc,
  TX1_N_INPUTS, TX2_N_INPUTS, TX1_INPUT_LABELS, TX2_INPUT_LABELS,
  STAGE2_REVERT_CSV_BLOCKS, PROG_HASH_IVC_HEX, RT_PRE_IVC_DEV8_HEX,
} from './tx-ivc.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/bch-reccpu-prover');

const hex = (b) => Buffer.from(b).toString('hex');
const fromHex = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
const flipByte = (buf, idx) => { const c = Uint8Array.from(buf); c[idx] ^= 1; return c; };

function parseCli(argv) {
  const opts = {program: 'rust_rollup_pq_32tx', mode: 'dev8', token: true, proofDir: null};
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--prod') opts.mode = 'prod';
    else if (a === '--dev8' || a === '--dev') opts.mode = 'dev8';
    else if (a === '--token') opts.token = true;
    else if (a === '--no-token') opts.token = false;
    else if (a === '--program' && i + 1 < argv.length) opts.program = argv[++i];
    else if (a === '--proof-dir' && i + 1 < argv.length) opts.proofDir = path.resolve(argv[++i]);
    else throw new Error(`Unknown CLI arg: ${a}`);
  }
  return opts;
}

const opts = parseCli(process.argv.slice(2));
assert.equal(hasPatchedLibauth, true, 'Patched libauth VMs must be available!');

const isProd = opts.mode === 'prod';
const cfg = isProd ? PLONK64_PROD_CFG : PLONK64_DEV8_CFG;
const ALL_4_VMS = ['bchStdPatched', 'bchConsPatched', 'bchStd', 'bchCons'];

console.log('========================================================================');
console.log(`[IVC 2-TX TEST] program=${opts.program} mode=${opts.mode} token=${opts.token}`);
console.log('========================================================================');

// 1. Build final TX 2 outputs + live CTX
const finalOuts = [{
  lockingBytecode: fromHex('76a91411223344556677889900aabbccddeeff1122334488ac'),
  valueSatoshis: 990_000n,
  ...(opts.token ? {
    token: {
      amount: 42_000_000n,
      category: new Uint8Array(32).fill(0x5a),
      nft: {capability: 'mutable', commitment: fromHex('deadbeefcafebabe01020304')},
    },
  } : {}),
}];
const liveCtx = ctxOf(finalOuts);
const liveCtxHex = hex(liveCtx.bytes);

// 2. Generate or reuse cached proof
const proofDir = opts.proofDir ?? path.join(
  os.tmpdir(),
  `bch-ivc64-test-${opts.program}-${opts.mode}${opts.token ? '-tok' : ''}-${liveCtxHex.slice(0, 12)}`,
);
fs.mkdirSync(proofDir, {recursive: true});
if (!fs.existsSync(path.join(proofDir, 'outer_proof.bin')) ||
    !fs.existsSync(path.join(proofDir, 'rt_pre.json')) ||
    hex(fs.readFileSync(path.join(proofDir, 'pub_stmt.bin')).subarray(96, 128)) !== liveCtxHex) {
  console.log(`Generating IVC proof (${opts.program}, ${opts.mode}, CTX=${liveCtxHex.slice(0, 16)}...) -> ${proofDir}`);
  execFileSync(PROVER_BIN, [
    'prove-ivc', '--program', opts.program, '--pow', opts.mode, '--ctx', liveCtxHex, '--out', proofDir,
  ], {stdio: 'inherit', env: {...process.env, RAYON_NUM_THREADS: process.env.RAYON_NUM_THREADS || '8'}});
}

const proofBytes = fs.readFileSync(path.join(proofDir, 'outer_proof.bin'));
const pubBytes = fs.readFileSync(path.join(proofDir, 'pub_stmt.bin'));
const rtMeta = JSON.parse(fs.readFileSync(path.join(proofDir, 'rt_pre.json'), 'utf8'));
const progHashHex = hex(pubBytes.subarray(0, 40));

if (PROG_HASH_IVC_HEX[opts.program]) {
  assert.equal(progHashHex, PROG_HASH_IVC_HEX[opts.program], 'PROG_HASH_GL16 mismatch!');
}
if (!isProd) {
  assert.equal(rtMeta.rt_pre, RT_PRE_IVC_DEV8_HEX, 'RT_PRE_IVC_DEV8 mismatch!');
}

// 3. Compile R_VAULT + R_STAGE2 + code1 + code2 and assemble TX 1 + TX 2
const prog = buildProgramIvc(cfg, {progHash: progHashHex, rtPre: rtMeta.rt_pre});
const built = buildSpendTxsIvc(prog, proofBytes, pubBytes, finalOuts, {vaultSats: 1_000_000n});

console.log(`  R_VAULT  = ${prog.lockingVault.length} B (<= 75 B)  |  R_HELPER = ${prog.lockingHelper.length} B (<= 201 B)`);
console.log(`  R_STAGE2 = ${built.lockingStage2.length} B P2SH32  |  redeemStage2 = ${built.redeemStage2.length} B (CSV=${STAGE2_REVERT_CSV_BLOCKS})`);
console.log(`  code1    = ${prog.code1Blob.length} B  |  code2 = ${prog.code2Blob.length} B  |  gkr4 = ${prog.blobs.gkr4.length} B  |  air = ${prog.blobs.air.length} B`);
console.log(`  TX 1     = ${built.tx1Bytes.toLocaleString()} B (${TX1_N_INPUTS} inputs, <= 100,000 B)`);
console.log(`  TX 2     = ${built.tx2Bytes.toLocaleString()} B (${TX2_N_INPUTS} inputs, <= 100,000 B)`);
console.log(`  TOTAL    = ${built.totalBytes.toLocaleString()} B`);

assert.ok(prog.lockingVault.length <= 75, `R_VAULT=${prog.lockingVault.length} B > 75 B`);
assert.ok(prog.lockingHelper.length <= 201, `R_HELPER=${prog.lockingHelper.length} B > 201 B`);
assert.equal(built.lockingStage2.length, 35, `R_STAGE2 must be 35 B P2SH32`);
assert.ok(built.tx1Bytes <= 100_000, `TX 1=${built.tx1Bytes} B > 100,000 B`);
assert.ok(built.tx2Bytes <= 100_000, `TX 2=${built.tx2Bytes} B > 100,000 B`);

// 4. Evaluate ALL 9 inputs of TX 1 and ALL 4 inputs of TX 2 across ALL 4 BCH-2026 VMs!
function evalAllInputs(vmName, tx, sourceOutputs, labels, tag) {
  let maxOpPct = 0;
  let maxUnl = 0;
  let totalOp = 0;
  const rows = [];
  for (let i = 0; i < tx.inputs.length; i++) {
    const u = tx.inputs[i].unlockingBytecode;
    assert.ok(u.length <= 10_000, `${tag} IN ${i} (${labels[i]}) unl=${u.length} B > 10,000 B`);
    const r = evaluate(vmName, sourceOutputs[i].lockingBytecode, u, {
      inputIndex: i, sourceOutputs, transaction: tx,
    });
    if (!r.accepted) {
      throw new Error(`${tag} [${vmName}] IN ${i} (${labels[i]}) FAILED: ${r.error} (opCost=${r.opCost}, unl=${u.length})`);
    }
    const budget = (u.length + 41) * 800;
    const pct = (r.opCost / budget) * 100;
    maxOpPct = Math.max(maxOpPct, pct);
    maxUnl = Math.max(maxUnl, u.length);
    totalOp += r.opCost;
    rows.push({i, label: labels[i], unl: u.length, op: r.opCost, pct});
  }
  return {maxOpPct, maxUnl, totalOp, rows};
}

let tx1Stats = null;
let tx2Stats = null;
for (const vmName of ALL_4_VMS) {
  const s1 = evalAllInputs(vmName, built.tx1, built.tx1SourceOutputs, TX1_INPUT_LABELS, 'TX1');
  const s2 = evalAllInputs(vmName, built.tx2, built.tx2SourceOutputs, TX2_INPUT_LABELS, 'TX2');
  if (vmName === 'bchStdPatched') {
    tx1Stats = s1;
    tx2Stats = s2;
  }
}

console.log('\n  [TX 1 per-input (bchStdPatched)]');
for (const r of tx1Stats.rows) {
  console.log(`    IN ${r.i} ${r.label.padEnd(18)} unl=${String(r.unl).padStart(5)} B  op=${r.op.toLocaleString().padStart(10)} (${r.pct.toFixed(2)}%)`);
  assert.ok(r.pct < 100.0, `TX1 IN ${r.i} exceeded 100% op budget!`);
}
console.log('  [TX 2 per-input (bchStdPatched)]');
for (const r of tx2Stats.rows) {
  console.log(`    IN ${r.i} ${r.label.padEnd(18)} unl=${String(r.unl).padStart(5)} B  op=${r.op.toLocaleString().padStart(10)} (${r.pct.toFixed(2)}%)`);
  assert.ok(r.pct < 100.0, `TX2 IN ${r.i} exceeded 100% op budget!`);
}
console.log(`\n  [PASS 4/4 VMs] TX1 maxOp=${tx1Stats.maxOpPct.toFixed(2)}% maxUnl=${tx1Stats.maxUnl} B | TX2 maxOp=${tx2Stats.maxOpPct.toFixed(2)}% maxUnl=${tx2Stats.maxUnl} B`);

// 5. Comprehensive Adversarial Tamper Suite across TX 1 AND TX 2!
function assertTxRejected(label, tx, sourceOutputs) {
  for (const vm of ['bchStdPatched', 'bchConsPatched']) {
    let allOk = true;
    for (let i = 0; i < tx.inputs.length; i++) {
      const r = evaluate(vm, sourceOutputs[i].lockingBytecode, tx.inputs[i].unlockingBytecode, {
        inputIndex: i, sourceOutputs, transaction: tx,
      });
      if (!r.accepted) { allOk = false; break; }
    }
    assert.equal(allOk, false, `TAMPER "${label}" unexpectedly accepted on ${vm}!`);
  }
}

// 5a. Every pushed item in TX 1 (excluding padding bytes? Wait: flip byte 0 of every pushed item!)
let nTamperTx1 = 0;
for (let i = 0; i < TX1_N_INPUTS; i++) {
  for (let j = 0; j < built.tx1Items[i].length; j++) {
    const items = built.tx1Items.map((arr) => arr.map((b) => Uint8Array.from(b)));
    items[i][j] = flipByte(items[i][j], 0);
    const tx = {
      ...built.tx1,
      inputs: built.tx1.inputs.map((inp, idx) => ({...inp, unlockingBytecode: pushes(items[idx])})),
    };
    assertTxRejected(`TX1 IN ${i} item ${j}`, tx, built.tx1SourceOutputs);
    nTamperTx1++;
  }
}

// 5b. TX 1 atomic custody tampers (satoshi theft, token theft, R_STAGE2 commit1 forgery, extra output,
//     Attack #14 input-reordering Vault at IN 1, helper token burn)
let nExtra = 0;
const chkTamper = (label, tx, srcOuts) => { assertTxRejected(label, tx, srcOuts); nExtra++; };

chkTamper('TX1 vault satoshi theft (-1 sat on OUT 0)', {
  ...built.tx1,
  outputs: built.tx1.outputs.map((o, idx) => (idx === 0 ? {...o, valueSatoshis: o.valueSatoshis - 1n} : o)),
}, built.tx1SourceOutputs);

if (opts.token) {
  chkTamper('TX1 vault CashToken amount theft', {
    ...built.tx1,
    outputs: built.tx1.outputs.map((o, idx) => (idx === 0 ? {...o, token: {...o.token, amount: o.token.amount - 1n}} : o)),
  }, built.tx1SourceOutputs);
  chkTamper('TX1 vault CashToken stripped from OUT 0', {
    ...built.tx1,
    outputs: built.tx1.outputs.map((o, idx) => (idx === 0 ? {lockingBytecode: o.lockingBytecode, valueSatoshis: o.valueSatoshis} : o)),
  }, built.tx1SourceOutputs);
  chkTamper('TX1 helper token burn (CashToken placed on IN 1 R_HELPER)', built.tx1,
    built.tx1SourceOutputs.map((o, idx) => (idx === 1 ? {...o, token: finalOuts[0].token} : o)),
  );
}

chkTamper('TX1 Attack #14a: Input-reordering (R_VAULT placed at IN 1, R_HELPER at IN 0)', built.tx1,
  built.tx1SourceOutputs.map((o, idx) => (
    idx === 0 ? {...o, lockingBytecode: prog.lockingHelper}
      : idx === 1 ? {...o, lockingBytecode: prog.lockingVault} : o
  )),
);

chkTamper('TX1 Attack #14b: Victim R_VAULT placed at IN 1 alongside dust R_VAULT at IN 0', built.tx1,
  built.tx1SourceOutputs.map((o, idx) => (idx === 1 ? {...o, lockingBytecode: prog.lockingVault} : o)),
);

chkTamper('TX1 R_STAGE2 P2SH32 byte flip on OUT 0', {
  ...built.tx1,
  outputs: built.tx1.outputs.map((o, idx) => (idx === 0 ? {...o, lockingBytecode: flipByte(o.lockingBytecode, 5)} : o)),
}, built.tx1SourceOutputs);

chkTamper('TX1 extra output appended', {
  ...built.tx1,
  outputs: [...built.tx1.outputs, {lockingBytecode: finalOuts[0].lockingBytecode, valueSatoshis: 1000n}],
}, built.tx1SourceOutputs);

// 5c. Every pushed item in TX 2 (preserving P2SH32 primary tail [1, redeemStage2])
let nTamperTx2 = 0;
for (let i = 0; i < TX2_N_INPUTS; i++) {
  for (let j = 0; j < built.tx2Items[i].length; j++) {
    const items = built.tx2Items.map((arr) => arr.map((b) => Uint8Array.from(b)));
    items[i][j] = flipByte(items[i][j], 0);
    const tx = {
      ...built.tx2,
      inputs: built.tx2.inputs.map((inp, idx) => ({
        ...inp,
        unlockingBytecode: pushes([...items[idx], Uint8Array.of(1), built.redeemStage2]),
      })),
    };
    assertTxRejected(`TX2 IN ${i} item ${j}`, tx, built.tx2SourceOutputs);
    nTamperTx2++;
  }
}

// 5d. TX 2 live CTX tamper (+1 sat, token theft) & commit1 mismatch on P2SH32 R_STAGE2
chkTamper('TX2 live CTX value tamper (+1 sat)', {
  ...built.tx2,
  outputs: built.tx2.outputs.map((o, idx) => (idx === 0 ? {...o, valueSatoshis: o.valueSatoshis + 1n} : o)),
}, built.tx2SourceOutputs);

if (opts.token) {
  chkTamper('TX2 live CTX CashToken amount tamper', {
    ...built.tx2,
    outputs: built.tx2.outputs.map((o, idx) => (idx === 0 ? {...o, token: {...o.token, amount: o.token.amount - 1n}} : o)),
  }, built.tx2SourceOutputs);
}

chkTamper('TX2 forged R_STAGE2 P2SH32 hash mismatch', built.tx2,
  built.tx2SourceOutputs.map((o) => ({...o, lockingBytecode: flipByte(o.lockingBytecode, 10)})),
);

// 5e. Permissionless CSV=6 Revert Branch (honest 1-input + 2-input with fee-payer, AND Attack #15 tampers!)
const revert1 = buildRevertTxIvc(prog, built.tx1TxidUi, built.redeemStage2, built.tx2SourceOutputs[0]);
const revert2 = buildRevertTxIvc(prog, built.tx1TxidUi, built.redeemStage2, built.tx2SourceOutputs[0], {
  feeInput: {
    txid: new Uint8Array(32).fill(0x77),
    vout: 0,
    output: {lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 10_000n},
    unlockingBytecode: new Uint8Array(0),
  },
  changeOutput: {lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 9_000n},
});
for (const vmName of ALL_4_VMS) {
  evalAllInputs(vmName, revert1.tx, revert1.sourceOutputs, ['REVERT_VAULT'], 'REVERT1');
  evalAllInputs(vmName, revert2.tx, revert2.sourceOutputs, ['REVERT_VAULT', 'FEE_PAYER'], 'REVERT2');
}
console.log(`  [PASS REVERT 4/4 VMs] CSV=${STAGE2_REVERT_CSV_BLOCKS} permissionless revert: 1-in=${revert1.bytes} B, 2-in(fee-payer)=${revert2.bytes} B`);

const revertSeq5 = buildRevertTxIvc(prog, built.tx1TxidUi, built.redeemStage2, built.tx2SourceOutputs[0], {
  sequenceNumber: STAGE2_REVERT_CSV_BLOCKS - 1,
});
chkTamper('Attack #15a: Premature CSV revert (sequence=5 < 6)', revertSeq5.tx, revertSeq5.sourceOutputs);

chkTamper('Attack #15b: Revert stealing 1 satoshi from Vault OUT 0', {
  ...revert1.tx,
  outputs: revert1.tx.outputs.map((o) => ({...o, valueSatoshis: o.valueSatoshis - 1n})),
}, revert1.sourceOutputs);

chkTamper('Attack #15c: Revert redirecting Vault OUT 0 to attacker script', {
  ...revert1.tx,
  outputs: revert1.tx.outputs.map((o) => ({...o, lockingBytecode: finalOuts[0].lockingBytecode})),
}, revert1.sourceOutputs);

if (opts.token) {
  chkTamper('Attack #15d: Revert stripping Vault CashToken on OUT 0', {
    ...revert1.tx,
    outputs: revert1.tx.outputs.map((o) => ({lockingBytecode: o.lockingBytecode, valueSatoshis: o.valueSatoshis})),
  }, revert1.sourceOutputs);
}

chkTamper('Attack #15e: Revert placed at IN 1 (INPUTINDEX != 0)', {
  ...revert2.tx,
  inputs: [revert2.tx.inputs[1], revert2.tx.inputs[0]],
}, [revert2.sourceOutputs[1], revert2.sourceOutputs[0]]);

chkTamper('Attack #15f: Revert with TXINPUTCOUNT == 3 (> 2)', {
  ...revert2.tx,
  inputs: [...revert2.tx.inputs, {...revert2.tx.inputs[1], outpointIndex: 1}],
}, [...revert2.sourceOutputs, revert2.sourceOutputs[1]]);

if (opts.token) {
  const mintingVaultOut = {
    ...built.tx2SourceOutputs[0],
    token: {
      ...built.tx2SourceOutputs[0].token,
      nft: {capability: 'minting', commitment: fromHex('deadbeefcafebabe01020304')},
    },
  };
  const mintingRevert = buildRevertTxIvc(prog, built.tx1TxidUi, built.redeemStage2, mintingVaultOut, {
    feeInput: {
      txid: new Uint8Array(32).fill(0x77),
      vout: 0,
      output: {lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 10_000n},
      unlockingBytecode: new Uint8Array(0),
    },
    changeOutput: {
      lockingBytecode: Uint8Array.of(0x51),
      valueSatoshis: 9_000n,
      token: {
        category: mintingVaultOut.token.category,
        amount: 0n,
        nft: {capability: 'minting', commitment: fromHex('bad0bad0')},
      },
    },
  });
  chkTamper('Attack #16a: Minting-NFT cloning on Revert OUT 1', mintingRevert.tx, mintingRevert.sourceOutputs);
}

chkTamper('Attack #16b: Revert with TXOUTPUTCOUNT == 3 (> 2)', {
  ...revert2.tx,
  outputs: [...revert2.tx.outputs, {lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1_000n}],
}, revert2.sourceOutputs);

console.log(`  [PASS TAMPERS] ${nTamperTx1} TX1-item + ${nTamperTx2} TX2-item + ${nExtra} custody/CTX/reordering/revert tampers = ${nTamperTx1 + nTamperTx2 + nExtra}/${nTamperTx1 + nTamperTx2 + nExtra} REJECTED on bchStdPatched & bchConsPatched!`);

// 6. Wave C: Pattern A (+13 B) Stateful Vault CashToken NFT Commitment Binding (`{bindNftCommitment: true}`)
{
  const progNft = buildProgramIvc(cfg, {progHash: progHashHex, rtPre: rtMeta.rt_pre, bindNftCommitment: true});
  assert.equal(progNft.lockingVault.length, prog.lockingVault.length, 'R_VAULT length must stay unchanged (61 B) with bindNftCommitment=true!');
  const ioHash40 = pubBytes.subarray(56, 96);
  const builtNft = buildSpendTxsIvc(progNft, proofBytes, pubBytes, finalOuts, {
    vaultSats: 1_000_000n,
    vaultNftCommitment: ioHash40,
  });
  assert.equal(builtNft.redeemStage2.length, built.redeemStage2.length + 13, 'redeemStage2 should grow by exact +13 B!');
  for (const vmName of ALL_4_VMS) {
    evalAllInputs(vmName, builtNft.tx1, builtNft.tx1SourceOutputs, TX1_INPUT_LABELS, 'TX1_NFT');
    evalAllInputs(vmName, builtNft.tx2, builtNft.tx2SourceOutputs, TX2_INPUT_LABELS, 'TX2_NFT');
  }
  const badNftSourceOuts = builtNft.tx2SourceOutputs.map((o, idx) => (
    idx === 0 ? {...o, token: {...o.token, nft: {...o.token.nft, commitment: flipByte(ioHash40, 0)}}} : o
  ));
  assertTxRejected('TX2 bindNftCommitment 1-bit tamper in 0 UTXOTOKENCOMMITMENT', builtNft.tx2, badNftSourceOuts);
  console.log(`  [PASS NFT-BIND] {bindNftCommitment: true} R_VAULT=${progNft.lockingVault.length} B, redeemStage2=${builtNft.redeemStage2.length} B (+13 B): 4/4 VMs PASS + 1-bit tamper REJECTED!`);
}
console.log('========================================================================');
