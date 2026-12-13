// End-to-end BCH-2026 verification test (bchStd + bchCons + whole-tx verifyTx + tamper rejection suite)
// on the REAL 33,460 B 130.64-bit M1 WHIR proof!
import fs from 'node:fs';
import {buildProgram, buildSpendTx} from './tx.mjs';
import {evaluateTx, verifyTx} from './lib/vm.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {fromHex, pushes} from './lib/asm.mjs';

const jpath = process.argv[2] || '/tmp/whir-m1-prod-00.json';
const vec = JSON.parse(fs.readFileSync(jpath, 'utf8'));
const proofBytes = Buffer.from(vec.proofHex, 'hex');

// Exact statement public/00 output from zk-verifier-bench/stark/statements/private-spend/statements.json!
const outputs = [
  {
    lockingBytecode: fromHex('76a9143666a82a925bf8ed8ac5e6f48b28f8c36170db0088ac'),
    valueSatoshis: 26390n,
  },
];
const computedCtx = ctxOf(outputs);
if (computedCtx.hex !== vec.ctxHex) {
  throw new Error(`CTX mismatch: ${computedCtx.hex} != ${vec.ctxHex}`);
}

const rootLanes = vec.root.map(BigInt);
const pubIn = {root: rootLanes, nf: vec.nf.map(BigInt), ctx: computedCtx.lanes};
const cfg = {foldPow: vec.foldPow, queryPow: vec.queryPow};

console.log(`Building BCH-2026 P2S WHIR-M1 verifier for T0 (pow=${JSON.stringify(cfg)})...`);
const prog = buildProgram(rootLanes, cfg);
console.log(`  P2S locking bytecode R : ${prog.locking.length} B (<= 201 B standard limit)`);
console.log(`  CODE0 blob             : ${prog.code0Blob.length} B`);
console.log(`  CODE1 blob             : ${prog.code1Blob.length} B`);

const tx = buildSpendTx(prog, proofBytes, pubIn, outputs, cfg);
const roles = ['HEAD', 'CODE0', 'CODE1', 'AUX_W0', 'AUX_EQ', 'TREE-0p0', 'TREE-0p1', 'TREE-1p0', 'TREE-1p1'];

const stdRes = evaluateTx(tx, 'bchStd');
const consRes = evaluateTx(tx, 'bchCons');
const vStd = verifyTx('bchStd', tx);
const vCons = verifyTx('bchCons', tx);

console.log('\n=== Per-Input BCH-2026 Standard (`bchStd`) Execution Results ===');
let totalOp = 0, totalIters = 0, totalPad = 0, totalUnlock = 0;
for (let i = 0; i < stdRes.length; i++) {
  const r = stdRes[i];
  totalOp += r.opCost;
  totalIters += r.iters;
  totalPad += tx.pads[i];
  totalUnlock += r.unlocking;
  console.log(
    `  In ${i} (${roles[i].padEnd(8)}): ${r.accepted ? 'ACCEPT' : 'REJECT'} | unlock=${String(r.unlocking).padStart(5)} B (pad=${String(tx.pads[i]).padStart(4)} B) | op=${String(r.opCost).padStart(7)}/${String(r.budget).padStart(7)} (${String(r.opPct).padStart(5)}%) | hash=${String(r.iters).padStart(3)}/${String(r.hashBudget).padStart(4)} (${String(r.hashPct).padStart(4)}%)${r.error ? ' ERR=' + r.error : ''}`
  );
}

const fundingBytes = tx.transaction.inputs.length * (10 + prog.locking.length); // exact P2S funding output size per input
const totalScore = tx.txBytes + fundingBytes;
console.log('\n=== Whole-Transaction BCH-2026 Summary ===');
console.log(`  Raw WHIR-M1 proof        : ${proofBytes.length} B`);
console.log(`  Verdict TX bytes         : ${tx.txBytes} B (1 tx, ${tx.transaction.inputs.length} inputs, <= 100,000 B)`);
console.log(`  Total unlocking bytes    : ${totalUnlock} B (total op-pad: ${totalPad} B)`);
console.log(`  Total CashVM op-cost     : ${totalOp.toLocaleString()}`);
console.log(`  Total SHA-256 iters      : ${totalIters}`);
console.log(`  verifyTx('bchStd')       : ${vStd === true ? 'PASS (true)' : 'FAIL: ' + vStd}`);
console.log(`  verifyTx('bchCons')      : ${vCons === true ? 'PASS (true)' : 'FAIL: ' + vCons}`);

if (vStd !== true || vCons !== true || !stdRes.every((r) => r.accepted) || !consRes.every((r) => r.accepted)) {
  process.exit(1);
}

// === On-Chain CashVM Tamper Rejection Tests! ===
console.log('\n=== On-Chain BCH-2026 Tamper Rejection Tests ===');
function expectReject(label, mutFn) {
  const cloneItems = tx.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  const cloneOutputs = outputs.map((o) => ({...o, lockingBytecode: Uint8Array.from(o.lockingBytecode)}));
  mutFn(cloneItems, cloneOutputs);
  const unl = cloneItems.map((its) => pushes(its));
  const t2 = {
    sourceOutputs: tx.sourceOutputs,
    transaction: {
      ...tx.transaction,
      inputs: tx.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: unl[i]})),
      outputs: cloneOutputs,
    },
  };
  const res = verifyTx('bchStd', t2);
  if (res === true) {
    console.error(`[FAIL] Tamper "${label}" was ACCEPTED!`);
    process.exit(1);
  }
  console.log(`  [PASS] Rejected tamper: ${label}`);
}

expectReject('wrong output satoshis (CTX mismatch)', (_, outs) => { outs[0].valueSatoshis += 1n; });
expectReject('tampered NF byte in HEAD', (its) => { its[0][0][0] ^= 1; });
expectReject('tampered Zerocheck coeff in HEAD', (its) => { its[0][1][56] ^= 1; });
expectReject('tampered PoW nonce in HEAD', (its) => { its[0][1][2456] ^= 1; });
expectReject('tampered AIR_V in CODE1', (its) => { its[2][1][0] ^= 1; });
expectReject('tampered W0_V in AUX_W0', (its) => { its[3][0][0] ^= 1; });
expectReject('tampered PW_ALL in AUX_EQ', (its) => { its[4][0][0] ^= 1; });
expectReject('tampered Tree 0 leaf in TREE-0p0', (its) => { its[5][1][0] ^= 1; });
expectReject('tampered Tree 0 sibling in TREE-0p0', (its) => { its[5][2][0] ^= 1; });
expectReject('tampered Tree 1 leaf in TREE-1p0', (its) => { its[7][0][0] ^= 1; });
expectReject('tampered Tree 1 sibling in TREE-1p1', (its) => { its[8][1][0] ^= 1; });

console.log('\nALL HONEST & TAMPER BCH-2026 WHOLE-TX TESTS PASSED!');
