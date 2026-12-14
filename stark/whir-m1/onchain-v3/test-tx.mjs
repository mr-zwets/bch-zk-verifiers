// End-to-end BCH-2026 verification test (unpatched + patched BCHN libauth, bchStd + bchCons,
// whole-tx verifyTx + comprehensive on-chain tamper rejection suite) on REAL 131.51-bit Full-ZK M1 WHIR v2 proofs!
import fs from 'node:fs';
import {buildProgram, buildSpendTx} from './tx.mjs';
import {evaluateTx, verifyTx, hasPatchedLibauth} from './lib/vm.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {fromHex, pushes} from './lib/asm.mjs';
import {P, u64le} from './lib/js_ref.mjs';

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
for (let k = 0; k < 4; k++) {
  if (computedCtx.lanes[k] >= (1n << 56n)) {
    throw new Error(`CTX lane ${k} >= 2^56`);
  }
}

const rootLanes = vec.root.map(BigInt);
const pubIn = {root: rootLanes, nf: vec.nf.map(BigInt), ctx: computedCtx.lanes};
const cfg = {foldPow: vec.foldPow, queryPow: vec.queryPow};

console.log(`Building 6-input single-blob BCH-2026 P2S WHIR-M1 verifier (pow=${JSON.stringify(cfg)})...`);
const prog = buildProgram(rootLanes, cfg);
console.log(`  P2S locking bytecode R : ${prog.locking.length} B (<= 201 B standard limit)`);
console.log(`  Single CODE blob       : ${prog.codeBlob.length} B (raw ${prog.rawCodeLen} B -> -${prog.rawCodeLen - prog.codeBlob.length} B, ${prog.compactStats?.outlinesAdded ?? 0} outlined helpers)`);

const tx = buildSpendTx(prog, proofBytes, pubIn, outputs, cfg);
const roles = ['HEAD', 'CODE', 'TREE-0p0', 'TREE-0p1', 'TREE-1p0', 'TREE-1p1'];

const vmStd = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
const stdRes = evaluateTx(tx, vmStd);
const vStd = verifyTx('bchStd', tx);
const vCons = verifyTx('bchCons', tx);
const vStdP = hasPatchedLibauth ? verifyTx('bchStdPatched', tx) : true;
const vConsP = hasPatchedLibauth ? verifyTx('bchConsPatched', tx) : true;

console.log(`\n=== Per-Input BCH-2026 Standard (${vmStd}) Execution Results ===`);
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

const fundingBytes = tx.transaction.inputs.length * (10 + prog.locking.length);
const totalScore = tx.txBytes + fundingBytes;
console.log('\n=== Whole-Transaction BCH-2026 Summary ===');
console.log(`  Raw WHIR-M1 proof        : ${proofBytes.length} B`);
console.log(`  Verdict TX bytes         : ${tx.txBytes} B (1 tx, ${tx.transaction.inputs.length} inputs, <= 100,000 B)`);
console.log(`  Funding output bytes     : ${fundingBytes} B (${tx.transaction.inputs.length} x ${10 + prog.locking.length} B)`);
console.log(`  TOTAL SCORE (TX+funding) : ${totalScore} B`);
console.log(`  Total unlocking bytes    : ${totalUnlock} B (total op-pad: ${totalPad} B)`);
console.log(`  Total CashVM op-cost     : ${totalOp.toLocaleString()} (${hasPatchedLibauth ? 'patched BCHN' : 'unpatched'})`);
console.log(`  Total SHA-256 iters      : ${totalIters}`);
console.log(`  verifyTx('bchStd')       : ${vStd === true ? 'PASS (true)' : 'FAIL: ' + vStd}`);
console.log(`  verifyTx('bchCons')      : ${vCons === true ? 'PASS (true)' : 'FAIL: ' + vCons}`);
if (hasPatchedLibauth) {
  console.log(`  verifyTx('bchStdPatched'): ${vStdP === true ? 'PASS (true)' : 'FAIL: ' + vStdP}`);
  console.log(`  verifyTx('bchConsPatched'): ${vConsP === true ? 'PASS (true)' : 'FAIL: ' + vConsP}`);
}

if (vStd !== true || vCons !== true || vStdP !== true || vConsP !== true || !stdRes.every((r) => r.accepted)) {
  process.exit(1);
}

// === On-Chain CashVM Tamper Rejection Tests! ===
console.log('\n=== On-Chain BCH-2026 Tamper Rejection Tests ===');
function expectReject(label, mutFn) {
  const cloneItems = tx.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  const cloneOutputs = outputs.map((o) => ({...o, lockingBytecode: Uint8Array.from(o.lockingBytecode)}));
  const cloneSrc = tx.sourceOutputs.map((o) => ({...o, lockingBytecode: Uint8Array.from(o.lockingBytecode)}));
  const extra = mutFn(cloneItems, cloneOutputs, cloneSrc) || {};
  const unl = cloneItems.map((its) => pushes(its));
  const t2 = {
    sourceOutputs: extra.sourceOutputs ?? cloneSrc,
    transaction: {
      ...tx.transaction,
      inputs: (extra.inputs ?? tx.transaction.inputs).map((inp, i) => ({...inp, unlockingBytecode: unl[i] ?? inp.unlockingBytecode})),
      outputs: cloneOutputs,
    },
  };
  const r1 = verifyTx('bchStd', t2);
  const r2 = verifyTx('bchCons', t2);
  const r3 = hasPatchedLibauth ? verifyTx('bchStdPatched', t2) : false;
  const r4 = hasPatchedLibauth ? verifyTx('bchConsPatched', t2) : false;
  if (r1 === true || r2 === true || r3 === true || r4 === true) {
    console.error(`[FAIL] Tamper "${label}" was ACCEPTED! (std=${r1}, cons=${r2}, stdP=${r3}, consP=${r4})`);
    process.exit(1);
  }
  console.log(`  [PASS] Rejected tamper: ${label}`);
}

expectReject('wrong output satoshis (CTX mismatch)', (_, outs) => { outs[0].valueSatoshis += 1n; });
expectReject('extra output added (CTX mismatch)', (_, outs) => { outs.push({lockingBytecode: fromHex('51'), valueSatoshis: 1000n}); });
expectReject('tampered NF byte in HEAD', (its) => { its[0][0][0] ^= 1; });
expectReject('non-canonical lane-0 >= P in HEAD Zerocheck coeff', (its) => { its[0][1].set(u64le(P), 56); });
expectReject('tampered Zerocheck coeff in HEAD', (its) => { its[0][1][56] ^= 1; });
expectReject('tampered Shift SC coeff in HEAD', (its) => { its[0][1][2000] ^= 1; });
expectReject('tampered PoW nonce in HEAD', (its) => { its[0][1][2624] ^= 1; });
expectReject('tampered final poly coeff in HEAD', (its) => { its[0][2][230] ^= 1; });
expectReject('tampered F_FIN_V in CODE AUX72', (its) => { its[1][1][0] ^= 1; });
expectReject('tampered AIR_V in CODE AUX72', (its) => { its[1][1][24] ^= 1; });
expectReject('tampered W0_V in CODE AUX72', (its) => { its[1][1][48] ^= 1; });
expectReject('tampered PV0 in TREE-0p0', (its) => { its[2][0][0] ^= 1; });
expectReject('tampered PW0 in TREE-0p0', (its) => { its[2][0][24] ^= 1; });
expectReject('tampered Tree 0 leaf in TREE-0p0', (its) => { its[2][1][0] ^= 1; });
expectReject('tampered Tree 0 sibling in TREE-0p0', (its) => { its[2][2][0] ^= 1; });
expectReject('tampered Tree 1 leaf in TREE-1p0', (its) => { its[4][0][0] ^= 1; });
expectReject('non-canonical lane-0 >= P in Tree 1 leaf', (its) => { its[4][0].set(u64le(P), 0); });
expectReject('tampered Tree 1 sibling in TREE-1p1', (its) => { its[5][1][0] ^= 1; });
expectReject('tampered CODE blob byte', (its) => { its[1][0][10] ^= 1; });
expectReject('foreign locking bytecode on In 5', (_, __, src) => { src[5].lockingBytecode = fromHex('51'); });

console.log('\nALL HONEST & 20/20 TAMPER BCH-2026 WHOLE-TX TESTS PASSED!');
