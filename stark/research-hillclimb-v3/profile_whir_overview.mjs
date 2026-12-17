import fs from 'node:fs';
import path from 'node:path';
import {buildProgram as buildM1, buildSpendTx as buildTxM1, PAD_TARGETS as PAD_M1} from '../whir-m1-d13-v2/onchain/tx.mjs';
import {buildProgram as buildVM, buildSpendTx as buildTxVM} from '../minivm-v2/onchain/tx.mjs';
import {evaluate, evaluateTx, VMS} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';
import {parseProgramDefs} from '../whir-m1-d13-v2/onchain/lib/compact.mjs';
import {FN as FN_M1, buildCoreDefs as coreM1} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {HFN as HFN_M1, buildHeadDefs as headM1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {rcPhaseTable, u64le, P, sha256} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';

// 1. Check RC_PHASE_BLOB sparsity in whir-m1-d13-v2!
const rct = rcPhaseTable();
let zeroEntries = 0, totalEntries = 0;
for (let ph = 0; ph < 3; ph++) {
  for (let c = 0; c < 32; c++) {
    totalEntries++;
    if (rct[ph][c] === 0n) zeroEntries++;
  }
}
console.log(`RC_PHASE_BLOB: ${zeroEntries}/${totalEntries} zero u64 entries (${zeroEntries * 8} B of zeros out of 768 B!)`);

// 2. Load real cached proofs for whir-m1-d13-v2 and minivm-v2 from zk-verifier-bench/stark/submission/...
const M1_SUB = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2';
const VM_SUB = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/general-program.open-system.bch-2026.128/minivm-v2';

const m1Score = JSON.parse(fs.readFileSync(path.join(M1_SUB, 'score.json'), 'utf8'));
const vmScore = JSON.parse(fs.readFileSync(path.join(VM_SUB, 'score.json'), 'utf8'));

function summarizeScore(name, sc) {
  console.log(`\n=== ${name} score.json summary (${sc.runs.length} runs) ===`);
  console.log(`score=${sc.score}, worstOp=${sc.worstInputOpCostPct}%, deadWeight=${sc.deadWeightBytes} B, malleable=${sc.malleableBytes}, sizeConstant=${sc.sizeConstant}`);
  const nIn = sc.runs[0].inputs.length;
  let totalMaxOp = 0, totalMinUnl = 0;
  for (let i = 0; i < nIn; i++) {
    const ops = sc.runs.map(r => r.inputs[i].opCost);
    const unls = sc.runs.map(r => r.inputs[i].unlocking);
    const buds = sc.runs.map(r => r.inputs[i].budget);
    const pcts = sc.runs.map(r => 100 * r.inputs[i].opCost / r.inputs[i].budget);
    const maxOp = Math.max(...ops), minOp = Math.min(...ops);
    const maxUnl = Math.max(...unls), minUnl = Math.min(...unls);
    const maxPct = Math.max(...pcts);
    const opFloor = Math.ceil(maxOp / 800) - 41;
    totalMaxOp += maxOp;
    totalMinUnl += minUnl;
    console.log(`  IN ${i}: unl=${minUnl}${maxUnl!==minUnl?'..'+maxUnl:''} B | op=${minOp}..${maxOp} (max ${maxPct.toFixed(2)}%) | opFloor=${opFloor} B | slack=${minUnl - opFloor} B`);
  }
  console.log(`  SUM maxOp=${totalMaxOp} -> theoretical 800 op/B floor = ${Math.ceil(totalMaxOp/800) - nIn*41} B unlocking (vs actual ${totalMinUnl} B, total slack=${totalMinUnl - (Math.ceil(totalMaxOp/800) - nIn*41)} B)`);
}

summarizeScore('whir-m1-d13-v2', m1Score);
summarizeScore('minivm-v2', vmScore);

// 3. Compare blob1 function tables of whir-m1-d13-v2 vs minivm-v2!
const m1Blob = Buffer.from(fs.readFileSync(path.join(M1_SUB, 'code/blob1.hex'), 'utf8').trim(), 'hex');
const vmBlob = Buffer.from(fs.readFileSync(path.join(VM_SUB, 'code/blob1.hex'), 'utf8').trim(), 'hex');
const m1P = parseProgramDefs(m1Blob);
const vmP = parseProgramDefs(vmBlob);
console.log(`\n=== blob1 Comparison ===`);
console.log(`whir-m1-d13-v2: blob1=${m1Blob.length} B, ${m1P.defs.length} OP_DEFINEs`);
console.log(`minivm-v2:      blob1=${vmBlob.length} B, ${vmP.defs.length} OP_DEFINEs`);

// Also build uncompacted M1 and VM to inspect per-function sizes!
const tree = JSON.parse(fs.readFileSync('/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/statements/private-spend/tree.json', 'utf8'));
const rootLanes = tree.root.map(BigInt);
const cfg = {foldPow: 27, queryPow: 28};

const m1Raw = buildM1(rootLanes, cfg, {compact: false, maxCodeLen: 20000});
const m1Cmp = buildM1(rootLanes, cfg, {compact: true});
const vmRaw = buildVM(cfg, {compact: false, maxCodeLen: 20000});
const vmCmp = buildVM(cfg, {compact: true});

console.log(`\nM1 raw=${m1Raw.codeBlob.length} B -> compact=${m1Cmp.codeBlob.length} B (saved ${m1Raw.codeBlob.length - m1Cmp.codeBlob.length} B)`);
console.log(`VM raw=${vmRaw.codeBlob.length} B -> compact=${vmCmp.codeBlob.length} B (saved ${vmRaw.codeBlob.length - vmCmp.codeBlob.length} B)`);

const m1RawDefs = parseProgramDefs(m1Raw.codeBlob).defs;
const vmRawDefs = parseProgramDefs(vmRaw.codeBlob).defs;

// Map ID -> name for M1
const idNameM1 = {};
for (const [k, v] of Object.entries({...FN_M1, ...HFN_M1, ROLE_HEAD: 60, ROLE_CODE: 61, ROLE_T0: 62})) idNameM1[v] = k;

console.log('\nM1 uncompacted functions sorted by size (top 25):');
const m1Sizes = m1RawDefs.map(d => ({id: d.id, name: idNameM1[d.id] || `fn_${d.id}`, bytes: d.body.reduce((a,t)=>a+t.bytes.length, 0)})).sort((a,b)=>b.bytes - a.bytes);
for (const x of m1Sizes.slice(0, 25)) console.log(`  ${String(x.id).padStart(3)} ${x.name.padEnd(18)}: ${String(x.bytes).padStart(4)} B`);

console.log('\nVM uncompacted functions sorted by size (top 15):');
const vmSizes = vmRawDefs.map(d => ({id: d.id, name: idNameM1[d.id] || `fn_${d.id}`, bytes: d.body.reduce((a,t)=>a+t.bytes.length, 0)})).sort((a,b)=>b.bytes - a.bytes);
for (const x of vmSizes.slice(0, 15)) console.log(`  ${String(x.id).padStart(3)} ${x.name.padEnd(18)}: ${String(x.bytes).padStart(4)} B`);
