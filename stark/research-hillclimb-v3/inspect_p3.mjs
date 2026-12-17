import fs from 'node:fs';
import path from 'node:path';
import {vkxA, encodeA} from '../plonky3-batch/onchain/modela.mjs';
import {encode} from '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5/encode.mjs';
import {VMS, evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const SUB_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5';
const SET_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/sets/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vk = vkxA(JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'vk.json'), 'utf8'), exact));
const layout = JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'layout.json'), 'utf8'));
const R = Buffer.from(fs.readFileSync(path.join(SUB_DIR, 'code/R.hex'), 'utf8').trim(), 'hex');
const blob1 = Buffer.from(fs.readFileSync(path.join(SUB_DIR, 'code/blob1.hex'), 'utf8').trim(), 'hex');
const score = JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'score.json'), 'utf8'));

console.log(`R.hex = ${R.length} B, blob1.hex = ${blob1.length} B`);
console.log('HEAD items:');
let hSum = 0;
const FRESH_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/fresh/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/abc68028c5ceb0c176cd00cbf3402df230bce89e3e3286fb9bac60901d0fe448';
const vecFile = fs.readdirSync(FRESH_DIR).find(f => f.endsWith('.json'));
const v = JSON.parse(fs.readFileSync(path.join(FRESH_DIR, vecFile), 'utf8'), exact);
const pis = v.publicValues.flat().map(BigInt);
const enc = encodeA(vk, Buffer.from(v.proofHex, 'hex'), pis, layout.allParts);

for (const k of layout.hItems) {
  const buf = k === 'NF' || k === 'CTXW' ? Buffer.alloc(32) : k === 'TBL' ? enc.TBL : enc.PT[k];
  console.log(`  ${k.padEnd(8)}: ${buf.length} B`);
  hSum += buf.length;
}
console.log(`  TOTAL HEAD flat = ${hSum} B`);
console.log(`ACC[0] = ${enc.ACC[0].length} B`);
console.log(`Per-query L[q] = ${enc.L[0].length} B, PTH[q] = ${enc.PTH[0].length} B`);
console.log(`  17 * L[q]   = ${17 * enc.L[0].length} B`);
console.log(`  17 * PTH[q] = ${17 * enc.PTH[0].length} B`);
console.log(`  17 * (L+P)  = ${17 * (enc.L[0].length + enc.PTH[0].length)} B`);

// Inspect score.json worst run across all runs
const run0 = score.runs[0];
console.log('\n=== Current d28-p2-1tx-cap5 Per-Input Breakdown (run 0) ===');
let sumUnl = 0, sumOp = 0;
for (const inp of run0.inputs) {
  sumUnl += inp.unlocking;
  sumOp += inp.opCost;
  const pct = (100 * inp.opCost / inp.budget).toFixed(2);
  const minBytesForOp = Math.ceil(inp.opCost / 800) - 41;
  console.log(`  IN ${inp.index}: unl=${String(inp.unlocking).padStart(5)} B | op=${String(inp.opCost).padStart(8)} / ${String(inp.budget).padStart(8)} (${pct.padStart(6)}%) | opFloor=${String(minBytesForOp).padStart(5)} B | slack=${String(inp.unlocking - minBytesForOp).padStart(5)} B | hash=${inp.hashIterations}`);
}
console.log(`  TOTAL: sumUnl=${sumUnl} B, txBytes=${run0.txBytes[0]} B, fundingBytes=${run0.fundingBytes} B, total=${run0.totalBytes} B`);
console.log(`  TOTAL opCost=${sumOp} -> theoretical 800 op/B floor = ${Math.ceil(sumOp / 800)} B (before 41B/in credit)`);

// Also inspect worst opCost% per input across ALL 40 runs
console.log('\n=== Worst opCost% per input across all runs ===');
for (let i = 0; i < 8; i++) {
  let maxPct = 0, maxOp = 0, maxHash = 0;
  for (const r of score.runs) {
    const inp = r.inputs[i];
    const pct = 100 * inp.opCost / inp.budget;
    if (pct > maxPct) maxPct = pct;
    if (inp.opCost > maxOp) maxOp = inp.opCost;
    if (inp.hashIterations > maxHash) maxHash = inp.hashIterations;
  }
  console.log(`  IN ${i}: maxOp=${maxOp} (${maxPct.toFixed(2)}%), maxHash=${maxHash}`);
}
