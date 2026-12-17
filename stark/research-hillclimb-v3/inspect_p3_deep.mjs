import fs from 'node:fs';
import path from 'node:path';
import {vkxA, encodeA} from '../plonky3-batch/onchain/modela.mjs';
import {tokens} from '../plonky3-batch/onchain/layout-x/compact.mjs';

const SUB_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5';
const FRESH_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/fresh/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/abc68028c5ceb0c176cd00cbf3402df230bce89e3e3286fb9bac60901d0fe448';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vk = vkxA(JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'vk.json'), 'utf8'), exact));
const blob1 = Buffer.from(fs.readFileSync(path.join(SUB_DIR, 'code/blob1.hex'), 'utf8').trim(), 'hex');

// 1. Inspect blob1 structure (OP_DEFINEs)
const toks = tokens(blob1);
const defs = [];
for (let i = 0; i < toks.length; i++) {
  if (toks[i].op === 0x89) { // OP_DEFINE
    const idTok = toks[i - 1];
    const bodyTok = toks[i - 2];
    const bodyLen = bodyTok.data ? bodyTok.data.length : (bodyTok.end - bodyTok.start);
    defs.push({id: idTok.op, idData: idTok.data, bodyLen, rawLen: (toks[i].end - bodyTok.start)});
  }
}
defs.sort((a, b) => b.bodyLen - a.bodyLen);
console.log(`=== d28-p2-1tx-cap5 blob1 (${blob1.length} B) ===`);
console.log(`Total OP_DEFINEs: ${defs.length}, sum of raw def bytes: ${defs.reduce((a, d) => a + d.rawLen, 0)} B`);
console.log('Top 20 largest functions in blob1:');
for (const d of defs.slice(0, 20)) {
  const idStr = d.idData ? Buffer.from(d.idData).toString('hex') : `op:${d.id.toString(16)}`;
  console.log(`  id=${idStr.padEnd(10)} body=${String(d.bodyLen).padStart(4)} B (total ${d.rawLen} B)`);
}

// 2. Inspect L[q] breakdown from vk
console.log('\n=== L[q] breakdown ===');
console.log('vk.trees:', vk.trees);
console.log('vk.ptItems:', vk.ptItems);
console.log('vk.inst[0] widths:', {wMain: vk.inst[0].wMain, wQuot: vk.inst[0].wQuot, logN: vk.inst[0].logN, C: vk.C});

// 3. Exact Merkle multiproof savings across capH = 0, 1, 2, 3, 4, 5 on real 16 proofs
const vecFiles = fs.readdirSync(FRESH_DIR).filter(f => f.endsWith('.json')).map(f => path.join(FRESH_DIR, f));
const allIdx = [];
for (const vf of vecFiles) {
  const v = JSON.parse(fs.readFileSync(vf, 'utf8'), exact);
  if (!v.proofHex) continue;
  const pis = v.publicValues.flat().map(BigInt);
  const enc = encodeA(vk, Buffer.from(v.proofHex, 'hex'), pis, null);
  allIdx.push(enc.idx);
}
function needSibs(leaves, levels) {
  let cnt = 0, cur = new Set(leaves);
  for (let l = 0; l < levels; l++) {
    for (const k of cur) if (!cur.has(k ^ 1)) cnt++;
    cur = new Set([...cur].map(k => k >>> 1));
  }
  return cnt;
}
function maxSibs(H, capH, k) {
  // Mathematical worst case for k leaves in 2^capH subtrees of height H-capH:
  // Sum_{d=capH}^{H-1} (2*n_d - n_{d+1}) = n_{capH} + sum_{d=capH+1}^{H-1} n_d - n_H
  // Wait: at depth d from root (0..H), n_d <= min(2^d, k).
  // Specifically for capH: we already HAVE all 2^capH cap roots, so we only verify below depth capH.
  // Actually each occupied node at depth capH has a root in the cap; sum_{d=capH}^{H-1} (2*n_d - n_{d+1}) = n_{capH} + sum_{d=capH+1}^{H-1} n_d - n_H.
  let sum = 0;
  for (let d = capH; d < H; d++) sum += Math.min(2 ** d, k);
  // wait: 2*n_d - n_{d+1} summed d=capH..H-1 = 2*n_{capH} + sum_{d=capH+1}^{H-1} n_d - n_H - n_{capH} = n_{capH} + sum_{d=capH+1}^{H-1} n_d - n_H
  return sum - k; // wait: let's double check with capH=0, H=2, k=2: d=0:1, d=1:2 -> sum=3, 3-2=1? No! 2 leaves at H=2: if in diff halves, n0=1, n1=2, n2=2 -> sibs at l=0 (d=1->2): 2*2-2=2; sibs at l=1 (d=0->1): 2*1-2=0 -> total=2!
  // Let's fix: sum_{d=capH}^{H-1} (2*n_d - n_{d+1}) = 2*n_{capH} + sum_{d=capH+1}^{H-1} n_d - n_H! Wait:
  // d=0..1: (2*n0 - n1) + (2*n1 - n2) = 2*n0 + n1 - n2 = 2*1 + 2 - 2 = 2! YES! It's 2*n_{capH}, not 1*n_{capH}!
}
function exactMaxSibs(H, capH, k) {
  const n = (d) => Math.min(2 ** d, k);
  let total = 0;
  for (let d = capH; d < H; d++) total += 2 * n(d) - n(d + 1);
  return total;
}

console.log('\n=== Cap Height Sweep (Q=17, 4 trees of depths [23,23,23,19]) ===');
console.log('capH | capRootsB | fullPathsB | fullTotalB | multiAvgB | multiObsMaxB | multiMathMaxB | (cap+multiAvg) | (cap+mathMax)');
for (let capH = 0; capH <= 6; capH++) {
  const capRootsB = 4 * (2 ** capH) * 32;
  const fullLevels = (23 - capH) * 3 + (19 - capH);
  const fullPathsB = fullLevels * 17 * 32;
  const obs = allIdx.map(idx => {
    let s = 0;
    for (const tr of vk.trees) s += needSibs(idx.map(i => i >>> tr.shift), tr.depth - capH);
    return s * 32;
  });
  const avgB = obs.reduce((a, b) => a + b, 0) / obs.length;
  const obsMaxB = Math.max(...obs);
  const mathMaxB = (3 * exactMaxSibs(23, capH, 17) + exactMaxSibs(19, capH, 17)) * 32;
  console.log(
    `${String(capH).padStart(4)} | ${String(capRootsB).padStart(9)} | ${String(fullPathsB).padStart(10)} | ${String(capRootsB + fullPathsB).padStart(10)} | ` +
    `${avgB.toFixed(0).padStart(9)} | ${String(obsMaxB).padStart(12)} | ${String(mathMaxB).padStart(13)} | ` +
    `${(capRootsB + avgB).toFixed(0).padStart(14)} | ${String(capRootsB + mathMaxB).padStart(13)}`
  );
}
