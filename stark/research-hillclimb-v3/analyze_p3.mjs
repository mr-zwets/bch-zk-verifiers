import fs from 'node:fs';
import path from 'node:path';
import {vkxA, encodeA} from '../plonky3-batch/onchain/modela.mjs';

const SUB_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5';
const SET_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/sets/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28';
const FRESH_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/fresh/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/abc68028c5ceb0c176cd00cbf3402df230bce89e3e3286fb9bac60901d0fe448';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vkRaw = JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'vk.json'), 'utf8'), exact);
const vk = vkxA(vkRaw);

console.log('=== VK SHAPE ===');
console.log({Q: vk.Q, L: vk.L, capHeight: vk.capHeight, logBlowup: vk.logBlowup, logArities: vk.logArities, logFinal: vk.logFinal});
console.log('Trees:');
let totalLevels = 0;
for (let i = 0; i < vk.trees.length; i++) {
  const tr = vk.trees[i];
  const levels = tr.depth - tr.capH;
  totalLevels += levels;
  console.log(`  tree ${i}: depth=${tr.depth}, capH=${tr.capH}, levels=${levels}, shift=${tr.shift}, leafBytes=${tr.leafBytes ?? '?'}`);
}
console.log(`Total path levels per query: ${totalLevels} -> ${totalLevels * 32} B/query, ${totalLevels * 32 * vk.Q} B across ${vk.Q} queries`);

// Collect all vector JSONs
const vecFiles = [];
const pubVecDir = path.join(SET_DIR, 'vectors');
if (fs.existsSync(pubVecDir)) {
  for (const f of fs.readdirSync(pubVecDir).sort()) {
    if (f.endsWith('.json')) vecFiles.push(path.join(pubVecDir, f));
  }
}
if (fs.existsSync(FRESH_DIR)) {
  for (const f of fs.readdirSync(FRESH_DIR).sort()) {
    if (f.endsWith('.json')) vecFiles.push(path.join(FRESH_DIR, f));
  }
}
console.log(`\nFound ${vecFiles.length} cached proof vectors`);

// Check one vector structure
const sample = JSON.parse(fs.readFileSync(vecFiles[0], 'utf8'), exact);
console.log('Sample vector keys:', Object.keys(sample));

function needSibs(leaves, levels) {
  let cnt = 0;
  let cur = new Set(leaves);
  for (let l = 0; l < levels; l++) {
    for (const k of cur) if (!cur.has(k ^ 1)) cnt++;
    cur = new Set([...cur].map((k) => k >>> 1));
  }
  return cnt;
}

// Compute exact worst-case upper bound for k leaves in a tree of height L (levels below cap):
// Wait: for k sorted leaves at height L (with capH >= 0), maximum siblings in a binary tree of height L with k leaves:
// Actually, any k distinct leaves in a height-L tree have at most k*L - something? No, wait: if leaves are spread across 2^capH subtrees!
// Wait: each of the 2^capH subtrees has height `levels`!
// With 2^capH = 32 subtrees (cap=5) and k <= 17 leaves:
// If all k leaves fall in DIFFERENT cap subtrees, they share ZERO siblings below the cap!
// WAIT A SECOND! Check how many cap subtrees exist: 2^5 = 32!!
// Let's check for each tree how many siblings are actually shared!

let stats = {
  fullTotal: 0,
  globalMulti: [],
  sorted5_44333: [],
  sorted5_44432: [],
  sorted4_5444: [],
  unsorted6_333332: [],
  perTreeGlobal: vk.trees.map(() => []),
  leafLen0: 0,
  pthLen0: 0,
  uniqueLeafPerTree: vk.trees.map(() => []),
};

for (const vf of vecFiles) {
  const v = JSON.parse(fs.readFileSync(vf, 'utf8'), exact);
  const proofHex = v.proofHex ?? v.proof_hex ?? v.proof;
  if (!proofHex) continue;
  const pis = (v.public_values ?? v.publicValues).flat().map(BigInt);
  const enc = encodeA(vk, Buffer.from(proofHex, 'hex'), pis, null);
  stats.leafLen0 = enc.L[0].length;
  stats.pthLen0 = enc.PTH[0].length;

  const fullPerQuery = vk.trees.reduce((a, tr) => a + (tr.depth - tr.capH), 0);
  stats.fullTotal = fullPerQuery * vk.Q;

  const idx = enc.idx;
  // Sort query indices while preserving duplicates
  const sortedIdx = [...idx].sort((a, b) => a - b);

  let gSum = 0;
  let u6Sum = 0;
  let s5aSum = 0, s5aMaxChunk = 0;
  let s5bSum = 0, s5bMaxChunk = 0;
  let s4Sum = 0, s4MaxChunk = 0;

  const chunks5a = [[0,4],[4,8],[8,11],[11,14],[14,17]];
  const chunks5b = [[0,4],[4,8],[8,12],[12,15],[15,17]];
  const chunks4  = [[0,5],[5,9],[9,13],[13,17]];
  const chunks6  = [[0,3],[3,6],[6,9],[9,12],[12,15],[15,17]];

  const chunkSibs5a = chunks5a.map(() => 0);
  const chunkSibs5b = chunks5b.map(() => 0);
  const chunkSibs4  = chunks4.map(() => 0);

  for (let ti = 0; ti < vk.trees.length; ti++) {
    const tr = vk.trees[ti];
    const levels = tr.depth - tr.capH;
    const leaves = idx.map((i) => i >>> tr.shift);
    const sLeaves = sortedIdx.map((i) => i >>> tr.shift);

    const g = needSibs(leaves, levels);
    gSum += g;
    stats.perTreeGlobal[ti].push(g);
    stats.uniqueLeafPerTree[ti].push(new Set(leaves).size);

    for (const [lo, hi] of chunks6) u6Sum += needSibs(leaves.slice(lo, hi), levels);
    chunks5a.forEach(([lo, hi], ci) => { const c = needSibs(sLeaves.slice(lo, hi), levels); s5aSum += c; chunkSibs5a[ci] += c; });
    chunks5b.forEach(([lo, hi], ci) => { const c = needSibs(sLeaves.slice(lo, hi), levels); s5bSum += c; chunkSibs5b[ci] += c; });
    chunks4.forEach(([lo, hi], ci) => { const c = needSibs(sLeaves.slice(lo, hi), levels); s4Sum += c; chunkSibs4[ci] += c; });
  }
  stats.globalMulti.push(gSum);
  stats.unsorted6_333332.push(u6Sum);
  stats.sorted5_44333.push({sum: s5aSum, chunks: chunkSibs5a});
  stats.sorted5_44432.push({sum: s5bSum, chunks: chunkSibs5b});
  stats.sorted4_5444.push({sum: s4Sum, chunks: chunkSibs4});
}

console.log(`\nPer-query breakdown: L_q = ${stats.leafLen0} B, PTH_q = ${stats.pthLen0} B, Total = ${stats.leafLen0 + stats.pthLen0} B`);
console.log(`Full paths: ${stats.fullTotal} digests = ${stats.fullTotal * 32} B`);

const mm = (arr) => ({min: Math.min(...arr), avg: (arr.reduce((a,b)=>a+b,0)/arr.length).toFixed(1), max: Math.max(...arr)});
console.log('\nPer-tree global multiproof digests (and unique leaves out of 17):');
for (let ti = 0; ti < vk.trees.length; ti++) {
  const tr = vk.trees[ti];
  const levels = tr.depth - tr.capH;
  const full = levels * vk.Q;
  const m = mm(stats.perTreeGlobal[ti]);
  const ul = mm(stats.uniqueLeafPerTree[ti]);
  console.log(`  tree ${ti} (depth=${tr.depth}, capH=${tr.capH}, L=${levels}, shift=${tr.shift}): full=${full} (${full*32}B), uniqueLeaves=${ul.min}/${ul.avg}/${ul.max}, multi=${m.min}/${m.avg}/${m.max} (saves avg ${((full - m.avg)*32).toFixed(0)}B, min ${((full - m.max)*32)}B)`);
}

const gmm = mm(stats.globalMulti);
console.log(`\nGlobal multiproof across all 17 queries: min=${gmm.min}, avg=${gmm.avg}, max=${gmm.max} digests`);
console.log(`  -> Saves vs full (${stats.fullTotal}): avg ${((stats.fullTotal - gmm.avg)*32).toFixed(0)} B, worst-case ${(stats.fullTotal - gmm.max)*32} B`);

const u6mm = mm(stats.unsorted6_333332);
console.log(`\nUnsorted 6 inputs [3,3,3,3,3,2]: min=${u6mm.min}, avg=${u6mm.avg}, max=${u6mm.max} digests -> saves avg ${((stats.fullTotal - u6mm.avg)*32).toFixed(0)} B, worst ${(stats.fullTotal - u6mm.max)*32} B`);

for (const [label, arr, sizes] of [
  ['Sorted 5 inputs [4,4,3,3,3]', stats.sorted5_44333, [4,4,3,3,3]],
  ['Sorted 5 inputs [4,4,4,3,2]', stats.sorted5_44432, [4,4,4,3,2]],
  ['Sorted 4 inputs [5,4,4,4]',   stats.sorted4_5444,  [5,4,4,4]],
]) {
  const sums = arr.map(x => x.sum);
  const smm = mm(sums);
  console.log(`\n${label}: total digests min=${smm.min}, avg=${smm.avg}, max=${smm.max} -> saves avg ${((stats.fullTotal - smm.avg)*32).toFixed(0)} B, worst ${(stats.fullTotal - smm.max)*32} B`);
  sizes.forEach((k, ci) => {
    const cs = arr.map(x => x.chunks[ci]);
    const cmm = mm(cs);
    const maxUnl = k * stats.leafLen0 + cmm.max * 32;
    const avgUnl = k * stats.leafLen0 + Number(cmm.avg) * 32;
    console.log(`  chunk ${ci} (${k}q): sibs min=${cmm.min}/avg=${cmm.avg}/max=${cmm.max} | leaves=${k*stats.leafLen0}B + sibs_max=${cmm.max*32}B = ${maxUnl}B (avg ${avgUnl.toFixed(0)}B)`);
  });
}
