import fs from 'node:fs';
import path from 'node:path';
import {vkxA, encodeA} from '../plonky3-batch/onchain/modela.mjs';
import {makePlanA, spendA} from '../plonky3-batch/onchain/layout-x/layoutx.mjs';
import {evaluateTx} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const SUB_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5';
const FRESH_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/fresh/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/abc68028c5ceb0c176cd00cbf3402df230bce89e3e3286fb9bac60901d0fe448';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vk = vkxA(JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'vk.json'), 'utf8'), exact));
const layout = JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'layout.json'), 'utf8'));

// 1. Measure cap=0 sorted 2-shard (9+8) and 5-shard ([4,4,3,3,3]) vs cap=5 full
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
function mathMaxSibs(H, capH, k) {
  const n = (d) => Math.min(2 ** d, k);
  let total = 0;
  for (let d = capH; d < H; d++) total += 2 * n(d) - n(d + 1);
  return total;
}

console.log('=== cap=0 Sharded Pruned Merkle (4 trees, depths [23,23,23,19], capRoots=128 B) ===');
for (const [label, shards] of [
  ['Global 1-shard [17]', [[0,17]]],
  ['Sorted 2-shard [9,8]', [[0,9],[9,17]]],
  ['Sorted 3-shard [6,6,5]', [[0,6],[6,12],[12,17]]],
  ['Sorted 5-shard [4,4,3,3,3]', [[0,4],[4,8],[8,11],[11,14],[14,17]]],
]) {
  const totals = allIdx.map(idx => {
    const sIdx = [...idx].sort((a,b) => a - b);
    let tot = 0;
    for (const tr of vk.trees) {
      for (const [lo, hi] of shards) {
        tot += needSibs(sIdx.slice(lo, hi).map(i => i >>> tr.shift), tr.depth);
      }
    }
    return tot * 32;
  });
  const avg = totals.reduce((a,b)=>a+b,0) / totals.length;
  const maxObs = Math.max(...totals);
  const mathMax = shards.reduce((acc, [lo, hi]) => {
    const k = hi - lo;
    return acc + (3 * mathMaxSibs(23, 0, k) + mathMaxSibs(19, 0, k)) * 32;
  }, 0);
  // Compare vs cap=5 full = 41088 B
  console.log(`  ${label.padEnd(28)}: cap+avg=${(128+avg).toFixed(0).padStart(5)} B (vs cap5 ${(128+avg-41088).toFixed(0).padStart(6)} B) | cap+obsMax=${String(128+maxObs).padStart(5)} B | cap+mathMax=${String(128+mathMax).padStart(5)} B (vs cap5 ${128+mathMax-41088} B)`);
}

// 2. Test more aggressive compact=prof + hpart tuning on d28-p2-1tx-cap5
const v0 = JSON.parse(fs.readFileSync(vecFiles[0], 'utf8'), exact);
const pis0 = v0.publicValues.flat().map(BigInt);
const outs0 = v0.outputs.map(o => ({
  lockingBytecode: Buffer.from(o.lockingBytecode, 'hex'),
  valueSatoshis: BigInt(o.valueSatoshis),
}));

console.log('\n=== Tuning hpart + compact=prof (lq/lc/lh) on d28-p2-1tx-cap5 ===');
for (const [label, extraOpt] of [
  ['baseline (hpart=24:, lc=250, lq=25)', {}],
  ['hpart=18:, lc=250, lq=25', {hpart: '18:'}],
  ['hpart=16:, lc=250, lq=25', {hpart: '16:'}],
  ['hpart=16:, lc=50, lq=5', {hpart: '16:', lc: 50, lq: 5}],
  ['hpart=16:, lc=0, lq=0, lh=0', {hpart: '16:', lc: 0, lq: 0, lh: 0}],
  ['hpart=12:, lc=0, lq=0, lh=0', {hpart: '12:', lc: 0, lq: 0, lh: 0}],
]) {
  try {
    const plan = makePlanA(vk, [[3,3,3,3,3,2]], {nc: 1, opt: {...layout.opt, ...extraOpt}});
    const sp = spendA(vk, plan, Buffer.from(v0.proofHex, 'hex'), pis0, outs0);
    const ev = evaluateTx(sp.txs[0], 'bchStdPatched');
    const ok = ev.every(r => r.accepted);
    const maxPct = Math.max(...ev.map(r => r.opPct));
    const maxIn = ev.find(r => r.opPct === maxPct).input;
    console.log(`  ${label.padEnd(36)}: blob1=${sp.pg.code[0].length} B (delta ${sp.pg.code[0].length - 8122}) | tx=${sp.txs[0].txBytes} B | ok=${ok} | IN0=${ev[0].opPct}% IN1=${ev[1].opPct}% IN2=${ev[2].opPct}% IN7=${ev[7].opPct}% (max ${maxPct}% @ IN${maxIn})`);
  } catch (e) {
    console.log(`  ${label.padEnd(36)}: ERROR ${e.message}`);
  }
}
