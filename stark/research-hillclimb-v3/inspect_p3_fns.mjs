import fs from 'node:fs';
import path from 'node:path';
import {vkxA, encodeA} from '../plonky3-batch/onchain/modela.mjs';
import {makePlanA, spendA} from '../plonky3-batch/onchain/layout-x/layoutx.mjs';
import {tokens} from '../plonky3-batch/onchain/layout-x/compact.mjs';
import {evaluateTx} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const SUB_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5';
const FRESH_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/fresh/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/abc68028c5ceb0c176cd00cbf3402df230bce89e3e3286fb9bac60901d0fe448';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vk = vkxA(JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'vk.json'), 'utf8'), exact));
const layout = JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'layout.json'), 'utf8'));
const vecFile = fs.readdirSync(FRESH_DIR).find(f => f.endsWith('.json'));
const v = JSON.parse(fs.readFileSync(path.join(FRESH_DIR, vecFile), 'utf8'), exact);
const pis = v.publicValues.flat().map(BigInt);

// Inspect uncompacted function table of d28-p2-1tx-cap5 by building without compact!
const planNoCompact = makePlanA(vk, [[3,3,3,3,3,2]], {nc: 1, opt: {...layout.opt, compact: false}});
const planCompact   = makePlanA(vk, [[3,3,3,3,3,2]], {nc: 1, opt: {...layout.opt}});

const outs = [{lockingBytecode: new Uint8Array(25), valueSatoshis: 900_000n}];
const sp0 = spendA(vk, planNoCompact, Buffer.from(v.proofHex, 'hex'), pis, outs);
const sp1 = spendA(vk, planCompact,   Buffer.from(v.proofHex, 'hex'), pis, outs);

console.log(`Uncompacted blob1: ${sp0.pg.code[0].length} B, Compacted blob1: ${sp1.pg.code[0].length} B (saved ${sp0.pg.code[0].length - sp1.pg.code[0].length} B)`);
console.log(`Redeem R: ${sp1.pg.redeem.length} B`);

// Parse OP_DEFINEs in uncompacted blob1 using OP_DEFINE = 0x89? Wait let's check actual token format
const ts0 = tokens(sp0.pg.code[0]);
console.log('Sample token keys:', ts0[0], ts0[ts0.length - 1]);
const defs0 = [];
for (let i = 0; i < ts0.length; i++) {
  if (ts0[i].raw === '89') { // OP_DEFINE
    defs0.push({id: ts0[i-1].raw, bodyLen: ts0[i-2].raw.length / 2, rawLen: (ts0[i-2].raw.length + ts0[i-1].raw.length)/2 + 1});
  }
}
const ts1 = tokens(sp1.pg.code[0]);
const defs1 = [];
for (let i = 0; i < ts1.length; i++) {
  if (ts1[i].raw === '89') {
    defs1.push({id: ts1[i-1].raw, bodyLen: ts1[i-2].raw.length / 2, rawLen: (ts1[i-2].raw.length + ts1[i-1].raw.length)/2 + 1});
  }
}
console.log(`Uncompacted OP_DEFINEs: ${defs0.length}, Compacted OP_DEFINEs: ${defs1.length}`);
defs0.sort((a,b) => b.bodyLen - a.bodyLen);
console.log('Top 20 uncompacted OP_DEFINEs:');
for (const d of defs0.slice(0, 20)) console.log(`  id=${d.id.padEnd(8)} pushLen=${String(d.bodyLen).padStart(4)} B`);

// Evaluate sp1 on bchStdPatched
const ev = evaluateTx(sp1.txs[0], 'bchStdPatched');
console.log('\n=== Patched libauth (BCHN 29.1.0) eval of d28-p2-1tx-cap5 ===');
for (const r of ev) {
  console.log(`  IN ${r.input}: ok=${r.accepted} unl=${r.unlocking} B | op=${r.opCost} (${r.opPct}%) | instr=${r.instr} arith=${r.arith} pushed=${r.pushed} hash=${r.iters}`);
}
