import fs from 'node:fs';
import path from 'node:path';
import {vkxA} from '../plonky3-batch/onchain/modela.mjs';
import {makePlanA, spendA} from '../plonky3-batch/onchain/layout-x/layoutx.mjs';
import {compactProgram, parseProgramDefs} from '../whir-m1-d13-v2/onchain/lib/compact.mjs';
import {evaluateTx} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const SUB_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5';
const FRESH_DIR = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/fresh/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/abc68028c5ceb0c176cd00cbf3402df230bce89e3e3286fb9bac60901d0fe448';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vk = vkxA(JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'vk.json'), 'utf8'), exact));
const layout = JSON.parse(fs.readFileSync(path.join(SUB_DIR, 'layout.json'), 'utf8'));
const vecFile = fs.readdirSync(FRESH_DIR).find(f => f.endsWith('.json'));
const v = JSON.parse(fs.readFileSync(path.join(FRESH_DIR, vecFile), 'utf8'), exact);
const pis = v.publicValues.flat().map(BigInt);

// Rebuild outputs from vector
const outs = v.outputs.map(o => ({
  lockingBytecode: Buffer.from(o.lockingBytecode, 'hex'),
  valueSatoshis: BigInt(o.valueSatoshis),
  ...(o.token ? {token: {
    amount: BigInt(o.token.amount ?? 0),
    category: Buffer.from(o.token.category, 'hex'),
    ...(o.token.nft ? {nft: {capability: o.token.nft.capability, commitment: Buffer.from(o.token.nft.commitment, 'hex')}} : {}),
  }} : {}),
}));

const planNoCompact = makePlanA(vk, [[3,3,3,3,3,2]], {nc: 1, opt: {...layout.opt, compact: false}});
const planCompact   = makePlanA(vk, [[3,3,3,3,3,2]], {nc: 1, opt: {...layout.opt}});
const sp0 = spendA(vk, planNoCompact, Buffer.from(v.proofHex, 'hex'), pis, outs);
const sp1 = spendA(vk, planCompact,   Buffer.from(v.proofHex, 'hex'), pis, outs);

console.log('=== Baseline d28-p2-1tx-cap5 (with real vector outputs) ===');
const ev1 = evaluateTx(sp1.txs[0], 'bchStdPatched');
for (const r of ev1) {
  console.log(`  IN ${r.input}: ok=${r.accepted} unl=${r.unlocking} B | op=${r.opCost} (${r.opPct}%) | hash=${r.iters}`);
}

// Parse sp0 raw blob1 defs
const rawBlob = sp0.pg.code[0];
const parsed = parseProgramDefs(rawBlob);
console.log(`\nParsed rawBlob (${rawBlob.length} B): ${parsed.defs.length} defs, tail=${parsed.tail.length} tokens`);
// Pinned IDs: computed call targets (DAG ops 100..113, roles >= 1000, ID_CODE=990)
const pinnedIds = new Set(parsed.defs.filter(d => (d.id >= 100 && d.id <= 113) || d.id >= 990).map(d => d.id));
console.log('Pinned IDs:', [...pinnedIds].sort((a,b)=>a-b));

// Try CashIR compactProgram on rawBlob with conservative hot set (IDs 16..35 are core arith/loop ops)
const coreFrozen = new Set(parsed.defs.filter(d => d.id < 45 || (d.id >= 100 && d.id <= 113)).map(d => d.id));
const resA = compactProgram(rawBlob, {pinnedIds, frozenOrigIds: coreFrozen, maxOutlines: 180, minSave: 2});
console.log(`compactProgram (coreFrozen): ${rawBlob.length} B -> ${resA.bytecode.length} B (vs d28's ${sp1.pg.code[0].length} B, delta ${resA.bytecode.length - sp1.pg.code[0].length} B, outlines=${resA.outlines})`);

// Also test compactProgram with ONLY tiny hot functions frozen (just arithmetic & loops)
const minFrozen = new Set(parsed.defs.filter(d => d.id <= 30 || (d.id >= 100 && d.id <= 113)).map(d => d.id));
const resB = compactProgram(rawBlob, {pinnedIds, frozenOrigIds: minFrozen, maxOutlines: 200, minSave: 2});
console.log(`compactProgram (minFrozen):  ${rawBlob.length} B -> ${resB.bytecode.length} B (vs d28's ${sp1.pg.code[0].length} B, delta ${resB.bytecode.length - sp1.pg.code[0].length} B, outlines=${resB.outlines})`);

// Also test compactProgram with NOTHING frozen (absolute lower bound of CashIR compactor on blob1)
const resC = compactProgram(rawBlob, {pinnedIds, frozenOrigIds: new Set(), maxOutlines: 250, minSave: 2});
console.log(`compactProgram (noFrozen):   ${rawBlob.length} B -> ${resC.bytecode.length} B (vs d28's ${sp1.pg.code[0].length} B, delta ${resC.bytecode.length - sp1.pg.code[0].length} B, outlines=${resC.outlines})`);

// Check op-cost of uncompacted sp0 on bchStdPatched to see how much op-cost compaction added
const ev0 = evaluateTx(sp0.txs[0], 'bchStdPatched');
console.log('\n=== Uncompacted d28 (blob1 = 9433 B) op-costs ===');
for (const r of ev0) {
  console.log(`  IN ${r.input}: ok=${r.accepted} unl=${r.unlocking} B | op=${r.opCost} (${r.opPct}%) | delta vs compacted=${r.opCost - ev1[r.input].opCost}`);
}
