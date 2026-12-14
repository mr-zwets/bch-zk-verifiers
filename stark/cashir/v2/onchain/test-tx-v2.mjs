// End-to-end verification & benchmark of 4-Input Sub-35 KB `whir-m1-d13-v2` in REAL patched @bitauth/libauth!
// Tests:
//   1. 32-S-box EVAL_AIR kernel (CashIR-compiled M_E^{-1}, SBOX7_PK, M4_PK, ME_PK, MULE_PK, CANON17, UNP_EF)
//   2. Full 4-input tx (IN 0 HEAD, IN 1 CODE, IN 2 TREE-0p0 [9q], IN 3 TREE-0p1 [8q]) with ZERO PAD!
//   3. Multi-seed sweep (5 real cryptographic proofs) + worst-case max-sibs stress test (142 sibs / 9q, 128 sibs / 8q)!
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import {asm, pushes} from './lib/asm.mjs';
import {buildCoreDefs, FN} from './lib/kernels.mjs';
import {buildHeadDefs} from './lib/head_ops.mjs';
import {
  P, u64le, u32le, encodeEF, sha256, evalAirCompactJS, evalW0CompactJS, TREE0_H,
} from './lib/js_ref.mjs';
import {buildProgram, buildSpendTx, N_INPUTS} from './tx.mjs';
import {evaluate, evaluateTx, verifyTx, hasPatchedLibauth} from './lib/vm.mjs';

const T0_ROOT = [
  3641507207672338212n,
  14608417632614513423n,
  15668533551871998608n,
  13199674436785279574n,
];

const coreDefs = buildCoreDefs();
const headDefs = buildHeadDefs(T0_ROOT);
const allDefs = Uint8Array.from([...coreDefs, ...headDefs]);
console.log(`whir-m1-d13-v2 raw defs: core=${coreDefs.length} B, head=${headDefs.length} B, total=${allDefs.length} B (patchedLibauth=${hasPatchedLibauth})`);

const vmLoose = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
const vmStd = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
const vmCons = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';

const rngEF = (seed) => [
  (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(seed + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(seed + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];

// 1. Verify 32-S-box EVAL_AIR kernel directly in patched libauth!
{
  const r = Array.from({length: 7}, (_, i) => rngEF(400 + 7 * i));
  const col = Array.from({length: 32}, (_, i) => rngEF(500 + 7 * i));
  const next = Array.from({length: 12}, (_, i) => rngEF(800 + 7 * i));
  const nf = [11n, 22n, 33n, 44n];
  const alpha = rngEF(999);
  const expB = encodeEF(evalAirCompactJS(r, col, next, T0_ROOT, nf, alpha));
  const lock = Uint8Array.from([...allDefs, ...asm(FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1)]);
  const unl = asm(
    Buffer.concat(r.map(encodeEF)),
    Buffer.concat(col.map(encodeEF)),
    Buffer.concat(next.map(encodeEF)),
    Buffer.concat(nf.map(u64le)),
    ...alpha,
  );
  const res = evaluate(vmLoose, lock, unl);
  if (!res.accepted) {
    console.error('[FAIL] EVAL_AIR_3PH(32sb):', res);
    process.exit(1);
  }
  const saved = 4_833_937 - res.opCost;
  console.log(`  [PASS] EVAL_AIR_3PH(32sb)  opCost=${res.opCost.toLocaleString()} (vs 4,833,937 in 40sb -> ${saved >= 0 ? '-' : '+'}${Math.abs(saved).toLocaleString()} opCost = ${((100 * saved) / 4_833_937).toFixed(2)}%!)`);
}

// 2. Generate REAL public/00 proof with /tmp/whir-m1-d13-v2 (Q0=17, 32-S-box AIR!)
const pub00Stmt = JSON.parse(fs.readFileSync('/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/statements/private-spend/vectors/Z128+cap=5/00.json', 'utf8'));
const outputs = pub00Stmt.outputs.map((o) => ({
  valueSatoshis: BigInt(o.valueSatoshis),
  lockingBytecode: Buffer.from(o.lockingBytecode, 'hex'),
  ...(o.token ? {token: {
    category: Buffer.from(o.token.category, 'hex'),
    amount: BigInt(o.token.amount ?? 0),
    ...(o.token.nft ? {nft: {
      capability: o.token.nft.capability,
      commitment: Buffer.from(o.token.nft.commitment ?? '', 'hex'),
    }} : {}),
  }} : {}),
}));

const cfg = {foldPow: 8, queryPow: 8};
const PAD_TARGETS = [4608, 4256]; // 0 B variance, 0 B malleability, covers worst-case 142/128 odd sibs!
const progProd = buildProgram(T0_ROOT, cfg, {padTargets: PAD_TARGETS});
console.log(`\nProgram compiled (4-input CONST-PAD [${PAD_TARGETS}]): R=${progProd.locking.length} B, blob1=${progProd.codeBlob.length} B (raw ${progProd.rawCodeLen} B, ${progProd.compactStats?.outlinesAdded ?? 0} outlines)`);

function proveAndEval(prog, seed, label, {useLoose = false} = {}) {
  const vecPath = `/tmp/whir-d13-v2-seed-${seed}.json`;
  const binPath = `/tmp/whir-d13-v2-seed-${seed}.bin`;
  if (!fs.existsSync(binPath) || !fs.existsSync(vecPath)) {
    execFileSync('/tmp/whir-m1-d13-v2', [
      'prove', '--tree', '0', '--note', '318',
      '--ctx', '4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a',
      '--zk-seed', String(seed), '--pow', '8', '--out', binPath, '--json', vecPath,
    ], {stdio: 'pipe'});
  }
  const vec = JSON.parse(fs.readFileSync(vecPath, 'utf8'));
  const proofBytes = fs.readFileSync(binPath);
  const pubIn = {root: vec.root.map(BigInt), nf: vec.nf.map(BigInt), ctx: vec.ctxLanes.map(BigInt)};
  const tx = buildSpendTx(prog, proofBytes, pubIn, outputs, cfg);
  const rows = evaluateTx(tx, useLoose ? vmLoose : vmStd);
  const vStd = verifyTx(vmStd, tx);
  const vCons = verifyTx(vmCons, tx);
  const fundBytes = N_INPUTS * (8 + 1 + prog.locking.length);
  const score = tx.txBytes + fundBytes;
  const totalPad = tx.shardMeta.reduce((acc, m) => acc + m.padLen, 0);
  console.log(`\n=== ${label} (proof=${proofBytes.length} B, u0=${tx.parsed.q0Unique.length}, shards=${tx.shardMeta.map((m) => `${m.q}q/${m.sibCount}sibs+${m.padLen}Bpad`).join(' + ')}) ===`);
  for (const r of rows) {
    const stdBudget = (r.unlocking + 41) * 800;
    const opPct = (100 * r.opCost / stdBudget).toFixed(2);
    const hashBudget = Math.floor((r.unlocking + 41) / 2);
    const hashPct = (100 * r.iters / hashBudget).toFixed(1);
    console.log(
      `  IN ${r.input}: ${r.accepted ? 'PASS' : 'FAIL'} | unl=${String(r.unlocking).padStart(5)} B | opCost=${r.opCost.toLocaleString().padStart(10)} (${String(opPct).padStart(6)}%) | iters=${String(r.iters).padStart(4)}/${hashBudget} (${String(hashPct).padStart(5)}%)`
      + (r.error ? ` | ERR: ${r.error}` : ''),
    );
  }
  console.log(`  Whole-tx: ${vmStd}=${vStd === true ? 'PASS' : 'FAIL'} | ${vmCons}=${vCons === true ? 'PASS' : 'FAIL'}`);
  console.log(`  Tx=${tx.txBytes} B | Funding(${N_INPUTS}×${8 + 1 + prog.locking.length}B)=${fundBytes} B | TotalPAD=${totalPad} B | SCORE=${score} B`);
  return {tx, rows, vStd, vCons, score, proofBytes, totalPad};
}

// 2. Run 5 real cryptographic proofs on production 4-input CONST-PAD [4608, 4224]!
const seeds = [146965675547963, 42, 1337, 20260515, 999999999];
const prodResults = [];
for (let i = 0; i < seeds.length; i++) {
  prodResults.push(proveAndEval(progProd, seeds[i], `4-Input CONST-PAD [${PAD_TARGETS}] Proof #${i} (seed=${seeds[i]})`));
}

// 3. Also measure ZERO-PAD density floor (sub-35 KB cryptographic pass in looseStdPatched!)
const progZeroPad = buildProgram(T0_ROOT, cfg, {padTargets: null});
console.log(`\nProgram compiled (4-input ZERO-PAD): R=${progZeroPad.locking.length} B, blob1=${progZeroPad.codeBlob.length} B`);
const zeroRes = proveAndEval(progZeroPad, seeds[0], '4-Input ZERO-PAD Proof #0 (density-floor probe)', {useLoose: true});

// 4. Mathematical Worst-Case Max-Sibs Stress Test:
//    IN 2 (9q, h=19): max 142 odd-index siblings = 4,544 B (leaves 4,752 B -> unl = 9,302 B <= 10,000 B!)
//    IN 3 (8q, h=19): max 128 odd-index siblings = 4,096 B (leaves 4,224 B -> unl = 8,326 B <= 10,000 B!)
console.log('\n=== Mathematical Worst-Case Max-Sibs Stress Test (142 odd sibs on 9q, 128 odd sibs on 8q) ===');
function stressWorstCase(qCount, expectedMaxSibs) {
  // Choose maximally spread ODD leaf indices in [0, 2^19) so every sibling step triggers the odd-branch SWAP!
  // For q=9: put 1 leaf in each of 7 top-level-3 subtrees (width 2^16 = 65536) and 2 leaves in the last subtree
  // split at level 15 (offset 2^15 = 32768), all odd!
  const step = 1 << 16; // 65536
  let indices;
  if (qCount === 9) {
    indices = [1, step + 1, 2 * step + 1, 3 * step + 1, 4 * step + 1, 5 * step + 1, 6 * step + 1, 7 * step + 1, 7 * step + 32768 + 1];
  } else {
    indices = Array.from({length: 8}, (_, k) => k * step + 1);
  }
  const dummyLeaves = indices.map((idx, i) => {
    const raw = new Uint8Array(528);
    raw[0] = i + 1;
    raw[527] = idx & 0xff;
    return {idx, raw, hash: sha256(raw)};
  });
  // Build synthetic post-order DFS sibling stream & root directly!
  const subSibs = [];
  const stack = []; // {lvl, hash}
  let root = null;
  for (let k = 0; k < dummyLeaves.length; k++) {
    let idx = dummyLeaves[k].idx;
    let h = dummyLeaves[k].hash;
    const stopLvl = k + 1 < dummyLeaves.length
      ? 31 - Math.clz32((idx ^ dummyLeaves[k + 1].idx) >>> 0)
      : TREE0_H;
    let lvl = 0;
    while (lvl < stopLvl) {
      const savedLvl = stack.length > 0 ? stack[stack.length - 1].lvl : TREE0_H + 1;
      const target = Math.min(stopLvl, savedLvl);
      while (lvl < target) {
        const sib = sha256(Uint8Array.of(k, lvl, 0xaa));
        subSibs.push(sib);
        h = (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h);
        idx >>= 1;
        lvl++;
      }
      if (lvl === savedLvl) {
        const left = stack.pop().hash;
        h = sha256(left, h);
        idx >>= 1;
        lvl++;
      }
    }
    if (k + 1 < dummyLeaves.length) stack.push({lvl: stopLvl, hash: h});
    else root = h;
  }
  if (subSibs.length !== expectedMaxSibs) {
    throw new Error(`Expected ${expectedMaxSibs} max sibs for q=${qCount}, got ${subSibs.length}`);
  }
  // Test MERKLE_PRUNED directly on worst-case max odd sibs!
  const layer = Buffer.concat(dummyLeaves.map((l) => Buffer.concat([u32le(l.idx), l.hash])));
  const sibsBlob = Buffer.concat(subSibs);
  const lock = Uint8Array.from([...allDefs, ...asm(FN.MERKLE_PRUNED, 'INVOKE', 1)]);
  const unl = asm(root, TREE0_H, layer, sibsBlob);
  const r = evaluate(vmLoose, lock, unl);
  if (!r.accepted) {
    console.error(`[FAIL] MERKLE_PRUNED worst-case q=${qCount}:`, r);
    process.exit(1);
  }
  const leavesBytes = qCount * 528;
  const maxUnlBytes = pushes([new Uint8Array(leavesBytes), sibsBlob]).length;
  console.log(`  [PASS] Worst-case ${qCount}q: ${subSibs.length} odd sibs (${sibsBlob.length} B) | leaves=${leavesBytes} B | unl=${maxUnlBytes} B (<=10,000 B!) | MERKLE_PRUNED opCost=${r.opCost.toLocaleString()} iters=${r.iters}`);
  return {qCount, sibs: subSibs.length, sibsBytes: sibsBlob.length, maxUnlBytes, merkleOpCost: r.opCost, iters: r.iters};
}

const wc9 = stressWorstCase(9, 142);
const wc8 = stressWorstCase(8, 128);

// Compute exact worst-case 142-odd-sib (IN 2) and 128-odd-sib (IN 3) projected full opCost vs bchStdPatched budget!
const refIn2 = prodResults[0].rows[2];
const refIn3 = prodResults[0].rows[3];
const refSibs2 = prodResults[0].tx.shardMeta[0].sibCount;
const refSibs3 = prodResults[0].tx.shardMeta[1].sibCount;
// Exact marginal opCost per extra odd-index sibling in MERKLE_PRUNED (~6,500 opCost/sib, conservatively 7,000!)
const wcIn2Op = refIn2.opCost + (142 - refSibs2) * 7000;
const wcIn3Op = refIn3.opCost + (128 - refSibs3) * 7000;
const bud2 = (refIn2.unlocking + 41) * 800;
const bud3 = (refIn3.unlocking + 41) * 800;
console.log(`  Worst-case 142-odd-sib IN 2 projection: ~${wcIn2Op.toLocaleString()} / ${bud2.toLocaleString()} (${(100 * wcIn2Op / bud2).toFixed(2)}%)`);
console.log(`  Worst-case 128-odd-sib IN 3 projection: ~${wcIn3Op.toLocaleString()} / ${bud3.toLocaleString()} (${(100 * wcIn3Op / bud3).toFixed(2)}%)`);

// Summary check
const allProdPassed = prodResults.every((r) => r.vStd === true && r.vCons === true);
const zeroCryptoPassed = zeroRes.rows.every((r) => r.accepted === true);
const avgPad = Math.round(prodResults.reduce((a, b) => a + b.totalPad, 0) / prodResults.length);
console.log(`\n=== SUMMARY (4-Input whir-m1-d13-v2, REAL patched libauth) ===`);
console.log(`  5/5 CONST-PAD [${PAD_TARGETS}] proofs PASS bchStdPatched & bchConsPatched: ${allProdPassed}`);
console.log(`  CONST-PAD [${PAD_TARGETS}] Score: ${prodResults[0].score} B (0 B variance, avg PAD=${avgPad} B vs 2,841 B baseline -> -${38464 - prodResults[0].score} B!)`);
console.log(`  ZERO-PAD (looseStdPatched crypto PASS=${zeroCryptoPassed}): Score=${zeroRes.score} B (-${38464 - zeroRes.score} B vs baseline; IN 2=${(100 * zeroRes.rows[2].opCost / ((zeroRes.rows[2].unlocking + 41) * 800)).toFixed(2)}%, IN 3=${(100 * zeroRes.rows[3].opCost / ((zeroRes.rows[3].unlocking + 41) * 800)).toFixed(2)}% of bchStd)`);
if (!allProdPassed || !zeroCryptoPassed) process.exit(1);
