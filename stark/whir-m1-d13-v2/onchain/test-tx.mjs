// End-to-end test for standalone whir-m1-d13-v2:
//   1. Core kernels (POW5, FOLD_T0_BASE_K6, EVAL_SHIFT_T, 32-S-box EVAL_AIR, EVAL_W0)
//   2. Full 4-input CONST-PAD [4800, 4352] transaction in patched @bitauth/libauth (bchStdPatched & bchConsPatched)
//   3. Mathematical worst-case all-odd-sibling stress test (142 sibs / 9q on IN 2, 128 sibs / 8q on IN 3)
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {asm, pushes} from './lib/asm.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from './lib/kernels.mjs';
import {buildHeadDefs} from './lib/head_ops.mjs';
import {
  P, u64le, u32le, encodeEF, fPow, sha256, TREE0_H,
  foldLeafBaseK6, evalAirCompactJS, evalShiftTJS, evalW0CompactJS,
} from './lib/js_ref.mjs';
import {buildProgram, buildSpendTx, PAD_TARGETS, N_INPUTS} from './tx.mjs';
import {evaluate, evaluateTx, verifyTx, hasPatchedLibauth} from './lib/vm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_SRC = path.resolve(__dirname, '../prover/src/main.rs');

const T0_ROOT = [
  3641507207672338212n,
  14608417632614513423n,
  15668533551871998608n,
  13199674436785279574n,
];

const vmLoose = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
const vmStd = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
const vmCons = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';

const coreDefs = buildCoreDefs();
const headDefs = buildHeadDefs(T0_ROOT);
const allDefs = Uint8Array.from([...coreDefs, ...headDefs]);
console.log(`whir-m1-d13-v2 raw defs: core=${coreDefs.length} B, head=${headDefs.length} B, total=${allDefs.length} B (patchedLibauth=${hasPatchedLibauth})`);

function runKernel(label, unlockOps, checkOps) {
  const lock = Uint8Array.from([...allDefs, ...asm(...checkOps)]);
  const unl = asm(...unlockOps);
  const r = evaluate(vmLoose, lock, unl);
  if (!r.accepted) {
    console.error(`[FAIL] ${label}:`, r);
    process.exit(1);
  }
  console.log(`  [PASS] ${label.padEnd(22)} opCost=${r.opCost.toLocaleString().padStart(10)} iters=${r.iters}`);
  return r;
}

const rngEF = (seed) => [
  (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(seed + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(seed + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];

// 1. POW5
{
  const idx = 524287;
  const exp = fPow(W25_INV, idx);
  runKernel('POW5(19-bit max)',
    [W25_INV, 5, idx],
    ['TOALTSTACK', FN.MK_POW, 'INVOKE', 'FROMALTSTACK', FN.POW5, 'INVOKE', exp, 'NUMEQUALVERIFY', '2DROP', '2DROP', 'DROP', 1],
  );
}

// 2. FOLD_T0_BASE_K6
{
  const leaf = Buffer.concat(Array.from({length: 64}, (_, i) => u64le((BigInt(i + 7) * 999999999989n) % P)));
  const alphas0 = Array.from({length: 6}, (_, i) => rngEF(100 + 10 * i));
  const aBlob = Buffer.concat(alphas0.map(encodeEF));
  const idx = 314159;
  const exp = foldLeafBaseK6(leaf, idx, alphas0);
  const ybi = fPow(W25_INV, idx);
  const expU = fPow(ybi, 64);
  const expB = encodeEF(exp);
  runKernel('FOLD_T0_BASE_K6',
    [aBlob, leaf, ybi],
    [
      'TOALTSTACK', 'TOALTSTACK',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
      'BEGIN', 24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
      FN.FOLD_T0_BASE_K6, 'INVOKE',
      expU, 'NUMEQUALVERIFY',
      FN.UNPK_SK, 'INVOKE', INV_64, FN.MULF, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY',
      '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 1,
    ],
  );
}

// 3. EVAL_SHIFT_T
{
  const x = Array.from({length: 7}, (_, i) => rngEF(200 + 7 * i));
  const y = Array.from({length: 7}, (_, i) => rngEF(300 + 7 * i));
  const expB = encodeEF(evalShiftTJS(x, y));
  runKernel('EVAL_SHIFT_T',
    [Buffer.concat(x.map(encodeEF)), Buffer.concat(y.map(encodeEF))],
    [FN.EVAL_SHIFT_T, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
  );
}

// 4. EVAL_AIR (109 constraints, 32 S-boxes)
{
  const r = Array.from({length: 7}, (_, i) => rngEF(400 + 7 * i));
  const col = Array.from({length: 32}, (_, i) => rngEF(500 + 7 * i));
  const next = Array.from({length: 12}, (_, i) => rngEF(800 + 7 * i));
  const nf = [11n, 22n, 33n, 44n];
  const alpha = rngEF(999);
  const expB = encodeEF(evalAirCompactJS(r, col, next, T0_ROOT, nf, alpha));
  runKernel('EVAL_AIR_3PH(32sb)',
    [
      Buffer.concat(r.map(encodeEF)),
      Buffer.concat(col.map(encodeEF)),
      Buffer.concat(next.map(encodeEF)),
      Buffer.concat(nf.map(u64le)),
      ...alpha,
    ],
    [FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
  );
}

// 5. EVAL_W0
{
  const z = Array.from({length: 13}, (_, i) => rngEF(1100 + 7 * i));
  const r = Array.from({length: 7}, (_, i) => rngEF(1200 + 7 * i));
  const rp = Array.from({length: 7}, (_, i) => rngEF(1300 + 7 * i));
  const gm = rngEF(1401), bt = rngEF(1402), et = rngEF(1403);
  const expB = encodeEF(evalW0CompactJS(z, r, rp, gm, bt, et));
  runKernel('EVAL_W0(M0=13)',
    [
      Buffer.concat(z.map(encodeEF)),
      Buffer.concat(r.map(encodeEF)),
      Buffer.concat(rp.map(encodeEF)),
      encodeEF(gm), encodeEF(bt), encodeEF(et),
    ],
    [FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
  );
}

// 6. Compile native prover if missing and verify full 4-input tx on public/00 & worst-case max odd sibs
const nativeBin = '/tmp/whir-m1-d13-v2-native';
if (!fs.existsSync(nativeBin)) {
  execFileSync('rustc', ['--edition', '2021', '-O', PROVER_SRC, '-o', nativeBin], {stdio: 'inherit'});
}

const pub00Stmt = JSON.parse(fs.readFileSync('/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/statements/private-spend/vectors/Z128+cap=5/00.json', 'utf8'));
const toOutputs = (stmt) => stmt.outputs.map((o) => ({
  valueSatoshis: BigInt(o.valueSatoshis),
  lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')),
  ...(o.token ? {token: {
    category: Uint8Array.from(Buffer.from(o.token.category, 'hex')),
    amount: BigInt(o.token.amount ?? 0),
    ...((o.token.capability || o.token.commitment !== undefined) ? {nft: {
      capability: o.token.capability ?? 'none',
      commitment: Uint8Array.from(Buffer.from(o.token.commitment ?? '', 'hex')),
    }} : {}),
  }} : {}),
}));

const cfg = {foldPow: 8, queryPow: 8};
const prog = buildProgram(T0_ROOT, cfg);
console.log(`\nProgram compiled (4-input PAD=${JSON.stringify(PAD_TARGETS)}): R=${prog.locking.length} B, blob1=${prog.codeBlob.length} B (raw ${prog.rawCodeLen} B, ${prog.compactStats?.outlinesAdded ?? 0} outlines)`);

execFileSync(nativeBin, [
  'prove', '--tree', '0', '--note', '318',
  '--ctx', '4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a',
  '--zk-seed', '146965675547963', '--pow', '8', '--out', '/tmp/test-v2-00.bin', '--json', '/tmp/test-v2-00.json',
], {stdio: 'pipe'});
const vec = JSON.parse(fs.readFileSync('/tmp/test-v2-00.json', 'utf8'));
const proofBytes = fs.readFileSync('/tmp/test-v2-00.bin');
const pubIn = {root: vec.root.map(BigInt), nf: vec.nf.map(BigInt), ctx: vec.ctxLanes.map(BigInt)};
const tx = buildSpendTx(prog, proofBytes, pubIn, toOutputs(pub00Stmt), cfg);
const rows = evaluateTx(tx, vmStd);
const vStd = verifyTx(vmStd, tx);
const vCons = verifyTx(vmCons, tx);
const fundBytes = N_INPUTS * (9 + prog.locking.length);
for (const r of rows) {
  console.log(`  IN ${r.input}: ${r.accepted ? 'PASS' : 'FAIL'} | unl=${String(r.unlocking).padStart(5)} B | opCost=${r.opCost.toLocaleString().padStart(10)} (${String(r.opPct).padStart(5)}%) | iters=${String(r.iters).padStart(4)}/${r.hashBudget} (${String(r.hashPct).padStart(5)}%)`);
}
console.log(`  Whole-tx: ${vmStd}=${vStd} | ${vmCons}=${vCons} | score(public/00)=${tx.txBytes + fundBytes} B`);
if (vStd !== true || vCons !== true) process.exit(1);

// 7. Worst-case 142-odd-sib (9q) and 128-odd-sib (8q) stress test
function stressWorstCase(qCount, expectedMaxSibs) {
  const step = 1 << 16;
  const indices = qCount === 9
    ? [1, step + 1, 2 * step + 1, 3 * step + 1, 4 * step + 1, 5 * step + 1, 6 * step + 1, 7 * step + 1, 7 * step + 32768 + 1]
    : Array.from({length: 8}, (_, k) => k * step + 1);
  const dummyLeaves = indices.map((idx, i) => {
    const raw = new Uint8Array(528);
    raw[0] = i + 1; raw[527] = idx & 0xff;
    return {idx, raw, hash: sha256(raw)};
  });
  const subSibs = [];
  const stack = [];
  let root = null;
  for (let k = 0; k < dummyLeaves.length; k++) {
    let idx = dummyLeaves[k].idx;
    let h = dummyLeaves[k].hash;
    const stopLvl = k + 1 < dummyLeaves.length ? 31 - Math.clz32((idx ^ dummyLeaves[k + 1].idx) >>> 0) : TREE0_H;
    let lvl = 0;
    while (lvl < stopLvl) {
      const savedLvl = stack.length > 0 ? stack[stack.length - 1].lvl : TREE0_H + 1;
      const target = Math.min(stopLvl, savedLvl);
      while (lvl < target) {
        const sib = sha256(Uint8Array.of(k, lvl, 0xaa));
        subSibs.push(sib);
        h = (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h);
        idx >>= 1; lvl++;
      }
      if (lvl === savedLvl) {
        h = sha256(stack.pop().hash, h);
        idx >>= 1; lvl++;
      }
    }
    if (k + 1 < dummyLeaves.length) stack.push({lvl: stopLvl, hash: h});
    else root = h;
  }
  if (subSibs.length !== expectedMaxSibs) throw new Error(`Expected ${expectedMaxSibs} sibs, got ${subSibs.length}`);
  const layer = Buffer.concat(dummyLeaves.map((l) => Buffer.concat([u32le(l.idx), l.hash])));
  const sibsBlob = Buffer.concat(subSibs);
  const lock = Uint8Array.from([...allDefs, ...asm(FN.MERKLE_PRUNED, 'INVOKE', 1)]);
  const unl = asm(root, TREE0_H, layer, sibsBlob);
  const r = evaluate(vmLoose, lock, unl);
  if (!r.accepted) { console.error(`FAIL worst-case ${qCount}q:`, r); process.exit(1); }
  console.log(`  [PASS] Worst-case ${qCount}q: ${subSibs.length} odd sibs (${sibsBlob.length} B) | pad=${PAD_TARGETS[qCount === 9 ? 0 : 1] - sibsBlob.length} B (>=256 B!) | MERKLE_PRUNED opCost=${r.opCost.toLocaleString()} iters=${r.iters}`);
}
stressWorstCase(9, 142);
stressWorstCase(8, 128);
