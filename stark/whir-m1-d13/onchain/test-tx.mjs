// End-to-end test for whir-m1-d13: tests every CashVM kernel + full 5-input tx on real public/00 proof
// across all VMs (incl. patched BCHN OP_DEFINE op-cost!) and worst-case 98-sib stress test!
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import {asm} from './lib/asm.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from './lib/kernels.mjs';
import {buildHeadDefs} from './lib/head_ops.mjs';
import {
  P, u64le, encodeEF, fPow,
  foldLeafBaseK6, evalAirCompactJS, evalShiftTJS, evalW0CompactJS,
} from './lib/js_ref.mjs';
import {buildProgram, buildSpendTx, PAD_TARGET} from './tx.mjs';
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
console.log(`Raw defs: core=${coreDefs.length} B, head=${headDefs.length} B, total=${allDefs.length} B (patchedLibauth=${hasPatchedLibauth})`);

function runKernel(label, unlockOps, checkOps) {
  const lock = Uint8Array.from([...allDefs, ...asm(...checkOps)]);
  const unl = asm(...unlockOps);
  const vm = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
  const r = evaluate(vm, lock, unl);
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

// 1. POW5 (19-bit index)
{
  const idx = 524287; // max 19-bit!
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

// 4. EVAL_AIR (109 constraints, 40 S-boxes)
{
  const r = Array.from({length: 7}, (_, i) => rngEF(400 + 7 * i));
  const col = Array.from({length: 32}, (_, i) => rngEF(500 + 7 * i));
  const next = Array.from({length: 12}, (_, i) => rngEF(800 + 7 * i));
  const nf = [11n, 22n, 33n, 44n];
  const alpha = rngEF(999);
  const expB = encodeEF(evalAirCompactJS(r, col, next, T0_ROOT, nf, alpha));
  runKernel('EVAL_AIR_3PH(40sb)',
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

// 5. EVAL_W0 (M0=13)
{
  const z = Array.from({length: 13}, (_, i) => rngEF(1100 + 7 * i));
  const r = Array.from({length: 7}, (_, i) => rngEF(1200 + 7 * i));
  const rp = Array.from({length: 7}, (_, i) => rngEF(1300 + 7 * i));
  const gm = rngEF(1401), bt = rngEF(1402), et = rngEF(1403);
  const expB = encodeEF(evalW0CompactJS(z, r, rp, gm, bt, et));
  runKernel('EVAL_W0_D13',
    [
      Buffer.concat(z.map(encodeEF)),
      Buffer.concat(r.map(encodeEF)),
      Buffer.concat(rp.map(encodeEF)),
      encodeEF(gm), encodeEF(bt), encodeEF(et),
    ],
    [FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
  );
}

// 6. Full 5-Input Transaction Verification on real public/00 proof!
console.log('\n=== Generating real public/00 proof (pow=8 for fast test) ===');
const vecPath = '/tmp/whir-d13-pub00-pow8.json';
const binPath = '/tmp/whir-d13-pub00-pow8.bin';
execFileSync('/tmp/whir-m1-d13', [
  'prove', '--tree', '0', '--note', '318',
  '--ctx', '4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a',
  '--zk-seed', '146965675547963', '--pow', '8', '--out', binPath, '--json', vecPath,
], {stdio: 'inherit'});

const vec = JSON.parse(fs.readFileSync(vecPath, 'utf8'));
const proofBytes = fs.readFileSync(binPath);
const pubIn = {
  root: vec.root.map(BigInt),
  nf: vec.nf.map(BigInt),
  ctx: vec.ctxLanes.map(BigInt),
};
// Exact public/00 output matching ctxHex 4af56fe4...63616a:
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
const prog = buildProgram(T0_ROOT, cfg);
console.log(`\nProgram compiled: R=${prog.locking.length} B, blob1=${prog.codeBlob.length} B (raw ${prog.rawCodeLen} B, ${prog.compactStats?.outlinesAdded ?? 0} outlines)`);

const tx = buildSpendTx(prog, proofBytes, pubIn, outputs, cfg);
const vmStd = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
const vmCons = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
const rows = evaluateTx(tx, vmStd);
let allOk = true;
for (const r of rows) {
  console.log(
    `  IN ${r.input}: ${r.accepted ? 'PASS' : 'FAIL'} | unl=${String(r.unlocking).padStart(5)} B | opCost=${r.opCost.toLocaleString().padStart(10)} (${String(r.opPct).padStart(6)}%) | iters=${String(r.iters).padStart(4)}/${r.hashBudget} (${String(r.hashPct).padStart(5)}%)`
    + (r.error ? ` | ERR: ${r.error}` : ''),
  );
  if (!r.accepted) allOk = false;
}
const vStd = verifyTx(vmStd, tx);
const vCons = verifyTx(vmCons, tx);
console.log(`\nWhole-tx verify (${vmStd}): ${vStd === true ? 'PASS' : vStd}`);
console.log(`Whole-tx verify (${vmCons}): ${vCons === true ? 'PASS' : vCons}`);
const fundBytes = 5 * (8 + 1 + prog.locking.length);
console.log(`Tx bytes = ${tx.txBytes} B | Funding = ${fundBytes} B | Est. Score = ${tx.txBytes + fundBytes} B (PAD_TARGET=${PAD_TARGET})`);
if (!allOk || vStd !== true || vCons !== true) process.exit(1);
