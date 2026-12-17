import fs from 'node:fs';
import {asm, pushPrefix} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {buildHeadDefs as buildHeadVM, HFN as HFN_VM} from '../minivm-v2/onchain/lib/head_ops.mjs';
import {
  P, u64le, u32le, encodeEF, fPow, sha256, TREE0_H,
  foldLeafBaseK6, evalAirCompactJS, evalShiftTJS, evalW0CompactJS,
} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evalMinivmAirJS, evalW0MinivmJS, PROG_BYTES_LEN} from '../minivm-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [
  3641507207672338212n,
  14608417632614513423n,
  15668533551871998608n,
  13199674436785279574n,
];
const VM = 'looseStdPatched';

// 1. Measure exact OP_DEFINE overhead of blob1 (M1 vs VM)
const m1Blob = Buffer.from(fs.readFileSync('/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/code/blob1.hex', 'utf8').trim(), 'hex');
const vmBlob = Buffer.from(fs.readFileSync('/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code/blob1.hex', 'utf8').trim(), 'hex');

// Strip the trailing dispatch (last 6 bytes: INPUTINDEX 2 MIN 60 ADD INVOKE) and push 1 instead!
function measureDefineCost(name, blob) {
  const withoutDispatch = Uint8Array.from([...blob.subarray(0, blob.length - 6), 0x51]); // replace dispatch with OP_1
  // Simulate R loading blob1, SHA256 check, -1 DEFINE, -1 INVOKE
  const h = sha256(withoutDispatch);
  const lock = asm('DUP', 'SHA256', h, 'EQUALVERIFY', -1, 'DEFINE', -1, 'INVOKE');
  const unl = asm(withoutDispatch);
  const r = evaluate(VM, lock, unl);
  // Also measure JUST OP_DEFINE without SHA256
  const lockNoSha = asm(-1, 'DEFINE', -1, 'INVOKE');
  const r2 = evaluate(VM, lockNoSha, unl);
  console.log(`${name.padEnd(16)} (${blob.length} B): R_sha+define+invoke = ${r.opCost.toLocaleString()} op (just define+invoke = ${r2.opCost.toLocaleString()} op, sha256 = ${(r.opCost - r2.opCost).toLocaleString()} op, pushed = ${r.pushed.toLocaleString()}, instr = ${r.instr})`);
  return r.opCost;
}
console.log('=== 1. Fixed Per-Input Startup Cost (paid 4x across IN 0..3!) ===');
const m1Base = measureDefineCost('whir-m1-d13-v2', m1Blob);
const vmBase = measureDefineCost('minivm-v2', vmBlob);

// 2. Measure exact op-cost of every kernel!
const coreDefs = buildCoreDefs();
const headM1 = buildHeadM1(T0_ROOT);
const headVM = buildHeadVM();
const defsM1 = Uint8Array.from([...coreDefs, ...headM1]);
const defsVM = Uint8Array.from([...coreDefs, ...headVM]);

const baseDefM1 = evaluate(VM, Uint8Array.from([...defsM1, 0x51]), new Uint8Array(0)).opCost;
const baseDefVM = evaluate(VM, Uint8Array.from([...defsVM, 0x51]), new Uint8Array(0)).opCost;

function bench(defs, baseCost, label, unlOps, bodyOps) {
  const lock = Uint8Array.from([...defs, ...asm(...bodyOps)]);
  const unl = asm(...unlOps);
  const r = evaluate(VM, lock, unl);
  if (!r.accepted) { console.log(`  [FAIL] ${label}: ${r.error}`); return 0; }
  const net = r.opCost - baseCost;
  console.log(`  ${label.padEnd(32)}: net=${net.toLocaleString().padStart(10)} op | instr=${String(r.instr).padStart(6)} | arith=${String(r.arith).padStart(7)} | pushed=${String(r.pushed).padStart(7)} | hash=${r.iters}`);
  return net;
}

const rngEF = (seed) => [
  (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(seed + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(seed + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];

console.log('\n=== 2. Core Kernels (Shared by M1 & MiniVM-v2) ===');
// MK_POW(5) + 1x POW5
const mkPowCost = bench(defsM1, baseDefM1, 'MK_POW(5)', [W25_INV, 5], [FN.MK_POW, 'INVOKE', '2DROP', '2DROP', 'DROP', 1]);
const mkAnd9Pow = bench(defsM1, baseDefM1, 'MK_POW(5) + 9x POW5', [W25_INV, 5], [
  FN.MK_POW, 'INVOKE',
  ...Array.from({length: 9}, (_, i) => [300000 + i * 1111, FN.POW5, 'INVOKE', 'DROP']).flat(),
  '2DROP', '2DROP', 'DROP', 1,
]);
console.log(`    -> 1x POW5 = ${Math.round((mkAnd9Pow - mkPowCost) / 9).toLocaleString()} op; 9x POW5 = ${(mkAnd9Pow - mkPowCost).toLocaleString()} op`);

// FOLD_T0_BASE_K6 (1 leaf)
const leaf = Buffer.concat(Array.from({length: 64}, (_, i) => u64le((BigInt(i + 7) * 999999999989n) % P)));
const alphas0 = Array.from({length: 6}, (_, i) => rngEF(100 + 10 * i));
const aBlob = Buffer.concat(alphas0.map(encodeEF));
const ybi = fPow(W25_INV, 314159);
const fold1 = bench(defsM1, baseDefM1, '1x FOLD_T0_BASE_K6', [aBlob, leaf, ybi], [
  'TOALTSTACK', 'TOALTSTACK',
  24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
  24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
  'BEGIN', 24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
  'FROMALTSTACK', 'FROMALTSTACK',
  FN.FOLD_T0_BASE_K6, 'INVOKE',
  'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
]);
console.log(`    -> 9x FOLD_T0_BASE_K6 ≈ ${(fold1 * 9).toLocaleString()} op | 8x ≈ ${(fold1 * 8).toLocaleString()} op`);

// PACK_FP + 1x FINAL_EVAL + 9x FINAL_EVAL
const fp3072 = Buffer.concat(Array.from({length: 128}, (_, i) => encodeEF(rngEF(500 + i))));
const packFpCost = bench(defsM1, baseDefM1, 'PACK_FP(3072B -> 128 pk)', [fp3072], [
  FN.PACK_FP, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
]);
const packAnd1Fe = bench(defsM1, baseDefM1, 'PACK_FP + 1x FINAL_EVAL', [fp3072, fPow(ybi, 64)], [
  'TOALTSTACK', FN.PACK_FP, 'INVOKE', 'FROMALTSTACK', FN.FINAL_EVAL, 'INVOKE',
  'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
]);
const fe1 = packAnd1Fe - packFpCost;
console.log(`    -> 1x FINAL_EVAL = ${fe1.toLocaleString()} op | 9x = ${(fe1 * 9).toLocaleString()} op | 8x = ${(fe1 * 8).toLocaleString()} op`);

// 9x leaf SHA256(528 B)
const leaf528 = Buffer.alloc(528, 0x42);
bench(defsM1, baseDefM1, '9x SHA256(528B leaf)', [Buffer.concat(Array(9).fill(leaf528))], [
  'BEGIN', 528, 'SPLIT', 'SWAP', 'SHA256', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP', 1,
]);

// EVAL_FINAL_MLE(3072B, 168B) on IN 0
const aFin168 = Buffer.concat(Array.from({length: 7}, (_, i) => encodeEF(rngEF(900 + i))));
bench(defsM1, baseDefM1, 'IN0: EVAL_FINAL_MLE(128)', [fp3072, aFin168], [
  FN.EVAL_FINAL_MLE, 'INVOKE', '2DROP', 'DROP', 1,
]);

// SC_DEG8 (7 rounds) on IN 0
const sc8Stream = Buffer.concat(Array.from({length: 7 * 8}, (_, i) => encodeEF(rngEF(1000 + i))));
bench(defsM1, baseDefM1, 'IN0: SC_DEG8(7 rounds)', [7, sc8Stream, Buffer.alloc(32, 1), 1n, 2n, 3n], [
  FN.SC_DEG8, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
]);

// SC_DEG2 (7 rounds, no pow) on IN 0
const sc2Stream = Buffer.concat(Array.from({length: 7 * 2}, (_, i) => encodeEF(rngEF(1200 + i))));
bench(defsM1, baseDefM1, 'IN0: SC_DEG2(7 rounds, 0 pow)', [0, 7, sc2Stream, Buffer.alloc(32, 1), 1n, 2n, 3n], [
  FN.SC_DEG2, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
]);

// EVAL_SHIFT_T on IN 0
const r168 = Buffer.concat(Array.from({length: 7}, (_, i) => encodeEF(rngEF(1400 + i))));
const rp168 = Buffer.concat(Array.from({length: 7}, (_, i) => encodeEF(rngEF(1500 + i))));
bench(defsM1, baseDefM1, 'IN0: M1 EVAL_SHIFT_T', [r168, rp168], [FN.EVAL_SHIFT_T, 'INVOKE', '2DROP', 'DROP', 1]);
bench(defsVM, baseDefVM, 'IN0: VM EVAL_SHIFT_T', [r168, rp168], [FN.EVAL_SHIFT_T, 'INVOKE', '2DROP', 'DROP', 1]);

// IN 1: EVAL_AIR & EVAL_W0 on M1 vs VM
console.log('\n=== 3. IN 1 (CODE) Breakdown: M1 vs MiniVM-v2 ===');
const col768 = Buffer.concat(Array.from({length: 32}, (_, i) => encodeEF(rngEF(2000 + i))));
const nxt288 = Buffer.concat(Array.from({length: 12}, (_, i) => encodeEF(rngEF(2100 + i))));
const nxt264 = Buffer.concat(Array.from({length: 11}, (_, i) => encodeEF(rngEF(2100 + i))));
const nf32 = Buffer.alloc(32, 7);
const alpha = rngEF(2200);
const z312 = Buffer.concat(Array.from({length: 13}, (_, i) => encodeEF(rngEF(2300 + i))));
const gm24 = encodeEF(rngEF(2400)), bt24 = encodeEF(rngEF(2401)), et24 = encodeEF(rngEF(2402));

bench(defsM1, baseDefM1, 'IN1: M1 EVAL_AIR (32 S-boxes)', [r168, col768, nxt288, nf32, ...alpha], [FN.EVAL_AIR, 'INVOKE', '2DROP', 'DROP', 1]);
bench(defsM1, baseDefM1, 'IN1: M1 EVAL_W0 (M0=13)', [z312, r168, rp168, gm24, bt24, et24], [FN.EVAL_W0, 'INVOKE', '2DROP', 'DROP', 1]);
bench(defsM1, baseDefM1, '  -> M1 EXPAND_EQ(6 -> 64 eqs)', [z312.subarray(144, 288)], [FN.EXPAND_EQ, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1]);

const prog320 = Buffer.alloc(320, 1);
const st32 = Buffer.alloc(32, 2);
bench(defsVM, baseDefVM, 'IN1: VM EVAL_AIR (62 constr)', [r168, col768, nxt264, prog320, st32, st32, ...alpha], [FN.EVAL_AIR, 'INVOKE', '2DROP', 'DROP', 1]);
bench(defsVM, baseDefVM, 'IN1: VM EVAL_W0 (M0=13)', [z312, r168, rp168, gm24, bt24, et24], [FN.EVAL_W0, 'INVOKE', '2DROP', 'DROP', 1]);
