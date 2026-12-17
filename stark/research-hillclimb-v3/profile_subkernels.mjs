import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, W25_INV} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, u64le, encodeEF, fPow} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [3641507207672338212n, 14608417632614513423n, 15668533551871998608n, 13199674436785279574n];
const VM = 'looseStdPatched';
const defs = Uint8Array.from([...buildCoreDefs(), ...buildHeadM1(T0_ROOT)]);
const base = evaluate(VM, Uint8Array.from([...defs, 0x51]), new Uint8Array(0)).opCost;

function bench(label, unlOps, bodyOps) {
  const r = evaluate(VM, Uint8Array.from([...defs, ...asm(...bodyOps)]), asm(...unlOps));
  if (!r.accepted) { console.log(`[FAIL] ${label}: ${r.error}`); return 0; }
  const net = r.opCost - base;
  console.log(`  ${label.padEnd(36)}: ${net.toLocaleString().padStart(10)} op | instr=${String(r.instr).padStart(5)} | arith=${String(r.arith).padStart(7)} | pushed=${String(r.pushed).padStart(7)}`);
  return net;
}

const rngEF = (s) => [
  (BigInt(s) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(s + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(s + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];
const pk = (e) => e[0] + (e[1] << 136n) + (e[2] << 272n);

console.log('=== Fine-Grained Sub-Kernel Costs (looseStdPatched) ===');
// 1. QUAD_STEP (1x vs 16x -> 144x on IN 2)
const q32 = Buffer.concat(Array.from({length: 4}, (_, i) => u64le((BigInt(i + 1) * 123456789n) % P)));
const qs1 = bench('1x QUAD_STEP', [pk(rngEF(1)), pk(rngEF(2)), pk(rngEF(3)), 45n, 90n, 135n, q32], [FN.QUAD_STEP, 'INVOKE', '2DROP', '2DROP', 1]);
console.log(`    -> 16x QUAD_STEP = ${(qs1*16).toLocaleString()} op/leaf | 144x (IN 2) = ${(qs1*144).toLocaleString()} op!`);

// 2. PAIRK (1x vs 15x -> 135x on IN 2)
const rCols = rngEF(10);
const pk1 = bench('1x PAIRK', [pk(rngEF(11)), pk(rngEF(12)), pk(rngEF(13)), 123456789012345n, pk(rngEF(14)), pk(rngEF(15))], [FN.PAIRK, 'INVOKE', '2DROP', '2DROP', 1]);
console.log(`    -> 15x PAIRK     = ${(pk1*15).toLocaleString()} op/leaf | 135x (IN 2) = ${(pk1*135).toLocaleString()} op!`);

// 3. MULE vs MULE_PK vs MUL_COL17_PK vs CANON17 vs SBOX7_PK vs MI_PK_FAST vs MI_PK_CANON
bench('1x MULE (unpacked)', [...rngEF(20), ...rngEF(21)], [FN.MULE, 'INVOKE', '2DROP', 'DROP', 1]);
bench('1x MULE_PK (packed)', [pk(rngEF(20)), pk(rngEF(21))], [FN.MULE_PK, 'INVOKE', 'DROP', 1]);
bench('1x MUL_COL17_PK', [pk(rngEF(11)), pk(rngEF(12)), pk(rngEF(13)), pk(rngEF(20))], [FN.MUL_COL17_PK, 'INVOKE', 'DROP', 1]);
bench('1x CANON17', [pk(rngEF(20)) * 5n], [FN.CANON17, 'INVOKE', 'DROP', 1]);
const sb1 = bench('1x SBOX7_PK', [pk(rngEF(20))], [HFN_M1.SBOX7_PK, 'INVOKE', 'DROP', 1]);
console.log(`    -> 32x SBOX7_PK  = ${(sb1*32).toLocaleString()} op (in M1 EVAL_AIR!)`);
const miF = bench('1x MI_PK_FAST', Array.from({length: 8}, (_, i) => pk(rngEF(30 + i))), [HFN_M1.MI_PK_FAST, 'INVOKE', '2DROP', '2DROP', '2DROP', '2DROP', 1]);
const miC = bench('1x MI_PK_CANON', Array.from({length: 8}, (_, i) => pk(rngEF(30 + i))), [HFN_M1.MI_PK_CANON, 'INVOKE', '2DROP', '2DROP', '2DROP', '2DROP', 1]);
console.log(`    -> 11x (MI_FAST + MI_CANON) = ${((miF + miC) * 11).toLocaleString()} op (in M1 EVAL_AIR Phase 1!)`);
const hor8 = bench('1x HORNER_PK(8)', [...Array.from({length: 8}, (_, i) => pk(rngEF(40 + i))), 8n, pk(rngEF(11)), pk(rngEF(12)), pk(rngEF(13))], [HFN_M1.HORNER_PK, 'INVOKE', '2DROP', 'DROP', 1]);
const me1 = bench('1x ME_PK', Array.from({length: 8}, (_, i) => pk(rngEF(40 + i))), [HFN_M1.ME_PK, 'INVOKE', '2DROP', '2DROP', '2DROP', '2DROP', 1]);
bench('1x EXPAND_EQ(3 -> 8 eqs)', [Buffer.concat(Array.from({length: 3}, (_, i) => encodeEF(rngEF(60 + i))))], [FN.EXPAND_EQ, 'INVOKE', '2DROP', '2DROP', '2DROP', '2DROP', 1]);
bench('1x EXPAND_EQ(6 -> 64 eqs)', [Buffer.concat(Array.from({length: 6}, (_, i) => encodeEF(rngEF(60 + i))))], [FN.EXPAND_EQ, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1]);
