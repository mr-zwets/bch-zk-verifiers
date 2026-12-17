import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, u64le, encodeEF, rcPhaseTable} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [3641507207672338212n, 14608417632614513423n, 15668533551871998608n, 13199674436785279574n];
const VM = 'looseStdPatched';
const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const defs = Uint8Array.from([...buildCoreDefs(), ...buildHeadM1(T0_ROOT)]);
const base = evaluate(VM, Uint8Array.from([...defs, 0x51]), new Uint8Array(0)).opCost;

const rngEF = (s) => [
  (BigInt(s) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(s + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(s + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];
const pk = (e) => e[0] + (e[1] << 136n) + (e[2] << 272n);

function bench(label, unlOps, bodyOps) {
  const r = evaluate(VM, Uint8Array.from([...defs, ...asm(...bodyOps)]), asm(...unlOps));
  if (!r.accepted) { console.log(`[FAIL] ${label}: ${r.error}`); return 0; }
  const net = r.opCost - base;
  console.log(`  ${label.padEnd(38)}: ${net.toLocaleString().padStart(10)} op | instr=${String(r.instr).padStart(6)} | arith=${String(r.arith).padStart(7)} | pushed=${String(r.pushed).padStart(7)}`);
  return net;
}

const col768 = Buffer.concat(Array.from({length: 32}, (_, i) => encodeEF(rngEF(2000 + i))));
const alpha = rngEF(2200);
const RCT = rcPhaseTable();
const RC_PHASE_BLOB = Uint8Array.from(Buffer.concat(
  Array.from({length: 32}, (_, c) => Buffer.concat([u64le(RCT[0][c]), u64le(RCT[1][c]), u64le(RCT[2][c])]))
));
const pk24To17 = [8, 'SPLIT', 8, 'SPLIT', B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM'];
const pk17To24 = [51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT', 8, 'SPLIT', 'DROP', 'TOALTSTACK', 8, 'SPLIT', 'DROP', 'TOALTSTACK', 8, 'SPLIT', 'DROP', 'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT'];
const s0 = pk(rngEF(1)), s1 = pk(rngEF(2)), s2 = pk(rngEF(3));

console.log('=== Dissecting M1 EVAL_AIR (4,426,184 op total) ===');
// Stack in Step 3: [s0(5), s1(4), s2(3), yb(2), col_rem(1), rc_rem(0)]
// Inside loop: 24 SPLIT TOALT -> [s0(5), s1(4), s2(3), yb(2), col_rem(1), rc24(0)]
// 8 SPLIT 8 SPLIT -> [s0(7), s1(6), s2(5), yb(4), col_rem(3), r0(2), r1(1), r2(0)]
// B0 CAT BIN2NUM 5 PICK MUL -> picks s2(5)!
// SWAP B0 CAT BIN2NUM 6 PICK MUL ADD -> picks s1(6)!
// SWAP B0 CAT BIN2NUM 6 PICK MUL ADD -> wait: s0 is at 5! (after ADD, [s0(5), s1(4), s2(3), yb(2), col_rem(1), r0(1), acc(0)] -> SWAP -> [s0(6), ..., r0(0)] -> 6 PICK -> s0!)
const step3 = bench('Step 3: FULL 32 S-box loop (yb 768B)', [s0, s1, s2, col768], [
  new Uint8Array(0), 'SWAP', RC_PHASE_BLOB,
  'BEGIN',
    24, 'SPLIT', 'TOALTSTACK',
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 5, 'PICK', 'MUL',
    'SWAP', B0, 'CAT', 'BIN2NUM', 6, 'PICK', 'MUL', 'ADD',
    'SWAP', B0, 'CAT', 'BIN2NUM', 6, 'PICK', 'MUL', 'ADD',
    'SWAP', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
    'ADD', FN.CANON17, 'INVOKE',
    HFN_M1.SBOX7_PK, 'INVOKE',
    ...pk17To24, 'CAT',
    'FROMALTSTACK', 'FROMALTSTACK',
    'SIZE', 'NOT',
  'UNTIL', '2DROP', '2DROP', '2DROP', 1,
]);

// Step 3b without pk17To24 + CAT (stack: [s0(4), s1(3), s2(2), col_rem(1), rc_rem(0)])
const step3b = bench('Step 3b: 32 S-box loop (no pk17To24)', [s0, s1, s2, col768], [
  RC_PHASE_BLOB,
  'BEGIN',
    24, 'SPLIT', 'TOALTSTACK',
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 4, 'PICK', 'MUL',
    'SWAP', B0, 'CAT', 'BIN2NUM', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', B0, 'CAT', 'BIN2NUM', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
    'ADD', FN.CANON17, 'INVOKE',
    HFN_M1.SBOX7_PK, 'INVOKE', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
    'SIZE', 'NOT',
  'UNTIL', '2DROP', '2DROP', 'DROP', 1,
]);
console.log(`    -> pk17To24 + CAT(768B) overhead = ${(step3 - step3b).toLocaleString()} op!`);

// Step 7: Phase 1 (11 pairs of MI_FAST + MI_CANON)
// Stack: [A0(13), A1(12), A2(11), st7(10)..st0(3), p1_acc(2), c_rem(1), y_rem(0)]
// In miStep:
//   24 SPLIT TOALT pk24To17 TOALT -> [A0(12),A1(11),A2(10), st7(9)..st0(2), p1_acc(1), c_rem(0)]
//   24 SPLIT TOALT pk24To17 -> [A0(12),A1(11),A2(10), st7(9)..st0(2), p1_acc(1), c_r(0)]
//   2 PICK SUB P_PK ADD -> [A0(12),A1(11),A2(10), st7(9)..st0(2), p1_acc(1), diff(0)]
//   12 PICK 12 PICK 12 PICK -> [..., diff(3), A0(2), A1(1), A2(0)] -> wait: A0 is at 12, +1 push -> A1 is at 12, +2 push -> A2 is at 12!
//   Wait: 4 ROLL pulls p1_acc (was at 1, now at 4!) -> MUL_COL17_PK(A0,A1,A2,p1_acc) -> ADD(diff)!
const miStep = (miFn, diffBiasMul) => [
  24, 'SPLIT', 'TOALTSTACK', ...pk24To17, 'TOALTSTACK',
  24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
  2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', ...(diffBiasMul > 1 ? [diffBiasMul, 'MUL'] : []), 'ADD',
  12, 'PICK', 12, 'PICK', 12, 'PICK', 4, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 'ADD',
  'TOALTSTACK', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
  miFn, 'INVOKE',
  'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'FROMALTSTACK',
];
const p1Loop = bench('Step 7: Phase 1 (11x 2-rd MI loop)', [...alpha, ...Array.from({length: 8}, (_, i) => pk(rngEF(30+i))), 0n, col768.subarray(192, 720), col768.subarray(192, 720)], [
  11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.COLSK, 'INVOKE',
  11, 'ROLL', 11, 'ROLL', 11, 'ROLL', 11, 'ROLL', 11, 'ROLL', 11, 'ROLL', 11, 'ROLL', 11, 'ROLL',
  11, 'ROLL', 11, 'ROLL', 11, 'ROLL',
  'BEGIN',
    ...miStep(HFN_M1.MI_PK_FAST, 1),
    ...miStep(HFN_M1.MI_PK_CANON, 12),
    'SIZE', 'NOT',
  'UNTIL',
  'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
]);
console.log(`    -> Step 3 (${step3.toLocaleString()}) + Step 7 (${p1Loop.toLocaleString()}) + 7 Horners (655,302) = ${(step3 + p1Loop + 655302).toLocaleString()} op (of 4,426,184 op total)`);
