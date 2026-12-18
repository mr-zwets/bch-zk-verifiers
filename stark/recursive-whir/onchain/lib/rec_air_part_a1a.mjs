// Ultra-Compact CashVM (BCH-2026) Outer Recursive AIR — Part A1a (`79` constraints):
//   - 46 original T0_START / T1_START_0 / T1_START_1 + `cur[28]` constraints
//   - 33 Stride-4 `ROW_SUM_W0` constraints (reuses Q4, idxRecomp, tabU18 MUX4, d2[0..6]!)
//   - ZERO APPLY_ME/APPLY_ME_INV, ZERO foldT0/foldT1, ZERO EXPAND_EQ4_PK on r0..r7!
//   - Only unpacks cur[0..28] (29 EFs) and nxt[0..7, 14..16, 25..27] (14 EFs)!
// Stack in:  [r_zc(312B), col(1536B), next(768B), innerChal(2808B), alphaAir(24B)]
// Stack out: [partA1a_24B]
// 100% bit-exact with `prover/src/outer_air.rs::eval_part_a1a` and `rec_air_ref.mjs`!
import {asm} from './asm.mjs';
import {fMod, fAdd, fSub, fMul, fInv, u64le, twoAdicGen} from './js_ref.mjs';
import {FN} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS, StackBuilder} from './rec_air_kernels.mjs';
import {BLK_T01_COUNT, BLK_T00_COUNT, Q0_IN, Q1_IN} from './rec_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];
const INV_6 = fInv(6n);

function buildMux4MonoBlob(gen) {
  const chunks = [];
  let g = gen;
  for (let k = 0; k < 9; k++) {
    const g2 = fMul(g, g), g3 = fMul(g2, g);
    const v = [1n, g, g2, g3];
    // c0 is ALWAYS 1 (= v[0]), so omit c0 (saves 216 B across 3 tables)!
    const c1 = fMul(fMod(fAdd(fSub(fAdd(fSub(0n, fMul(v[0], 11n)), fMul(v[1], 18n)), fMul(v[2], 9n)), fMul(v[3], 2n))), INV_6);
    const c2 = fMul(fMod(fSub(fAdd(fSub(fMul(v[0], 6n), fMul(v[1], 15n)), fMul(v[2], 12n)), fMul(v[3], 3n))), INV_6);
    const c3 = fMul(fMod(fAdd(fSub(fAdd(fSub(0n, v[0]), fMul(v[1], 3n)), fMul(v[2], 3n)), v[3])), INV_6);
    chunks.push(u64le(c1), u64le(c2), u64le(c3));
    g = fMul(g2, g2);
  }
  return Uint8Array.from(Buffer.concat(chunks));
}

const LOCAL_MUX4        = 91;
const LOCAL_SW_SLICE    = 92;
const LOCAL_MUX_STEP    = 93;
const LOCAL_DIFF_HORNER = 100;
const A1A_LOCAL_IDS     = [91, 92, 93, 100];

export function buildRecAirPartA1a({compact = true, reservedIds = new Set()} = {}) {
  const defs = [];
  const def = (id, body) => defs.push(asm(body, id, 'DEFINE'));

  // 91. LOCAL_MUX4: [d, d2, d3, c24B] -> [1 + c1*d + c2*d2 + c3*d3]
  def(LOCAL_MUX4, asm(
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 3, 'ROLL', 'MUL', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 2, 'ROLL', 'MUL', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'MUL', '1ADD',
    'FROMALTSTACK', 'ADD', 'FROMALTSTACK', 'ADD',
    FN.CANON17, 'INVOKE',
  ));

  // 92. LOCAL_SW_SLICE:
  //   In:  [cur0..7 (8), z0..7 (8), c8, c11, c14, c17, sSw1, sSw2, sSw12] (23 items)
  //   Out: [m0, m1, m2] (3 canonical pk17!)
  {
    const sl = new StackBuilder([
      'u0', 'u1', 'u2', 'u3', 'u4', 'u5', 'u6', 'u7',
      'z0', 'z1', 'z2', 'z3', 'z4', 'z5', 'z6', 'z7',
      'c8', 'c11', 'c14', 'c17', 's1', 's2', 's12',
    ]);
    const eqPair = (i, j, out) => {
      sl.roll(`u${i}`); sl.roll(`z${i}`); sl.op(2, null, AFN.EQ1_PK, 'INVOKE');
      sl.roll(`u${j}`); sl.roll(`z${j}`); sl.op(2, null, AFN.EQ1_PK, 'INVOKE');
      sl.op(2, out, FN.MULE_PK, 'INVOKE');
    };
    eqPair(0, 1, 'p01');
    eqPair(2, 3, 'p23');
    eqPair(4, 5, 'p45');
    eqPair(6, 7, 'p67');
    // m0 = s12*c8 - s1*p01 - s2*p45
    sl.pick('s12'); sl.pick('c8'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.pick('s1'); sl.roll('p01'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.pick('s2'); sl.roll('p45'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.op(2, null, 'ADD');
    sl.op(2, 'm0', 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    // m1 = s12*c11 - s1*p23 - s2*p67
    sl.roll('s12'); sl.pick('c11'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.pick('s1'); sl.roll('p23'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.pick('s2'); sl.roll('p67'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.op(2, null, 'ADD');
    sl.op(2, 'm1', 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    // c8c11 = c8 * c11; m2 = s1*(c14 - c8c11) + s2*(c17 - c14*c8c11) (raw SUB -> saves 6 CANON17!)
    sl.roll('c8'); sl.roll('c11'); sl.op(2, 'c811', FN.MULE_PK, 'INVOKE');
    sl.pick('c14'); sl.pick('c811'); sl.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
    sl.roll('s1'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.roll('c17'); sl.roll('c14'); sl.roll('c811'); sl.op(2, null, FN.MULE_PK, 'INVOKE');
    sl.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
    sl.roll('s2'); sl.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sl.op(2, 'm2', 'ADD', FN.CANON17, 'INVOKE');
    if (sl.frame.length !== 3) throw new Error(`LOCAL_SW_SLICE leak: ${sl.frame}`);
    def(LOCAL_SW_SLICE, asm(...sl.finish()));
  }

  // 93. LOCAL_MUX_STEP:
  //   In:  [sSt01, sT00, sU18, sT10, A0, A1, A2, acc, prevY0, prevU18, prevY1,
  //         d, d2, d3, curMid, curY1, cY0_24, cU18_24, cY1_24] (19 items)
  //   Out: [sSt01, sT00, sU18, sT10, A0, A1, A2, acc', curMid, curMid, curY1] (11 items)
  {
    const ms = new StackBuilder([
      'sSt01', 'sT00', 'sU18', 'sT10', 'A0', 'A1', 'A2', 'acc',
      'prevY0', 'prevU18', 'prevY1',
      'd', 'd2', 'd3', 'curMid', 'curY1', 'cY0', 'cU18', 'cY1',
    ]);
    const hpush = () => {
      ms.roll('acc'); ms.pick('A0'); ms.pick('A1'); ms.pick('A2');
      ms.op(4, 'acc', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE');
      ms.op(2, 'acc', 'ADD');
    };
    // Push 1: sSt01*curMid - (muxY0*prevY0*sT00 + muxU18*prevU18*sU18)
    ms.pick('sSt01'); ms.pick('curMid'); ms.op(2, null, AFN.MULE_RAW, 'INVOKE');
    ms.pick('d'); ms.pick('d2'); ms.pick('d3'); ms.roll('cY0'); ms.op(4, null, LOCAL_MUX4, 'INVOKE');
    ms.roll('prevY0'); ms.op(2, null, FN.MULE_PK, 'INVOKE'); ms.pick('sT00'); ms.op(2, null, AFN.MULE_RAW, 'INVOKE');
    ms.pick('d'); ms.pick('d2'); ms.pick('d3'); ms.roll('cU18'); ms.op(4, null, LOCAL_MUX4, 'INVOKE');
    ms.roll('prevU18'); ms.op(2, null, FN.MULE_PK, 'INVOKE'); ms.pick('sU18'); ms.op(2, null, AFN.MULE_RAW, 'INVOKE');
    ms.op(2, null, 'ADD');
    ms.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
    hpush();
    // Push 2: sT10 * (curY1 - muxY1*prevY1) (raw SUB -> saves 8 CANON17!)
    ms.roll('d'); ms.roll('d2'); ms.roll('d3'); ms.roll('cY1'); ms.op(4, null, LOCAL_MUX4, 'INVOKE');
    ms.roll('prevY1'); ms.op(2, null, FN.MULE_PK, 'INVOKE');
    ms.pick('curY1'); ms.op(2, null, 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD');
    ms.pick('sT10'); ms.op(2, null, AFN.MULE_RAW, 'INVOKE');
    hpush();
    // Arrange output: [sSt01, sT00, sU18, sT10, A0, A1, A2, acc, curMid, curMid, curY1]
    ms.roll('acc'); ms.pick('curMid'); ms.roll('curMid'); ms.roll('curY1');
    if (ms.frame.length !== 11) throw new Error(`LOCAL_MUX_STEP leak: ${ms.frame}`);
    def(LOCAL_MUX_STEP, asm(...ms.finish()));
  }

  // 100. LOCAL_DIFF_HORNER: [a_{n-1}, b_{n-1}, ..., a_0, b_0, A0, A1, A2, cnt] -> [canon(sum (a_i - b_i)*alpha^{n-1-i})]
  def(LOCAL_DIFF_HORNER, asm(
    0, 'SWAP',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'ADD',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
  ));

  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'ichal', 'al']);
  const mul = (out = null) => sb.op(2, out, FN.MULE_PK, 'INVOKE');
  const mulR = (out = null) => sb.op(2, out, AFN.MULE_RAW, 'INVOKE');
  const add = (out = null) => sb.op(2, out, HFN.ADD_PK, 'INVOKE');
  const addR = (out = null) => sb.op(2, out, 'ADD');
  const canon = (out = null) => sb.op(1, out, FN.CANON17, 'INVOKE');
  const sub = (out = null) => sb.op(2, out, HFN.SUB_PK, 'INVOKE');
  const sq = (out = null) => sb.op(1, out, 'DUP', FN.MULE_PK, 'INVOKE');
  const om = (out = null) => sb.op(1, out, HFN.ONE_M_PK, 'INVOKE');

  // ========================================================================= 1. Direct eq8 + Stride-4 ROW_SUM_W0 selectors from r0..r7!
  sb.roll('rzc'); sb.op(1, ['r07', 'r812'], 192, 'SPLIT');
  sb.roll('r07'); sb.op(1, Array.from({length: 8}, (_, i) => `r${i}`), HFN.UNP_FWD_PK, 'INVOKE');
  for (let i = 0; i < 8; i++) { sb.pick(`r${i}`); om(`m${i}`); }

  // q2lo[0..3] = eq2(r0, r1); q2hi[0..3] = eq2(r2, r3)
  sb.pick('r0'); sb.pick('r1'); mul('ql3');
  sb.pick('r0'); sb.pick('ql3'); sub('ql1');
  sb.pick('r1'); sb.pick('ql3'); sub('ql2');
  sb.pick('m0'); sb.pick('ql2'); sub('ql0');

  sb.pick('r2'); sb.pick('r3'); mul('qh3');
  sb.pick('r2'); sb.pick('qh3'); sub('qh1');
  sb.pick('r3'); sb.pick('qh3'); sub('qh2');
  sb.pick('m2'); sb.pick('qh2'); sub('qh0');

  // eh[6..11] for ROW_SUM_W0 (only 6 MULE_PKs!)
  sb.pick('m7'); sb.pick('r6'); mul(); sb.pick('r5'); mul('eh67');
  sb.pick('eh67'); sb.pick('m4'); mul('eh6');
  sb.pick('eh67'); sb.pick('eh6'); sub('eh7');
  sb.pick('r7'); sb.pick('m6'); mul('eh8_11');
  sb.pick('eh8_11'); sb.pick('m5'); mul('eh8_9');
  sb.pick('eh8_11'); sb.pick('eh8_9'); sub('eh10_11');
  sb.pick('eh8_9'); sb.pick('m4'); mul('eh8');
  sb.roll('eh8_9'); sb.pick('eh8'); sub('eh9');
  sb.pick('eh10_11'); sb.pick('m4'); mul('eh10');
  sb.roll('eh10_11'); sb.pick('eh10'); sub('eh11');

  // Original 6 eq8 scalars (reusing ql0..3, qh0..3!)
  // z06 = ql0 * qh0 * m4 * m5 * m6
  sb.pick('ql0'); sb.pick('qh0'); mul(); sb.roll('m4'); mul(); sb.roll('m5'); mul(); sb.roll('m6'); mul('z06');
  sb.pick('z06'); sb.pick('m7'); mul('e8_0');
  sb.pick('z06'); sb.pick('r7'); mul('e8_128');
  // p456 = r4*r5*r6
  sb.roll('r4'); sb.roll('r5'); mul(); sb.roll('r6'); mul('p456');
  // kLo120 = p456 * qh2 (since qh2 = r3*m2!)
  sb.pick('p456'); sb.pick('qh2'); mul('kLo120');
  // lo121 = kLo120 * ql1 (since ql1 = m1*r0!)
  sb.pick('kLo120'); sb.pick('ql1'); mul('lo121');
  // e8_122 = m7 * kLo120 * ql2; e8_123 = m7 * kLo120 * ql3
  sb.pick('m7'); sb.roll('kLo120'); mul('m7k120');
  sb.pick('m7k120'); sb.pick('ql2'); mul('e8_122');
  sb.roll('m7k120'); sb.pick('ql3'); mul('e8_123');
  // e8_254 = r7 * p456 * qh3 * ql2 (since qh3=r3*r2, ql2=r1*m0!)
  sb.roll('r7'); sb.roll('p456'); mul(); sb.pick('qh3'); mul(); sb.pick('ql2'); mul('e8_254');
  for (const nm of ['r0', 'r1', 'r2', 'r3', 'm0', 'm1', 'm2', 'm3']) sb.drop(nm);

  // ========================================================================= 2. Compute eq5[0..19], eq5[24], bT01, bT00 via EXPAND_EQ4_PK(r8..11) + r12!
  sb.roll('r812'); sb.op(1, ['r811', 'r12b'], 96, 'SPLIT');
  sb.roll('r12b'); sb.op(1, 'r12', 0, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); om('om12');
  sb.roll('r811'); sb.op(1, Array.from({length: 16}, (_, i) => `t${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');
  for (let i = 0; i < 4; i++) { sb.pick(`t${i}`); sb.pick('r12'); mul(`eq5_${16 + i}`); }
  sb.pick('t8'); sb.pick('r12'); mul('eq5_24');
  for (let i = 0; i < 16; i++) { sb.roll(`t${i}`); sb.pick('om12'); mul(`eq5_${i}`); }
  sb.drop('r12');
  sb.roll('om12'); sb.pick('eq5_16'); add('bT01');
  sb.pick('eq5_17'); sb.pick('eq5_18'); addR(); sb.pick('eq5_19'); addR(); canon('bT00');

  // ROW_SUM_W0 selectors:
  //   B_sw = eq5_24 * (eh67 + eh8_11 - eh11*qh3)
  //   sSw0..3 = B_sw * ql0..3; sSwFirst = eq5_24*eh6*qh0*ql0; sSwTerm = eq5_24*eh11*qh3*ql0!
  sb.pick('eh11'); sb.pick('qh3'); mul('eh11_qh3');
  sb.roll('eh67'); sb.roll('eh8_11'); add(); sb.pick('eh11_qh3'); sub();
  sb.pick('eq5_24'); mul('B_sw');
  sb.pick('B_sw'); sb.pick('ql0'); mul('sSw0');
  sb.pick('B_sw'); sb.roll('ql1'); mul('sSw1');
  sb.pick('B_sw'); sb.roll('ql2'); mul('sSw2');
  sb.roll('B_sw'); sb.roll('ql3'); mul('sSw3');
  sb.roll('eq5_24'); sb.roll('ql0'); mul('g24_lo0');
  sb.pick('g24_lo0'); sb.pick('eh6'); mul(); sb.pick('qh0'); mul('sSwFirst');
  sb.pick('g24_lo0'); sb.roll('eh11_qh3'); mul('sSwTerm');

  // ========================================================================= 3. Unpack q0_idx[0..22] & q1_idx[0..16] and compute selT01IdxVal (+ ROW_SUM_W0!)
  sb.pick('ichal'); sb.op(1, null, 1456, 'SPLIT', 'NIP', 320, 'SPLIT', 'DROP');
  sb.op(1, [
    ...Array.from({length: Q0_IN}, (_, k) => `q0i_${k}`),
    ...Array.from({length: Q1_IN}, (_, k) => `q1i_${k}`),
  ], 'BEGIN', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP');

  // iv0 = (sum_{b=0..16} eq5_b * q0i_{22-b} + sum_{k=0..2} eq5_{17+k} * q0i_{5-2k}) * e8_0
  for (let b = 0; b < BLK_T01_COUNT; b++) {
    sb.pick(`eq5_${b}`); sb.pick(`q0i_${Q0_IN - 1 - b}`); sb.op(2, null, 'MUL');
    if (b > 0) addR();
  }
  for (let k = 0; k < BLK_T00_COUNT; k++) {
    sb.pick(`eq5_${17 + k}`); sb.pick(`q0i_${5 - 2 * k}`); sb.op(3, null, 'MUL', 'ADD');
  }
  canon(); sb.roll('e8_0'); mulR('iv0');

  // iv1 = (sum_{b=0..16} eq5_b * q1i_b) * e8_122
  for (let b = 0; b < BLK_T01_COUNT; b++) {
    sb.roll(`eq5_${b}`); sb.roll(`q1i_${b}`); sb.op(2, null, 'MUL');
    if (b > 0) addR();
  }
  canon(); sb.pick('e8_122'); mulR('iv1');

  // iv2 = (sum_{k=0..2} eq5_{17+k} * q0i_{4-2k}) * e8_128
  for (let k = 0; k < BLK_T00_COUNT; k++) {
    sb.roll(`eq5_${17 + k}`); sb.pick(`q0i_${4 - 2 * k}`); sb.op(2, null, 'MUL');
    if (k > 0) addR();
  }
  canon(); sb.roll('e8_128'); mulR('iv2');

  // iv3 = g24_lo0 * sum_{j=0..3} qh[j] * sum_{h=6..11, step<23} eh[h] * q0i[22 - (4*(h-6)+j)]
  for (let j = 0; j < 4; j++) {
    const hMax = j === 3 ? 10 : 11;
    for (let h = 6; h <= hMax; h++) {
      const step = 4 * (h - 6) + j;
      if (j === 3 || (j === 2 && h === 11)) sb.roll(`eh${h}`); else sb.pick(`eh${h}`);
      sb.roll(`q0i_${Q0_IN - 1 - step}`);
      sb.op(2, null, 'MUL');
      if (h > 6) addR();
    }
    canon(); sb.roll(`qh${j}`); mulR();
    if (j > 0) addR();
  }
  canon(); sb.roll('g24_lo0'); mulR('iv3');
  sb.roll('iv0'); sb.roll('iv1'); addR(); sb.roll('iv2'); addR(); sb.roll('iv3'); addR(); canon('selT01IdxVal');

  // Compute sT00, sT10, sU18, sSt01, sT11, sRt0, sRt1
  sb.pick('bT01'); sb.roll('m7'); mul(); sb.roll('bT00'); add('bT0Eff');
  sb.pick('bT0Eff'); sb.roll('z06'); mul('sT00');
  sb.roll('bT0Eff'); sb.roll('lo121'); mul('sRt0');
  sb.pick('bT01'); sb.roll('e8_122'); mul('sT10');
  sb.pick('sT10'); sb.pick('sSw0'); add('sU18');
  sb.pick('sT00'); sb.pick('sU18'); add('sSt01');
  sb.pick('bT01'); sb.roll('e8_123'); mul('sT11');
  sb.roll('bT01'); sb.roll('e8_254'); mul('sRt1');

  // ========================================================================= 4. Unpack cur[0..28] (29 EFs!) + COLSK(alphaAir) + alpha powers + acc=0
  sb.roll('col'); sb.op(1, Array.from({length: 29}, (_, i) => `cur_${i}`), 29 * 24, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('al');
  sb.op(1, ['A0', 'A1', 'A2'], HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.pick('A0'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a2'); sb.op(1, 'a4', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a4'); sb.pick('A0'); mul('a5');
  sb.pick('a5'); sb.pick('a2'); mul('a7');
  sb.roll('a4'); sb.op(1, 'a8', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a8'); sb.roll('a2'); mul('a10');
  sb.roll('a8'); sb.roll('a5'); mul('a13');
  sb.push('acc', 0);

  const hornerPush = () => {
    sb.roll('acc');
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
    sb.op(4, 'acc', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE');
    sb.op(2, 'acc', 'ADD');
  };

  // ========================================================================= 5. Pushes 0..9: 9x q4(cur[0..8]) (factored sSt01!) + idxRecomp
  for (let k = 0; k < 9; k++) {
    sb.pick(`cur_${k}`); sb.op(1, [`d2_${k}`, `d3_${k}`, 'q4'], AFN.Q4_POWS, 'INVOKE');
    sb.roll('q4'); hornerPush();
  }
  sb.roll('acc'); canon(); sb.pick('sSt01'); mulR('acc');
  sb.pick('cur_0');
  for (let k = 1; k < 9; k++) { sb.pick(`cur_${k}`); sb.op(2, null, 2 * k, 'LSHIFTNUM', 'ADD'); }
  canon('idxRec');
  sb.pick('sSt01'); sb.pick('idxRec'); mulR();
  sb.roll('selT01IdxVal'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
  hornerPush();

  // ========================================================================= 6. Pushes 10..25: 8x (cMid, cY1) via LOCAL_MUX_STEP on 24B/limb tabY0, tabU18, tabY1!
  //   Keep d2_0..6 alive for ROW_SUM_W0 squarings!
  const tabY0 = buildMux4MonoBlob(fInv(twoAdicGen(23)));
  const tabU18 = buildMux4MonoBlob(twoAdicGen(18));
  const tabY1 = buildMux4MonoBlob(fInv(twoAdicGen(22)));
  const evalMux0 = (blob, isLast = false) => {
    sb.pick('cur_0'); sb.pick('d2_0');
    if (isLast) sb.roll('d3_0'); else sb.pick('d3_0');
    sb.push(null, blob.subarray(0, 24));
    sb.op(4, null, LOCAL_MUX4, 'INVOKE');
  };
  evalMux0(tabY0); sb.renameTop(1, ['prevY0']);
  evalMux0(tabU18); sb.renameTop(1, ['prevU18']);
  evalMux0(tabY1, true); sb.renameTop(1, ['prevY1']);

  sb.roll('sSt01'); sb.roll('sT00'); sb.roll('sU18'); sb.roll('sT10');
  sb.roll('A0'); sb.roll('A1'); sb.roll('A2'); sb.roll('acc');
  sb.roll('prevY0'); sb.roll('prevU18'); sb.roll('prevY1');
  for (let k = 1; k < 9; k++) {
    sb.pick(`cur_${k}`);
    if (k >= 7) sb.roll(`d2_${k}`); else sb.pick(`d2_${k}`);
    sb.roll(`d3_${k}`);
    sb.pick(`cur_${8 + k}`); sb.pick(`cur_${16 + k}`);
    sb.push(null, tabY0.subarray(24 * k, 24 * (k + 1)));
    sb.push(null, tabU18.subarray(24 * k, 24 * (k + 1)));
    sb.push(null, tabY1.subarray(24 * k, 24 * (k + 1)));
    sb.op(19, [
      'sSt01', 'sT00', 'sU18', 'sT10', 'A0', 'A1', 'A2', 'acc',
      'prevY0', 'prevU18', 'prevY1',
    ], LOCAL_MUX_STEP, 'INVOKE');
  }
  sb.drop('prevY1'); sb.drop('prevU18'); sb.drop('prevY0');
  sb.drop('sSt01'); sb.drop('sU18');

  // ========================================================================= 7. Pushes 26..44: 14x u^k + 5x y-squarings!
  sb.pick('cur_2'); sb.pick('d2_0'); sub(); sb.pick('sT11'); mulR(); hornerPush();
  // Factored Horner k = 3..15: sT11 * sum (cur[k] - cur[k-1]*cur[0])*alpha^{15-k} (0 SUB_PK, 0 MULE_RAW in loop! -100k ops!)
  for (let k = 15; k >= 3; k--) { sb.pick(`cur_${k}`); sb.pick(`cur_${k - 1}`); }
  sb.pick('cur_0'); sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 0); sb.push(null, 13);
  sb.op(26 + 6, 'sU13',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      // [ck=6, ck1=5, u=4, A0=3, A1=2, A2=1, acc=0]
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      5, 'ROLL', 5, 'PICK', FN.MULE_PK, 'INVOKE', 6, 'ROLL', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'ADD',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK',
  );
  sb.roll('acc'); canon(); sb.roll('a13'); mulR();
  sb.roll('sU13'); sb.pick('sT11'); mulR();
  sb.op(2, 'acc', 'ADD');
  sb.pick('sT00'); sb.pick('sT11'); add('sY12');
  sb.pick('cur_16'); sb.pick('d2_1'); sub(); sb.roll('sT11'); mulR(); hornerPush();
  sb.pick('cur_17'); sb.pick('cur_16'); sq(); sub(); sb.pick('sY12'); mulR(); hornerPush();
  sb.pick('cur_18'); sb.pick('cur_17'); sq(); sub(); sb.roll('sY12'); mulR(); hornerPush();
  sb.pick('cur_19'); sb.pick('cur_18'); sq(); sub(); sb.pick('sT00'); mulR(); hornerPush();
  sb.pick('cur_20'); sb.pick('cur_19'); sq(); sub(); sb.roll('sT00'); mulR(); hornerPush();

  // ========================================================================= 8. Push 45: (sT10 + sRt0 + sRt1) * cur[28] - sT10 * idxRec
  sb.pick('sT10'); sb.roll('sRt0'); addR(); sb.roll('sRt1'); addR(); canon();
  sb.roll('cur_28'); mulR();
  sb.roll('sT10'); sb.roll('idxRec'); mulR();
  sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
  hornerPush();

  // ========================================================================= 9. Pushes 46..78: 33 ROW_SUM_W0 pushes!
  // 9a. Pushes 46..48: sSwFirst * cur[25+c] + sSwTerm * (cur[25..27] * g0^2 - sumW0)[c]
  sb.pick('ichal'); sb.op(1, 'g0_24', 824, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP');
  sb.pick('g0_24');
  sb.op(1, ['g0_0', 'g0_1', 'g0_2'], 8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.pick('cur_25'); sb.pick('cur_26'); sb.pick('cur_27');
  sb.roll('g0_0'); sb.roll('g0_1'); sb.roll('g0_2');
  sb.op(6, ['amg_0', 'amg_1', 'amg_2'], AFN.E3_IN_MUL, 'INVOKE');

  sb.roll('g0_24');
  sb.op(1, ['g2_0', 'g2_1', 'g2_2'], ...pk24To17, 'DUP', FN.MULE_PK, 'INVOKE', FN.UNPK_SK, 'INVOKE');
  sb.pick('cur_25'); sb.pick('cur_26'); sb.pick('cur_27');
  sb.roll('g2_0'); sb.roll('g2_1'); sb.roll('g2_2');
  sb.op(6, ['amg2_0', 'amg2_1', 'amg2_2'], AFN.E3_IN_MUL, 'INVOKE');

  sb.pick('ichal'); sb.op(1, null, 872, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP');
  sb.op(1, ['sw0_0', 'sw0_1', 'sw0_2'], 8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  for (let c = 0; c < 3; c++) {
    sb.pick('sSwFirst'); sb.pick(`cur_${25 + c}`); mulR();
    sb.pick('sSwTerm'); sb.roll(`amg2_${c}`); sb.roll(`sw0_${c}`); sub(); mulR();
    addR(); hornerPush();
  }
  sb.drop('sSwFirst'); sb.drop('sSwTerm');

  // 9b. Pushes 49..55: Factored LOCAL_DIFF_HORNER for sSw1 * (cur[k] - d2[k-1]) (k=1..7 -> -60k ops!)
  for (let k = 7; k >= 1; k--) { sb.pick(`cur_${k}`); sb.roll(`d2_${k - 1}`); }
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 7);
  sb.op(14 + 4, 'sD7', LOCAL_DIFF_HORNER, 'INVOKE');
  sb.roll('acc'); canon(); sb.roll('a7'); mulR();
  sb.roll('sD7'); sb.pick('sSw1'); mulR();
  sb.op(2, 'acc', 'ADD');

  // 9c. Pushes 56..64: 9x CRT eq checks via LOCAL_SW_SLICE!
  sb.roll('ichal'); sb.op(1, Array.from({length: 8}, (_, i) => `z1_${i}_0`), 584, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  for (let i = 0; i < 8; i++) {
    sb.pick(`z1_${i}_0`); sb.op(1, `z1_${i}_1`, AFN.FROB_PK, 'INVOKE');
    sb.pick(`z1_${i}_1`); sb.op(1, `z1_${i}_2`, AFN.FROB_PK, 'INVOKE');
  }
  for (const [base, nm] of [[8, 'c8'], [11, 'c11'], [14, 'c14'], [17, 'c17']]) {
    sb.pick(`cur_${base}`); sb.pick(`cur_${base + 1}`); sb.pick(`cur_${base + 2}`);
    sb.op(3, [`${nm}_0`, `${nm}_1`, `${nm}_2`], AFN.CRT_FWD, 'INVOKE');
  }
  sb.pick('sSw1'); sb.pick('sSw2'); add('sSw12');
  for (let k = 0; k < 3; k++) {
    for (let i = 0; i < 8; i++) sb.pick(`cur_${i}`);
    for (let i = 0; i < 8; i++) sb.roll(`z1_${i}_${k}`);
    sb.roll(`c8_${k}`); sb.roll(`c11_${k}`); sb.roll(`c14_${k}`); sb.roll(`c17_${k}`);
    sb.pick('sSw1'); sb.pick('sSw2'); sb.pick('sSw12');
    sb.op(23, [`m0_${k}`, `m1_${k}`, `m2_${k}`], LOCAL_SW_SLICE, 'INVOKE');
  }
  sb.drop('sSw12');
  for (const pfx of ['m0', 'm1', 'm2']) {
    sb.roll(`${pfx}_0`); sb.roll(`${pfx}_1`); sb.roll(`${pfx}_2`);
    sb.op(3, [`${pfx}_c0`, `${pfx}_c1`, `${pfx}_c2`], AFN.CRT_INV, 'INVOKE');
    for (let c = 0; c < 3; c++) { sb.roll(`${pfx}_c${c}`); hornerPush(); }
  }

  // 9d. Pushes 65..78: 14x ROW_SUM_W0 next transitions!
  //   Unpack ONLY nxt[0..7] (0..192), nxt[14..16] (336..408), nxt[25..27] (600..672)!
  sb.roll('nxt'); sb.op(1, ['n0_7', 'nR1'], 192, 'SPLIT');
  sb.roll('nR1'); sb.op(1, ['n14_16', 'nR2'], 144, 'SPLIT', 'NIP', 72, 'SPLIT');
  sb.roll('nR2'); sb.op(1, 'n25_27', 192, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP');
  sb.roll('n0_7'); sb.op(1, Array.from({length: 8}, (_, i) => `nxt_${i}`), HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('n14_16'); sb.op(1, ['nxt_14', 'nxt_15', 'nxt_16'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('n25_27'); sb.op(1, ['nxt_25', 'nxt_26', 'nxt_27'], HFN.UNP_FWD_PK, 'INVOKE');

  // Push 65: (sSw0 + sSw1)*nxt[0] - sSw0*cur[16] - sSw1*cur[0]
  sb.pick('sSw0'); sb.pick('sSw1'); add(); sb.roll('nxt_0'); mulR();
  sb.pick('sSw0'); sb.pick('cur_16'); mulR();
  sb.pick('sSw1'); sb.pick('cur_0'); mulR(); addR();
  sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

  // Pushes 66..75: Factored LOCAL_DIFF_HORNER for sSw1 * (nxt[i] - cur[i]) (-85k ops!)
  for (const idx of [16, 15, 14, 7, 6, 5, 4, 3, 2, 1]) {
    sb.roll(`nxt_${idx}`); sb.pick(`cur_${idx}`);
  }
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 10);
  sb.op(20 + 4, 'sD10', LOCAL_DIFF_HORNER, 'INVOKE');
  sb.roll('acc'); canon(); sb.roll('a10'); mulR();
  sb.roll('sD10'); sb.pick('sSw1'); mulR();
  sb.op(2, 'acc', 'ADD');

  // Pushes 76..78: sSwAll*nxt[25+c] - sSwPres*cur[25+c] - sSw2*(amg[c] + cur[17+c])
  sb.roll('sSw0'); sb.roll('sSw1'); addR(); sb.roll('sSw3'); addR(); canon('sSwPres');
  sb.pick('sSwPres'); sb.pick('sSw2'); add('sSwAll');
  for (let c = 0; c < 3; c++) {
    sb.pick('sSwAll'); sb.roll(`nxt_${25 + c}`); mulR();
    sb.pick('sSwPres'); sb.pick(`cur_${25 + c}`); mulR();
    sb.pick('sSw2'); sb.roll(`amg_${c}`); sb.pick(`cur_${17 + c}`); add(); mulR(); addR();
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();
  }

  sb.roll('acc');
  sb.op(1, 'res24', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  const nRem = sb.frame.length - 1;
  sb.op(nRem + 1, ['res24'],
    'TOALTSTACK',
    nRem, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',
  );
  if (sb.frame.length !== 1 || sb.frame[0] !== 'res24') {
    throw new Error(`Part A1a stack leak: [${sb.frame.join(', ')}]`);
  }

  const raw = asm(...sb.finish());
  const fullDefs = Buffer.concat([...defs, asm(raw, 98, 'DEFINE')]);
  if (!compact) return fullDefs;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...A1A_LOCAL_IDS, ...reservedIds, 98, 99]);
  return compactProgram(fullDefs, {minSave: 2, maxOutlines: 180, pinnedIds: pinned, frozenOrigIds: new Set([LOCAL_MUX4, LOCAL_DIFF_HORNER])}).bytecode;
}
