// Shared CashVM (BCH-2026) OP_DEFINE primitives (`blob_airK`) for Stage 3 (`REC3-RV32IM-v1`) Outer Recursive AIR:
//   - DM-GL16 (t=16) M4_PK, APPLY_ME_PK, APPLY_MI_RAW, APPLY_MI_PK, SBOX7_PK
//   - Goldilocks CRT ring isomorphism E3 = F_{p^3}[Y]/(Y^3 - 7) ~= F_{p^3}^3 (CRT_FWD, CRT_INV, FROB_PK, E3_MUL, E3_IN_MUL)
//   - Factored EQ tables (EXPAND_EQ3_PK, EXPAND_EQ4_PK, EXPAND_EQ5_BLOB, EXPAND_EQ43_BLOBS, GET_EQ7, SUM_EQ7_GROUPS)
//   - Shared Horner/blob/Tree helpers (H_STEP, H_E3, MERGE_BATCH, DIFF_BLOB_BATCH, OUTME_DELTA, SCALE_BLOB, BF_K5, MAKE_CRT_COEFFS, MERKLE3_PART)
// Disjoint ID namespace: AFN = 70..97, compacted outlines in -56..-79.
import {asm} from './asm.mjs';
import {P, INV_2, fInv, fMul, fPow, twoAdicGen, bitrev, u64le} from './js_ref.mjs';
import {FN, SHL, SL} from './kernels.mjs';
import {HFN, StackBuilder, pk24To17} from './rec_ops.mjs';
import {DOMAIN_NODE_3} from './outer_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const makeRotBlobRev = (logK) => {
  const pairs = 1 << (logK - 1);
  const wInv = fInv(twoAdicGen(logK));
  return Uint8Array.from(Buffer.concat(
    Array.from({length: pairs}, (_, m) => u64le(fPow(wInv, bitrev(pairs - 1 - m, logK - 1)))),
  ));
};
const ROT_K5_REV = Uint8Array.from(Buffer.concat([
  makeRotBlobRev(5), makeRotBlobRev(4), makeRotBlobRev(3), makeRotBlobRev(2), makeRotBlobRev(1),
])); // 248 B (reversed per level for stack-direct BF_K5!)

const B_SLOT = 1n << BigInt(SHL);
export const BIAS64 = 64n * P * P * (1n + B_SLOT + B_SLOT * B_SLOT);
const INV_3 = fInv(3n);
const INV_7 = fInv(7n);

// Exact Goldilocks primitive cube root of unity: omega^3 = 1, 1 + omega + omega^2 = 0 mod P
export const OMEGA = 0xfffffffe00000001n;
export const OMEGA2 = 0xffffffffn;
const INV3_W = fMul(INV_3, OMEGA);
const INV3_W2 = fMul(INV_3, OMEGA2);

export const AFN = {
  SBOX7_PK: 70,
  CRT_FWD: 71,
  CRT_INV: 72,
  FROB_PK: 73,
  M4_PK: 74,
  APPLY_ME_PK: 75,
  APPLY_MI_RAW: 76,
  APPLY_MI_PK: 77,
  E3_IN_MUL: 78,
  EXPAND_EQ3_PK: 79,
  EXPAND_EQ4_PK: 80,
  PK24_17: 81,
  EXPAND_EQ43_BLOBS: 82,
  H_STEP: 83,
  H_E3: 84,
  SUM_EQ7_GROUPS: 85,
  BIAS64_PK: 86,
  E3_SCALE: 87,
  E3_MUL: 88,
  POW_PK: 89,
  GET_EQ7: 90,
  MERGE_BATCH: 91,
  DIFF_BLOB_BATCH: 92,
  OUTME_DELTA: 93,
  SCALE_STK: 94,
  BF_K5: 95,
  MAKE_CRT_COEFFS: 96,
  MERKLE3_PART: 97,
};

export const AFN_PINNED_IDS = Object.values(AFN);

const rangeIds = (lo, hi) => {
  const out = [];
  for (let x = lo; x <= hi; x++) out.push(x);
  return out;
};

export function buildOuterAirKernelDefs({compact = true, reservedIds = new Set()} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 70. SBOX7_PK: [x_pk] -> [raw x^7 < 15*P^2]
  def(AFN.SBOX7_PK,
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'ROT', 'ROT', FN.MULE_PK, 'INVOKE',
    HFN.MULE_RAW, 'INVOKE',
  );

  // 85. SUM_EQ7_GROUPS: [eq4_384B(2), eq3_192B(1), groups_blob(0)] -> [sum_pk17]
  //     groups_blob = concat of (hi: u8, count: u8, lo_0: u8, ..., lo_{count-1}: u8)
  //     Evaluates sum_group eq3[hi] * (sum_{j=0..count-1} eq4[lo_j]) in ONE CANON17!
  //     (Also handles single point [hi, 1, lo] cleanly!)
  def(AFN.SUM_EQ7_GROUPS,
    0, 'SWAP',                                                // [eq4(3), eq3(2), tot=0(1), grp(0)]
    'BEGIN',
      1, 'SPLIT', 'SWAP', Uint8Array.of(0), 'CAT', 'BIN2NUM', // [eq4(4), eq3(3), tot(2), rem(1), hi(0)]
      3, 'PICK', 'SWAP', 24, 'MUL', HFN.GET_PK17, 'INVOKE',   // [eq4(4), eq3(3), tot(2), rem(1), eq3_hi(0)]
      'TOALTSTACK',                                           // alt: [eq3_hi]
      1, 'SPLIT', 'SWAP', Uint8Array.of(0), 'CAT', 'BIN2NUM', // [eq4(4), eq3(3), tot(2), rem'(1), cnt(0)]
      'SPLIT', 'TOALTSTACK',                                  // alt: [eq3_hi, rem''] | [eq4(3), eq3(2), tot(1), loSlice(0)]
      0, 'SWAP',                                              // [eq4(4), eq3(3), tot(2), s=0(1), loSlice(0)]
      'BEGIN',
        1, 'SPLIT', 'TOALTSTACK',                             // alt: [..., loRem] | [..., s(1), lo1B(0)]
        Uint8Array.of(0), 'CAT', 'BIN2NUM', 24, 'MUL',
        4, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE',            // eq4[lo]
        'ADD',                                                // s += eq4[lo] (< 16*P)
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',                                                 // [eq4(3), eq3(2), tot(1), s(0)]
      'FROMALTSTACK', 'FROMALTSTACK',                         // [eq4(5), eq3(4), tot(3), s(2), rem''(1), eq3_hi(0)]
      'ROT', FN.CANON17, 'INVOKE', HFN.MULE_RAW, 'INVOKE',    // [eq4(4), eq3(3), tot(2), rem''(1), prod(0)]
      'ROT', 'ADD', 'SWAP',                                   // [eq4(3), eq3(2), tot'(1), rem''(0)]
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'NIP', 'NIP',               // [sum_pk17]
  );

  // 86. BIAS64_PK: [] -> [64 * P^2 * (1 + B + B^2)]
  def(AFN.BIAS64_PK, BIAS64);

  // 71. CRT_FWD: [a0, a1, a2] -> [e0, e1, e2] (canonical pk17)
  {
    const sb = new StackBuilder(['a0', 'a1', 'a2']);
    sb.roll('a1'); sb.op(1, 't1', SHL, 'LSHIFTNUM', 4 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
    sb.roll('a2'); sb.op(1, 't2', 2 * SHL, 'LSHIFTNUM', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
    sb.pick('a0'); sb.pick('t1'); sb.op(2, null, 'ADD');
    sb.pick('t2'); sb.op(2, 'e0', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick('a0');
    sb.pick('t1'); sb.op(1, null, OMEGA, 'MUL'); sb.op(2, null, 'ADD');
    sb.pick('t2'); sb.op(1, null, OMEGA2, 'MUL'); sb.op(2, 'e1', 'ADD', FN.CANON17, 'INVOKE');
    sb.roll('a0');
    sb.roll('t1'); sb.op(1, null, OMEGA2, 'MUL'); sb.op(2, null, 'ADD');
    sb.roll('t2'); sb.op(1, null, OMEGA, 'MUL'); sb.op(2, 'e2', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.CRT_FWD, ...sb.finish());
  }

  // 72. CRT_INV: [e0, e1, e2] -> [a0, a1, a2] (canonical pk17)
  {
    const sb = new StackBuilder(['e0', 'e1', 'e2']);
    sb.pick('e0'); sb.pick('e1'); sb.op(2, null, 'ADD');
    sb.pick('e2'); sb.op(2, 'a0', 'ADD', INV_3, 'MUL', FN.CANON17, 'INVOKE');
    sb.pick('e0'); sb.op(1, null, INV_3, 'MUL');
    sb.pick('e1'); sb.op(2, null, INV3_W2, 'MUL', 'ADD');
    sb.pick('e2'); sb.op(2, 'a1', INV3_W, 'MUL', 'ADD', FN.CANON17, 'INVOKE',
      3 * SL, 'NUM2BIN', SL, 'SPLIT', 'SWAP', 'BIN2NUM', INV_7, 'MUL', P, 'MOD', 2 * SHL, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', 'ADD');
    sb.roll('e0'); sb.op(1, null, INV_3, 'MUL');
    sb.roll('e1'); sb.op(2, null, INV3_W, 'MUL', 'ADD');
    sb.roll('e2'); sb.op(2, 'a2', INV3_W2, 'MUL', 'ADD', FN.CANON17, 'INVOKE',
      3 * SL, 'NUM2BIN', 2 * SL, 'SPLIT', 'SWAP', 'BIN2NUM', INV_7, 'MUL', SHL, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.CRT_INV, ...sb.finish());
  }

  // 73. FROB_PK: [x_pk] -> [Frob(x_pk)]
  def(AFN.FROB_PK,
    FN.UNPK_SK, 'INVOKE',
    OMEGA2, 'MUL', P, 'MOD',
    'SWAP', OMEGA, 'MUL', P, 'MOD',
    'SWAP',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',
  );

  // 74. M4_PK: [x0, x1, x2, x3] -> [r0, r1, r2, r3] (unreduced < 7*P per lane!)
  {
    const sb = new StackBuilder(['x0', 'x1', 'x2', 'x3']);
    sb.pick('x0'); sb.pick('x1'); sb.op(2, 't01', 'ADD');
    sb.pick('x2'); sb.pick('x3'); sb.op(2, 't23', 'ADD');
    sb.pick('t01'); sb.pick('t23'); sb.op(2, 't0123', 'ADD');
    sb.pick('t0123'); sb.roll('x1'); sb.op(2, 't01123', 'ADD');
    sb.roll('t0123'); sb.roll('x3'); sb.op(2, 't01233', 'ADD');
    sb.pick('t01123'); sb.roll('t01'); sb.op(2, 'r0', 'ADD');
    sb.roll('t01123'); sb.roll('x2'); sb.op(2, 'r1', 'DUP', 'ADD', 'ADD');
    sb.pick('t01233'); sb.roll('t23'); sb.op(2, 'r2', 'ADD');
    sb.roll('t01233'); sb.roll('x0'); sb.op(2, 'r3', 'DUP', 'ADD', 'ADD');
    def(AFN.M4_PK, ...sb.finish());
  }

  // 75. APPLY_ME_PK (DM-GL16 t=16): [s0..s15] -> [me0..me15] (all canonical < P!)
  {
    const sb = new StackBuilder(Array.from({length: 16}, (_, i) => `s${i}`));
    for (let g = 0; g < 4; g++) {
      for (let j = 0; j < 4; j++) sb.roll(`s${4 * g + j}`);
      sb.op(4, [0, 1, 2, 3].map((j) => `m${4 * g + j}`), AFN.M4_PK, 'INVOKE');
    }
    for (let j = 0; j < 4; j++) {
      sb.pick(`m${j}`);
      for (let g = 1; g < 4; g++) { sb.pick(`m${4 * g + j}`); sb.op(2, null, 'ADD'); }
      sb.renameTop(1, [`sum${j}`]);
    }
    for (let g = 0; g < 4; g++) {
      for (let j = 0; j < 4; j++) {
        sb.roll(`m${4 * g + j}`);
        if (g < 3) sb.pick(`sum${j}`); else sb.roll(`sum${j}`);
        sb.op(2, `o${4 * g + j}`, 'ADD', FN.CANON17, 'INVOKE');
      }
    }
    def(AFN.APPLY_ME_PK, ...sb.finish());
  }

  // 76. APPLY_MI_RAW (DM-GL16 t=16, DIAG_16=[-2, 1, 2, ..., 2^14]):
  //     [s1..s15, s0(top)] -> [o1..o15(raw, +14b/rd -> safe for 4 consecutive raw rounds!), o0(canon, top)]
  {
    const sb = new StackBuilder([...Array.from({length: 15}, (_, i) => `s${i + 1}`), 's0']);
    sb.pick('s0');
    for (let i = 1; i < 16; i++) { sb.pick(`s${i}`); sb.op(2, null, 'ADD'); }
    sb.op(1, 'sum', FN.CANON17, 'INVOKE');
    sb.roll('s1'); sb.pick('sum'); sb.op(2, 'o1', 'ADD');
    for (let i = 2; i < 16; i++) {
      sb.roll(`s${i}`); sb.pick('sum');
      sb.op(2, `o${i}`, 'SWAP', i - 1, 'LSHIFTNUM', 'ADD');
    }
    sb.roll('sum'); sb.roll('s0');
    sb.op(2, 'o0', 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.APPLY_MI_RAW, ...sb.finish());
  }

  // 77. APPLY_MI_PK (DM-GL16 t=16, canonicalized output):
  //     [s1..s15, s0(top)] -> [o1..o15(canon), o0(canon, top)]
  {
    const sb = new StackBuilder([...Array.from({length: 15}, (_, i) => `s${i + 1}`), 's0']);
    sb.pick('s0');
    for (let i = 1; i < 16; i++) { sb.pick(`s${i}`); sb.op(2, null, 'ADD'); }
    sb.op(1, 'sum', FN.CANON17, 'INVOKE');
    sb.roll('s1'); sb.pick('sum'); sb.op(2, 'o1', 'ADD', FN.CANON17, 'INVOKE');
    for (let i = 2; i < 16; i++) {
      sb.roll(`s${i}`); sb.pick('sum');
      sb.op(2, `o${i}`, 'SWAP', i - 1, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    }
    sb.roll('sum'); sb.roll('s0');
    sb.op(2, 'o0', 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.APPLY_MI_PK, ...sb.finish());
  }

  // 78. E3_IN_MUL: [x0, x1, x2 (pk17), g0, g1, g2 (base u64)] -> [o0, o1, o2 (pk17)]
  {
    const eb = new StackBuilder(['x0', 'x1', 'x2', 'g0', 'g1', 'g2']);
    eb.pick('x0'); eb.pick('g0'); eb.op(2, null, 'MUL');
    eb.pick('x2'); eb.pick('g1'); eb.op(2, null, 'MUL');
    eb.pick('x1'); eb.pick('g2'); eb.op(4, 'o0', 'MUL', 'ADD', 7, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    eb.pick('x1'); eb.pick('g0'); eb.op(2, null, 'MUL');
    eb.pick('x0'); eb.pick('g1'); eb.op(3, null, 'MUL', 'ADD');
    eb.pick('x2'); eb.pick('g2'); eb.op(3, 'o1', 'MUL', 7, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    eb.roll('x2'); eb.roll('g0'); eb.op(2, null, 'MUL');
    eb.roll('x1'); eb.roll('g1'); eb.op(3, null, 'MUL', 'ADD');
    eb.roll('x0'); eb.roll('g2'); eb.op(3, 'o2', 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.E3_IN_MUL, ...eb.finish());
  }

  // 79. EXPAND_EQ3_PK: [b0, b1, b2] -> [e0..e7]
  {
    const sb = new StackBuilder(['b0', 'b1', 'b2']);
    sb.pick('b0'); sb.pick('b1'); sb.op(2, 'p11', FN.MULE_PK, 'INVOKE');
    sb.pick('b0'); sb.pick('p11'); sb.op(2, 'p10', HFN.SUB_PK, 'INVOKE');
    sb.roll('b1'); sb.pick('p11'); sb.op(2, 'p01', HFN.SUB_PK, 'INVOKE');
    sb.roll('b0'); sb.op(1, 'om0', HFN.ONE_M_PK, 'INVOKE');
    sb.pick('p01'); sb.op(2, 'p00', HFN.SUB_PK, 'INVOKE');
    sb.pick('p00'); sb.pick('b2'); sb.op(2, 'e4', FN.MULE_PK, 'INVOKE');
    sb.pick('p10'); sb.pick('b2'); sb.op(2, 'e5', FN.MULE_PK, 'INVOKE');
    sb.pick('p01'); sb.pick('b2'); sb.op(2, 'e6', FN.MULE_PK, 'INVOKE');
    sb.roll('b2'); sb.pick('e4'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('e5'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('e6'); sb.op(2, 'e7', HFN.SUB_PK, 'INVOKE');
    sb.roll('p00'); sb.pick('e4'); sb.op(2, 'e0', HFN.SUB_PK, 'INVOKE');
    sb.roll('p10'); sb.pick('e5'); sb.op(2, 'e1', HFN.SUB_PK, 'INVOKE');
    sb.roll('p01'); sb.pick('e6'); sb.op(2, 'e2', HFN.SUB_PK, 'INVOKE');
    sb.roll('p11'); sb.pick('e7'); sb.op(2, 'e3', HFN.SUB_PK, 'INVOKE');
    for (const k of ['e4', 'e5', 'e6', 'e7']) sb.roll(k);
    def(AFN.EXPAND_EQ3_PK, ...sb.finish());
  }

  // 80. EXPAND_EQ4_PK: [r03_96B] -> [e0..e15]
  {
    const sb = new StackBuilder(['r03']);
    sb.roll('r03'); sb.op(1, ['r0', 'r1', 'r2', 'r3'], HFN.UNP_FWD_PK, 'INVOKE');
    sb.roll('r3'); sb.op(1, [], 'TOALTSTACK');
    sb.op(3, Array.from({length: 8}, (_, i) => `t${i}`), AFN.EXPAND_EQ3_PK, 'INVOKE');
    sb.push('r3', 'FROMALTSTACK');
    for (let i = 0; i < 8; i++) {
      sb.pick(`t${i}`); sb.pick('r3'); sb.op(2, `e${8 + i}`, FN.MULE_PK, 'INVOKE');
    }
    sb.drop('r3');
    for (let i = 0; i < 8; i++) {
      sb.roll(`t${i}`); sb.pick(`e${8 + i}`); sb.op(2, `e${i}`, HFN.SUB_PK, 'INVOKE');
    }
    for (let i = 8; i < 16; i++) sb.roll(`e${i}`);
    def(AFN.EXPAND_EQ4_PK, ...sb.finish());
  }

  // 81. PK24_17: [ef_24B] -> [ef_pk17] (no loop overhead -> 2x faster than UNP_FWD_PK on 1 EF!)
  def(AFN.PK24_17, ...pk24To17);

  // 82. EXPAND_EQ43_BLOBS: [r0_6_168B] -> [eq4_384B, eq3_192B]
  //     Fast factored EQ7 representation (only 24 EFs = ~300k ops vs 2.2M ops for full 128-EF table!)
  def(AFN.EXPAND_EQ43_BLOBS,
    96, 'SPLIT', 'TOALTSTACK',                                // alt: [r46_72B] | [r03_96B]
    AFN.EXPAND_EQ4_PK, 'INVOKE',                              // [l0..l15]
    new Uint8Array(0), 16,
    'BEGIN',
      'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',                                          // [eq4_384B]
    'FROMALTSTACK', HFN.UNP_FWD_PK, 'INVOKE', AFN.EXPAND_EQ3_PK, 'INVOKE', // [eq4_384B, h0..h7]
    new Uint8Array(0), 8,
    'BEGIN',
      'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',                                          // [eq4_384B, eq3_192B]
  );

  // 83. H_STEP: [a_pk(2), acc_canon(1), c(0)] -> [a_pk, canon(acc*a_pk + c)]
  //     Safe for c < 112*P^2 (e.g. cur - raw_sbox7 + BIAS64 < 65*P^2 -> sum < 80*P^2 < 2^135!)
  def(AFN.H_STEP,
    'TOALTSTACK',
    'OVER', HFN.MULE_RAW, 'INVOKE',
    'FROMALTSTACK', 'ADD', FN.CANON17, 'INVOKE',
  );

  // 84. H_E3: [a_pk(4), acc_canon(3), e0(2), e1(1), e2(0)] -> [a_pk, acc_canon']
  def(AFN.H_E3,
    'TOALTSTACK', 'TOALTSTACK',
    AFN.H_STEP, 'INVOKE',
    'FROMALTSTACK', AFN.H_STEP, 'INVOKE',
    'FROMALTSTACK', AFN.H_STEP, 'INVOKE',
  );

  // 87. E3_SCALE: [e0, e1, e2, s] -> [s*e0, s*e1, s*e2] (canonical pk17)
  def(AFN.E3_SCALE,
    FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE',                 // [e0(5), e1(4), e2(3), R0(2), R1(1), R2(0)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', 8, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    2, 'PICK', 2, 'PICK', 2, 'PICK', 7, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',     // wait: alt top->bot is [o1, o0], stack has [o2]
  );
  // Check order: stack=[o2], FROMALTSTACK -> [o2, o1], FROMALTSTACK -> [o2, o1, o0], ROT -> [o1, o0, o2], ROT -> [o0, o2, o1], SWAP -> [o0, o1, o2]! Exact!

  // 88. E3_MUL (6-mul Karatsuba in 17B-slot Kronecker, ~46k ops vs 89k CRT!): [a0, a1, a2, b0, b1, b2] -> [c0, c1, c2]
  {
    const kb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2']);
    kb.pick('a0'); kb.pick('b0'); kb.op(2, 'p0', HFN.MULE_RAW, 'INVOKE');
    kb.pick('a1'); kb.pick('b1'); kb.op(2, 'p1', HFN.MULE_RAW, 'INVOKE');
    kb.pick('a2'); kb.pick('b2'); kb.op(2, 'p2', HFN.MULE_RAW, 'INVOKE');
    kb.pick('a0'); kb.pick('a1'); kb.op(2, null, 'ADD');
    kb.pick('b0'); kb.pick('b1'); kb.op(2, null, 'ADD');
    kb.op(2, 'm01', HFN.MULE_RAW, 'INVOKE');
    kb.roll('a0'); kb.pick('a2'); kb.op(2, null, 'ADD');
    kb.roll('b0'); kb.pick('b2'); kb.op(2, null, 'ADD');
    kb.op(2, 'm02', HFN.MULE_RAW, 'INVOKE');
    kb.roll('a1'); kb.roll('a2'); kb.op(2, null, 'ADD');
    kb.roll('b1'); kb.roll('b2'); kb.op(2, null, 'ADD');
    kb.op(2, 'm12', HFN.MULE_RAW, 'INVOKE');
    // c0 = canon(p0 + 7 * canon(m12 + BIAS64 - p1 - p2))
    kb.roll('m12'); kb.pick('p1'); kb.op(2, null, 'SUB');
    kb.pick('p2'); kb.op(2, null, 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', 7, 'MUL');
    kb.pick('p0'); kb.op(2, 'c0', 'ADD', FN.CANON17, 'INVOKE');
    // c1 = canon(m01 + BIAS64 - p0 - p1 + 7 * canon(p2))
    kb.pick('p2'); kb.op(1, 'p2c', FN.CANON17, 'INVOKE');
    kb.roll('m01'); kb.pick('p0'); kb.op(2, null, 'SUB');
    kb.pick('p1'); kb.op(2, null, 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD');
    kb.roll('p2c'); kb.op(2, 'c1', 7, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    // c2 = canon(m02 + BIAS64 - p0 - p2 + canon(p1))
    kb.roll('p1'); kb.op(1, 'p1c', FN.CANON17, 'INVOKE');
    kb.roll('m02'); kb.roll('p0'); kb.op(2, null, 'SUB');
    kb.roll('p2'); kb.op(2, null, 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD');
    kb.roll('p1c'); kb.op(2, 'c2', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.E3_MUL, ...kb.finish());
  }

  // 89. POW_PK: [base_pk, exp_int] -> [base^exp (pk17)]
  def(AFN.POW_PK,
    1, 'ROT', 'ROT',                                          // [res=1(2), base(1), exp(0)]
    'BEGIN',
      'DUP', 2, 'MOD', 'IF',
        'ROT', 2, 'PICK', FN.MULE_PK, 'INVOKE', 'ROT', 'ROT',
      'ENDIF',
      1, 'RSHIFTNUM', 'DUP', 'IF',
        'SWAP', 'DUP', FN.MULE_PK, 'INVOKE', 'SWAP', 0,
      'ELSE',
        1,
      'ENDIF',
    'UNTIL',
    '2DROP',
  );

  // 90. GET_EQ7: [eq4_384B(2), eq3_192B(1), idx(0)] -> [eq4, eq3, eq7_idx_pk]
  def(AFN.GET_EQ7,
    'DUP', 16, 'MOD', 24, 'MUL',
    3, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE',
    'SWAP', 4, 'RSHIFTNUM', 24, 'MUL',
    2, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE',
    FN.MULE_PK, 'INVOKE',
  );

  // 91. MERGE_BATCH: [a_pk(4), acc(3), sel(2), batch(1), aPow(0)] -> [a_pk, acc']
  def(AFN.MERGE_BATCH,
    3, 'ROLL', HFN.MULE_RAW, 'INVOKE',
    'ROT', 'ROT', HFN.MULE_RAW, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE',
  );

  // 92. DIFF_BLOB_BATCH: [a_pk(2), blobA(1), blobB(0)] -> [a_pk, batch_pk]
  //     Computes Horner batch of (blobA[i] - blobB[i]) for all 24B EFs in blobA/blobB!
  def(AFN.DIFF_BLOB_BATCH,
    'TOALTSTACK', 'TOALTSTACK', 0,                            // alt: [blobA, blobB] | [a_pk, bAcc=0]
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
      AFN.PK24_17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      AFN.PK24_17, 'INVOKE',
      HFN.SUB_PK, 'INVOKE', AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
  );

  // 93. OUTME_DELTA: [oe_2304B] -> [outMeB_384B, deltaMeB_264B]
  //     Computes outMe = APPLY_ME_PK(cur[48..64]) and deltaMe = nxt[0..11] - outMe[0..11]
  def(AFN.OUTME_DELTA,
    'DUP', 48 * 24, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', AFN.APPLY_ME_PK, 'INVOKE',
    new Uint8Array(0), 16,
    'BEGIN', 'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    // Stack: [oe(1), outMeB(0)]
    'TUCK', 11 * 24, 'SPLIT', 'DROP',                         // [outMeB(2), oe(1), om11(0)]
    'SWAP', 64 * 24, 'SPLIT', 'NIP', 11 * 24, 'SPLIT', 'DROP', // [outMeB(2), om11(1), nxt11(0)]
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      HFN.SUB_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      3, 'ROLL', 'CAT', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', 'FROMALTSTACK',                                  // [outMeB_384B, deltaMeB_264B]
  );

  // 94. SCALE_STK: [blob_24nB(1), s_pk(0)] -> [v_0, v_1, ..., v_{n-1}] (stack-direct, ZERO PK17_TO_24/CAT!)
  def(AFN.SCALE_STK,
    'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'OVER', FN.MULE_PK, 'INVOKE',
      'SWAP', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 95. BF_K5 (Stack-direct 5-level scalar butterfly: ZERO PK17_TO_24, ZERO UNP_FWD_PK, ZERO CAT/SPLIT!):
  //     Stack in:  [v_0, v_1, ..., v_31, coeffs5_120B, scale_f]
  //     Stack out: [out_pk]
  def(AFN.BF_K5,
    'TOALTSTACK',                                             // alt: [scale_f]
    ROT_K5_REV, 128,                                          // [v0..v31, coeffs(2), rotsAll(1), rLen=128(0)]
    'BEGIN',
      'DUP', 1, 'RSHIFTNUM', 'TOALTSTACK',                    // alt: [nextLen, scale_f]
      'DUP', 3, 'RSHIFTNUM',                                  // [..., coeffs(3), rotsAll(2), rLen(1), p(0)]
      'ROT', 'ROT', 'SPLIT', 'TOALTSTACK',                    // alt: [rotsRem, nextLen, scale_f] | [..., coeffs(2), p(1), rots_s(0)]
      'ROT', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE', // alt: [cRem, rotsRem, nextLen, scale_f] | [..., v0(4), v1(3), p(2), rots_s(1), c_s(0)]
      'BEGIN',
        'SWAP', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', // alt:[rots_rem', ...] | [..., v0(4), v1(3), p(2), c_s(1), rot(0)]
        4, 'ROLL', 4, 'ROLL',                                 // [..., p(4), c_s(3), rot(2), v0(1), v1(0)]
        '2DUP', 'ADD', 'TOALTSTACK',                          // alt:[v0+v1, rots_rem', ...]
        'SWAP', FN.P_PK, 'INVOKE', 'ADD', 'SWAP', 'SUB',      // [..., p(3), c_s(2), rot(1), diff(0)]
        'SWAP', 'DUP', 1, 'NUMEQUAL', 'IF',
          'DROP', FN.CANON17, 'INVOKE',
        'ELSE',
          'MUL', FN.CANON17, 'INVOKE',
        'ENDIF',                                              // [..., p(2), c_s(1), diff_rot(0)]
        'OVER', HFN.MULE_RAW, 'INVOKE',                       // [..., p(2), c_s(1), prod(0)]
        'FROMALTSTACK', 'ADD', FN.CANON17, 'INVOKE',          // [..., p(2), c_s(1), out_m(0)]
        'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                 // alt:[out_m, out_{m+1}, ..., cRem, ...] | [..., p(2), c_s(1), rots_rem'(0)]
        'SWAP',                                               // [..., p(2), rots_rem'(1), c_s(0)]
        'OVER', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP',                                                // [p]
      'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', // [out_0..out_{p-1}]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [out_0..out_{p-1}, cRem, rotsRem, nextLen]
      'DUP', 4, 'NUMEQUAL',
    'UNTIL',
    '2DROP', 'DROP',                                          // [out_0]
    'FROMALTSTACK', 'MUL', FN.CANON17, 'INVOKE',
  );

  // 96. MAKE_CRT_COEFFS: [alphas_24KB(1), ys_24KB(0)] -> [c0_24KB, c1_24KB, c2_24KB]
  def(AFN.MAKE_CRT_COEFFS,
    new Uint8Array(0), 'TOALTSTACK',
    new Uint8Array(0), 'TOALTSTACK',
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'DUP', AFN.FROB_PK, 'INVOKE',
      'DUP', AFN.FROB_PK, 'INVOKE',
      3, 'PICK', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      2, 'PICK', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      7, 'ROLL', 'CAT', 'TOALTSTACK',
      5, 'ROLL', 'CAT', 'TOALTSTACK',
      3, 'ROLL', 'CAT', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'ROT', 'ROT', 'SWAP',
  );

  // 97. MERKLE3_PART: Shared 27-constraint 3-ary Merkle levels l=0..12 evaluator for BOTH Tree 0 & Tree 1!
  //     Uses a 5-iter CashVM loop for k=0..4 (~450 B instead of 1,281 B unrolled!)
  //     Stack in:  [a_pk, acc, oe, om5, tHalf, eq4, eq3, baseOff, g0_f, g20_f, mtTbl_288B]
  //     Stack out: [a_pk, acc']
  {
    const msb = new StackBuilder(['a1', 'acc', 'oe', 'om5', 'tHalf', 'eq4', 'eq3', 'baseOff', 'g0', 'g20', 'mtTbl']);
    msb.roll('eq4'); msb.roll('eq3'); msb.pick('baseOff');
    msb.op(3, ['eq4', 'eq3', 'e0'], AFN.GET_EQ7, 'INVOKE');
    msb.pick('tHalf'); msb.roll('e0'); msb.op(2, 'selM0', FN.MULE_PK, 'INVOKE');

    msb.roll('eq4'); msb.roll('eq3');
    msb.push('selMl', 0); msb.push('gSel', 0); msb.push('g2Sel', 0); msb.push('p3Sel', 0);
    msb.roll('baseOff'); msb.op(1, 'off', 5, 'ADD');
    msb.roll('mtTbl');
    msb.op(8, ['selMl', 'gSel', 'g2Sel', 'p3Sel'],
      'BEGIN',
        7, 'PICK', 7, 'PICK', 3, 'PICK', AFN.GET_EQ7, 'INVOKE',
        'NIP', 'NIP',
        'DUP', 7, 'ROLL', 'ADD', 'TOALTSTACK',
        'SWAP', 24, 'SPLIT', 'TOALTSTACK',
        8, 'SPLIT', 8, 'SPLIT',
        B0, 'CAT', 'BIN2NUM', 3, 'PICK', 'MUL', 5, 'ROLL', 'ADD', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', 2, 'PICK', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', 'MUL', 'ROT', 'ADD',
        'SWAP', 5, 'ADD',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        5, 'ROLL', 4, 'ROLL', 4, 'ROLL', 5, 'ROLL', 5, 'ROLL',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP',
      FN.CANON17, 'INVOKE', 'TOALTSTACK',
      FN.CANON17, 'INVOKE', 'TOALTSTACK',
      FN.CANON17, 'INVOKE', 'TOALTSTACK',
      FN.CANON17, 'INVOKE', 'TOALTSTACK',
      '2DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    for (const nm of ['selMl', 'gSel', 'g2Sel', 'p3Sel']) {
      msb.roll(nm); msb.pick('tHalf'); msb.op(2, nm, FN.MULE_PK, 'INVOKE');
    }
    msb.drop('tHalf');
    msb.pick('selM0'); msb.pick('selMl'); msb.op(2, 'selMAll', HFN.ADD_PK, 'INVOKE');

    msb.pick('oe'); msb.op(1, 'trit', 31 * 24, HFN.GET_PK17, 'INVOKE');
    msb.pick('trit'); msb.op(1, 'tm1', FN.P_PK, 'INVOKE', 'ADD', '1SUB', FN.CANON17, 'INVOKE');
    msb.pick('trit'); msb.op(1, 'tm2', FN.P_PK, 'INVOKE', 'ADD', 2, 'SUB', FN.CANON17, 'INVOKE');
    msb.pick('trit'); msb.pick('tm1'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.pick('tm2'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.pick('selMAll'); msb.op(2, 'cTrit', FN.MULE_PK, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cTrit');
    msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    msb.pick('tm1'); msb.pick('tm2'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.op(1, 'isT0', INV_2, 'MUL', FN.CANON17, 'INVOKE');
    msb.pick('trit'); msb.roll('tm2'); msb.op(1, null, FN.P_PK, 'INVOKE', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');
    msb.op(2, 'isT1', FN.MULE_PK, 'INVOKE');
    msb.pick('trit'); msb.roll('tm1'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.op(1, 'isT2', INV_2, 'MUL', FN.CANON17, 'INVOKE');

    // 5-iter CashVM loop for k = 0..4 (20 constraints!)
    // Fixed stack inside loop: [oe(9), om5(8), selMAll(7), selMl(6), isT0(5), isT1(4), isT2(3), k24(2), a1(1), acc(0)]
    msb.pick('oe'); msb.roll('om5'); msb.pick('selMAll'); msb.pick('selMl');
    msb.pick('isT0'); msb.pick('isT1'); msb.pick('isT2');
    msb.push(null, 0); msb.roll('a1'); msb.roll('acc');
    msb.op(10, ['a1', 'acc'],
      'BEGIN',
        // Compute hW = canon(selMAll*om5[k24] + selMl*oe[384+k24]) -> save on altstack!
        8, 'PICK', 3, 'PICK', HFN.GET_PK17, 'INVOKE',
        8, 'PICK', HFN.MULE_RAW, 'INVOKE',
        10, 'PICK', 4, 'PICK', 16 * 24, 'ADD', HFN.GET_PK17, 'INVOKE',
        8, 'PICK', HFN.MULE_RAW, 'INVOKE',
        'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',            // alt: [hW]
        // c0 = isT0 * (selMAll * n0k - hW); save n0k on altstack too for c3!
        9, 'PICK', 3, 'PICK', 64 * 24, 'ADD', HFN.GET_PK17, 'INVOKE', // [..., a1(2), acc(1), n0k(0)]
        'DUP', 'TOALTSTACK',                                  // alt: [n0k, hW]
        8, 'PICK', FN.MULE_PK, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', // [..., sel*n0k(1), hW(0)] | alt: [n0k, hW]
        HFN.SUB_PK, 'INVOKE', 6, 'PICK', HFN.MULE_RAW, 'INVOKE',
        AFN.H_STEP, 'INVOKE',                                 // [..., a1(1), acc'(0)]
        // c1 = isT1 * (selMAll * n5k - hW)
        9, 'PICK', 3, 'PICK', 69 * 24, 'ADD', HFN.GET_PK17, 'INVOKE',
        8, 'PICK', FN.MULE_PK, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
        HFN.SUB_PK, 'INVOKE', 5, 'PICK', HFN.MULE_RAW, 'INVOKE',
        AFN.H_STEP, 'INVOKE',
        // c2 = isT2 * (selMAll * n10k - hW) (consumes hW!)
        9, 'PICK', 3, 'PICK', 74 * 24, 'ADD', HFN.GET_PK17, 'INVOKE',
        8, 'PICK', FN.MULE_PK, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // alt: [n0k] | [..., sel*n10k, hW]
        HFN.SUB_PK, 'INVOKE', 4, 'PICK', HFN.MULE_RAW, 'INVOKE',
        AFN.H_STEP, 'INVOKE',
        // c3 = selMAll * (n16k - n0k) (consumes n0k!)
        9, 'PICK', 3, 'PICK', 80 * 24, 'ADD', HFN.GET_PK17, 'INVOKE',
        'FROMALTSTACK', HFN.SUB_PK, 'INVOKE',
        8, 'PICK', HFN.MULE_RAW, 'INVOKE',
        AFN.H_STEP, 'INVOKE',
        // k24 += 24; loop until k24 == 120
        'ROT', 24, 'ADD', 'DUP', 120, 'NUMEQUAL', 'TOALTSTACK', 'ROT', 'ROT', 'FROMALTSTACK',
      'UNTIL',
      // Stack: [oe(9), om5(8), selMAll(7), selMl(6), isT0(5), isT1(4), isT2(3), 120(2), a1(1), acc(0)]
      'TOALTSTACK', 'TOALTSTACK',
      '2DROP', '2DROP', '2DROP', '2DROP',
      'FROMALTSTACK', 'FROMALTSTACK',                         // [a1, acc]
    );

    // nxt[15] - DOMAIN_NODE_3, nxt[24] - cur[24], y_acc/idx_acc (6 constraints -> 1 + 20 + 6 = 27!)
    msb.pick('oe'); msb.op(1, null, (64 + 15) * 24, HFN.GET_PK17, 'INVOKE', DOMAIN_NODE_3, HFN.SUB_PK, 'INVOKE');
    msb.pick('selMAll'); msb.op(2, 'cd15', HFN.MULE_RAW, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cd15'); msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    msb.pick('oe'); msb.op(1, null, (64 + 24) * 24, HFN.GET_PK17, 'INVOKE');
    msb.pick('oe'); msb.op(1, null, 24 * 24, HFN.GET_PK17, 'INVOKE');
    msb.op(2, null, HFN.SUB_PK, 'INVOKE');
    msb.roll('selMAll'); msb.op(2, 'cy0', HFN.MULE_RAW, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cy0'); msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    msb.pick('isT0');
    msb.pick('isT1'); msb.roll('g0'); msb.op(2, null, 'MUL'); msb.op(2, null, 'ADD');
    msb.pick('isT2'); msb.roll('g20'); msb.op(2, null, 'MUL'); msb.op(2, 'fac0', 'ADD', FN.CANON17, 'INVOKE');
    msb.pick('oe'); msb.op(1, 'n25', (64 + 25) * 24, HFN.GET_PK17, 'INVOKE');
    msb.pick('oe'); msb.op(1, 'n26', (64 + 26) * 24, HFN.GET_PK17, 'INVOKE');
    msb.pick('oe'); msb.op(1, 'c25', 25 * 24, HFN.GET_PK17, 'INVOKE');
    msb.roll('oe'); msb.op(1, 'c26', 26 * 24, HFN.GET_PK17, 'INVOKE');

    msb.pick('n25'); msb.roll('fac0'); msb.op(2, null, HFN.SUB_PK, 'INVOKE');
    msb.pick('selM0'); msb.op(2, 'cm0a', HFN.MULE_RAW, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cm0a'); msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    msb.pick('n26'); msb.pick('trit'); msb.op(2, null, HFN.SUB_PK, 'INVOKE');
    msb.roll('selM0'); msb.op(2, 'cm0b', HFN.MULE_RAW, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cm0b'); msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    msb.roll('isT0'); msb.pick('selMl'); msb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    msb.roll('isT1'); msb.roll('gSel'); msb.op(2, null, HFN.MULE_RAW, 'INVOKE'); msb.op(2, null, 'ADD');
    msb.roll('isT2'); msb.roll('g2Sel'); msb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    msb.op(2, 'facLW', 'ADD', FN.CANON17, 'INVOKE');

    msb.roll('n25'); msb.pick('selMl'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.roll('c25'); msb.roll('facLW'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.op(2, 'cmlA', HFN.SUB_PK, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cmlA'); msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    msb.roll('n26'); msb.roll('c26'); msb.op(2, null, HFN.SUB_PK, 'INVOKE');
    msb.roll('selMl'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.roll('p3Sel'); msb.roll('trit'); msb.op(2, null, FN.MULE_PK, 'INVOKE');
    msb.op(2, 'cmlB', HFN.SUB_PK, 'INVOKE');
    msb.roll('a1'); msb.roll('acc'); msb.roll('cmlB'); msb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE');

    if (msb.frame.length !== 2) throw new Error(`MERKLE3_PART leftover: [${msb.frame.join(', ')}]`);
    def(AFN.MERKLE3_PART, ...msb.finish());
  }

  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 69), ...rangeIds(70, 97), ...rangeIds(98, 127),
    ...rangeIds(-55, -2), ...rangeIds(-127, -80),
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...reservedIds,
  ]);
  const frozenOrigIds = new Set([
    AFN.SBOX7_PK, AFN.SUM_EQ7_GROUPS, AFN.BIAS64_PK, AFN.H_STEP, AFN.H_E3,
    AFN.CRT_FWD, AFN.CRT_INV, AFN.FROB_PK, AFN.M4_PK, AFN.APPLY_MI_RAW, AFN.E3_IN_MUL, AFN.POW_PK,
    AFN.GET_EQ7, AFN.MERGE_BATCH, AFN.DIFF_BLOB_BATCH, AFN.OUTME_DELTA, AFN.SCALE_STK, AFN.BF_K5, AFN.MAKE_CRT_COEFFS, AFN.MERKLE3_PART, AFN.PK24_17,
  ]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}
