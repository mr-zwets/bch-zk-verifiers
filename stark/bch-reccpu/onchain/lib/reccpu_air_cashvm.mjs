// Real Compacted CashVM (BCH-2026) Evaluator for `BCH-RecCPU` 64-Column Algebraic AIR + 4-Frac GKR Leaf:
//   - 100% bit-exact with `reccpu_air_spec.mjs::evalRecCpuCombined` (`239` constraints) on all Goldilocks^3 points!
//   - Superoptimized v8 for BCH-2026 `bchStdPatched` & `bchConsPatched` (`<= 7,000 B` cmp, `<= 6.5M` ops / `< 84%`):
//       * Interleaved runtime `H_PUSH` closure (ZERO `3 ROLL` / `ROT` -> `-590` ops × 117 = `-69k` ops!)
//       * Zero-`CANON17` `APPLY_ME_RAW` for `M_E(T)` + zero-`CANON17` `APPLY_ME_INV_NEG_RAW` (`NEG_INV_175 = P - INV_175`,
//         60-bit -> `8.4*P^2 < 2^132`, `4*P_PK` computed once, ZERO `32 × CANON17` in Group 2!)
//       * Group 2b `anyPerm` (2x-unrolled) reuses Group 2's `mi[0..15] = -M_E^{-1}(S_next)` (ZERO extra `APPLY_ME`!)
//       * Reversed 9-byte pre-signed `RC_FULL_LO/HI` (single loop, ZERO `B0 CAT`, ZERO post-SPLIT `SWAP`!)
//       * Unrolled `CANON4_ALT`/`CANON3_ALT` + `PART_RAW`/`RAW4`/`HI7`/`HI12` + 12+3 split SM loop
//       * Inlined `MULE_PK` in `SBOX7_PK` + inlined `CANON17` in `FOLD5_C`/`RC4_COMB_ADD`/`APPLY_MI_RAW` + inline `SUB_R`/`OM_R`
//       * Zero-`BIAS64` fused `E3_MUL_DOT3` + unified `R0..R7`/`DM`/`OP_ROT_6`/`RAM`/`PUB/RNG/TBL`/`HALT/PC/SCALARS`
//
// Calling convention (`entryId = 98`):
//   Stack in:  [r_zc(24*L B), r_leaf(24*L B), col(1536 B), nxt(768 B), chals(96 B)]
//              where chals = alphaAir || gamma || beta || lam (4 x 24 B)
//   Stack out: [airV_24B || leafEqComb_24B] (48 B, where leafEqComb = eq(r_leaf, r_zc) * (P + lam * Q))
import {asm} from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import {P, INV_2, fSub} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {FN, SHL, SL, P_PACKED} from '../../../recursive-rv32im/onchain/lib/kernels.mjs';
import {HFN, StackBuilder} from '../../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {compactProgram} from '../../../recursive-rv32im/onchain/lib/compact.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  MULE_PK as IR_MULE_PK, CANON17 as IR_CANON17, UNPK_SK as IR_UNPK_SK,
} from '../../../cashir/kernels/whir_kernels.mjs';
import {
  COL, R_P, BOOT_RATE, N_ROM, DOMAIN_ROM, INV_175, INV_40959,
  RC_INIT, RC_INT, RC_FINAL,
} from './reccpu_air_spec.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const NEG_INV_175 = P - INV_175;         // 60-bit scalar! 245 * P * NEG_INV_175 = 8.4 * P^2 < 2^132!
const P2_PK = 2n * P_PACKED;             // 2*P_PACKED for hot 25x PART_STEP (-12.1k ops vs FN.P_PK DUP ADD!)

const u64le9 = (v) => {
  const b = Buffer.alloc(9);
  b.writeBigUInt64LE(BigInt(v), 0);
  return b; // byte 8 = 0x00 -> unsigned positive ScriptNum for direct BIN2NUM (ZERO B0 CAT!)
};

const pack1 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', Z9, 'SWAP', 'CAT', 'CAT',
  Z9, 'SWAP', 'CAT', 'CAT', 'BIN2NUM',
];

const encMinPush = [
  'SIZE', 'NOT', 'IF',
    'DROP', Uint8Array.of(0),
  'ELSE',
    'SIZE', 1, 'NUMEQUAL', 'OVER', 16, 'LESSTHANOREQUAL', 'BOOLAND', 'IF',
      0x50, 'ADD', 1, 'NUM2BIN',
    'ELSE',
      'SIZE', 1, 'NUM2BIN', 'SWAP', 'CAT',
    'ENDIF',
  'ENDIF',
];

// Reversed [c3, c2, c1, c0] pre-signed 9-byte Affine 3-MUL RC_FULL blobs (2 x 576 B halves -> ZERO B0 CAT & ZERO post-SPLIT SWAP!):
const mkRcFullHalf = (startLane, endLane) => Uint8Array.from(Buffer.concat(
  Array.from({length: endLane - startLane}, (_, k) => {
    const i = startLane + k;
    const a3 = RC_FINAL[2][i], b3 = RC_FINAL[3][i];
    return Buffer.concat([
      u64le9(a3), u64le9(fSub(RC_FINAL[0][i], a3)), u64le9(fSub(RC_INIT[2][i], a3)), u64le9(fSub(RC_INIT[0][i], a3)),
      u64le9(b3), u64le9(fSub(RC_FINAL[1][i], b3)), u64le9(fSub(RC_INIT[3][i], b3)), u64le9(fSub(RC_INIT[1][i], b3)),
    ]);
  }),
));
const RC_FULL_LO = mkRcFullHalf(0, 8);   // 576 B
const RC_FULL_HI = mkRcFullHalf(8, 16);  // 576 B
const RC_INT25_BLOB = Uint8Array.from(Buffer.concat(RC_INT.slice(0, R_P - 1).map(u64le9))); // 225 B

const MULE_PK_BYTES = compileFn(IR_MULE_PK, {}).bytecode;
const CANON17_BYTES = compileFn(IR_CANON17, {}).bytecode;

// Minimal core defs required by IN 3 (`BCH-RecCPU` AIR + Fused Leaf/EQ):
export function buildRecCpuCoreDefs() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defIR = (id, irFn) => defs.push(asm(compileFn(irFn, {}).bytecode, id, 'DEFINE'));

  defIR(FN.UNPK_SK, IR_UNPK_SK);
  defIR(FN.CANON17, IR_CANON17);
  defIR(FN.MULE_PK, IR_MULE_PK);
  def(FN.P_PK, P_PACKED);

  def(FN.COLSK,
    'DUP', SHL, 'LSHIFTNUM', 2, 'PICK', 'ADD', SHL, 'LSHIFTNUM', 3, 'PICK', 'ADD', 'TOALTSTACK',
    7, 'MUL', P, 'MOD',
    'OVER', SHL, 'LSHIFTNUM', 3, 'PICK', 'ADD', SHL, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK',
    'ROT', SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'SWAP', 7, 'MUL', P, 'MOD', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
  );
  def(HFN.UNPF_FAST,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
  );
  def(HFN.PK17_TO_24,
    51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  );
  def(HFN.MULE_RAW,
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
  );
  def(HFN.SUB_PK, 'SWAP', FN.P_PK, 'INVOKE', 'ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');
  def(HFN.ADD_PK, 'ADD', FN.CANON17, 'INVOKE');
  def(HFN.ONE_M_PK, FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');

  // Generic Goldilocks^3 field/vector kernels shared across IN 1..3 (zero AIR-specific logic!):
  //   58 = PACK1 (24B -> 17B packed EF), 59 = FOLD5_C (5-limb -> canon EF), 60 = FOLD5_BIG (wide 5-limb -> canon EF)
  //   61 = UNP24_2 (48kB EF vector unpack), 62 = EQ_BIT (eq(r_z, r_l) bit accumulator)
  def(58, ...pack1);
  defs.push(asm(Uint8Array.from([
    ...asm(5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD'),
    ...CANON17_BYTES,
  ]), 59, 'DEFINE'));
  def(60,
    5 * SL, 'NUM2BIN',
    SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 3, 'ROLL', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', 7, 'MUL', 'ROT', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD',
    SHL, 'LSHIFTNUM', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ADD',
    SHL, 'LSHIFTNUM', 'ADD',
  );
  def(61,
    'BEGIN',
      24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
      24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );
  def(62,
    '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
    'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
    FN.MULE_PK, 'INVOKE',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}

// Local helper IDs inside buildRecCpuAirBlob (disjoint from coreDefs 0..62!)
const RFN = {
  PACK1: 58,      // defined in coreDefs
  FOLD5_C: 59,    // defined in coreDefs
  FOLD5_BIG: 60,  // defined in coreDefs
  UNP24_2: 61,    // defined in coreDefs
  EQ_BIT: 62,     // defined in coreDefs
  SBOX7_PK: 70,
  M4_PK: 71,
  APPLY_ME_RAW: 72,
  APPLY_ME_INV_NEG_RAW: 73,
  PART_STEP: 74,
  CANON4_ALT: 75,
  CANON3_ALT: 69,
  E3_MUL_DOT3: 76,
  COL_SUM4: 77,
  RAW4: 78,
  HI7: 79,
  HI12: 67,
  RC4_COMB_ADD: 83,
  M_BLK_CC: 84,
  BUILD_D5: 85,
  BOOL_LOOP: 86,
  ENC_MIN: 87,
  COMB4_GEN: 88,
  B5_ZERO3: 89,
  M_ADD_CC: 90,
  MI_INV_SM_STK: 91,
  M4_INV_NEG_RAW: 92,
  COPY16: 93,
  B5_DOT3: 94,
  B5_ZERO4: 95,
  B5_DIFF4: 96,
  FUSED_IND: 97,
  UNP384: 65,
  UNP768: 64,
};

export function buildRecCpuAirBlob({
  romHash,
  logRows = 15,
  nRom = N_ROM,
  compact = true,
  reservedIds = new Set(),
  entryId = 98,
} = {}) {
  if (!romHash || romHash.length !== 5) throw new Error('buildRecCpuAirBlob requires romHash[5]');
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defRaw = (id, bodyBytes) => defs.push(asm(bodyBytes, id, 'DEFINE'));

  const hPushId = !reservedIds.has(0) ? 0 : 124;

  // 65 & 64. UNP384 + UNP768 (-60 B total on col/nxt unpack!)
  def(RFN.UNP384,
    192, 'SPLIT', 'TOALTSTACK', RFN.UNP24_2, 'INVOKE',
    'FROMALTSTACK', RFN.UNP24_2, 'INVOKE',
  );
  def(RFN.UNP768,
    384, 'SPLIT', 'TOALTSTACK', RFN.UNP384, 'INVOKE',
    'FROMALTSTACK', RFN.UNP384, 'INVOKE',
  );

  // 93. COPY16: [d0] -> [v_0..v_15]
  def(RFN.COPY16,
    '1ADD', 16,
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      'DUP', 'PICK', 'SWAP',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL', '2DROP',
  );

  // 70. SBOX7_PK (inlined MULE_PK! Eliminates 174 hot OP_INVOKEs = -35k ops!)
  defRaw(RFN.SBOX7_PK, Uint8Array.from([
    ...asm('DUP', 'DUP'), ...MULE_PK_BYTES,
    ...asm('DUP', 'DUP'), ...MULE_PK_BYTES,
    ...asm('ROT', 'ROT'), ...MULE_PK_BYTES,
    ...asm('MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD'),
  ]));

  // 71. M4_PK: [x0, x1, x2, x3] -> [r0, r1, r2, r3] (< 7*P each)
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
    def(RFN.M4_PK, ...sb.finish());
  }

  // 77. COL_SUM4 (21 B shared by APPLY_ME_RAW & APPLY_ME_INV_NEG_RAW -> -95 B!): [v0..v15] -> [v0..v15, sum0..sum3]
  def(RFN.COL_SUM4,
    4, 'BEGIN',
      16, 'PICK', 13, 'PICK', 'ADD', 9, 'PICK', 'ADD', 5, 'PICK', 'ADD',
      'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',
  );

  // 72. APPLY_ME_RAW (compact 2-loop + COL_SUM4): [s0..s15 (< P)] -> [me0..me15 (< 35*P)]
  def(RFN.APPLY_ME_RAW,
    4, 'BEGIN',
      '1SUB', 'TOALTSTACK',
      RFN.M4_PK, 'INVOKE',
      'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'NOT',
    'UNTIL', 'DROP',
    ...Array(16).fill('FROMALTSTACK'),
    RFN.COL_SUM4, 'INVOKE',
    4, 'BEGIN',
      '1SUB',
      5, 'ROLL', 2, 'PICK', 'ADD', 'TOALTSTACK',
      5, 'ROLL', 3, 'PICK', 'ADD', 'TOALTSTACK',
      5, 'ROLL', 4, 'PICK', 'ADD', 'TOALTSTACK',
      5, 'ROLL', 5, 'PICK', 'ADD', 'TOALTSTACK',
      'DUP', 'NOT',
    'UNTIL', '2DROP', '2DROP', 'DROP',
    ...Array(16).fill('FROMALTSTACK'),
  );

  // 92. M4_INV_NEG_RAW (67 B vs 103 B via FN.P_PK 100 MUL -> -36 B!): [w0..w3] -> [u0_neg..u3_neg]
  def(RFN.M4_INV_NEG_RAW,
    FN.P_PK, 'INVOKE', 100, 'MUL', 4,
    'BEGIN',
      2, 'PICK', 17, 'MUL',
      5, 'PICK', 3, 'MUL', 'ADD',
      2, 'PICK', 'ADD',
      6, 'PICK', 2, 'LSHIFTNUM', 'SUB',
      4, 'PICK', 11, 'MUL', 'SUB', NEG_INV_175, 'MUL', 'TOALTSTACK',
      5, 'ROLL', 'ROT', 'ROT',
      '1SUB', 'DUP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', '2SWAP', 'SWAP',
  );

  // 73. APPLY_ME_INV_NEG_RAW (uses COL_SUM4 -> -45 B!): [y0..y15] -> [-M_E^{-1}(y)_0..15]
  def(RFN.APPLY_ME_INV_NEG_RAW,
    RFN.COL_SUM4, 'INVOKE',
    FN.P_PK, 'INVOKE', 2, 'LSHIFTNUM', 4,
    'BEGIN',
      '1SUB',
      9, 'ROLL', 5, 'MUL', 2, 'PICK', 'ADD', 6, 'PICK', 'SUB',
      9, 'ROLL', 5, 'MUL', 3, 'PICK', 'ADD', 6, 'PICK', 'SUB',
      9, 'ROLL', 5, 'MUL', 4, 'PICK', 'ADD', 6, 'PICK', 'SUB',
      9, 'ROLL', 5, 'MUL', 5, 'PICK', 'ADD', 6, 'PICK', 'SUB',
      RFN.M4_INV_NEG_RAW, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'DUP', 'NOT',
    'UNTIL', '2DROP', '2DROP', '2DROP',
    ...Array(16).fill('FROMALTSTACK'),
  );

  // 74. Fused PART_STEP (PART_SBOX + APPLY_MI_RAW inlined -> eliminates 46 OP_INVOKEs = -9.2k ops & -25 B!)
  {
    const sbox = [
      9, 'SPLIT', 'SWAP', 'BIN2NUM',
      3, 'ROLL', 'ADD', RFN.SBOX7_PK, 'INVOKE',
      2, 'PICK', 'PICK',
      'TUCK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', hPushId, 'INVOKE',
      'SWAP', 'TOALTSTACK',
      'SWAP', '1SUB', 'TOALTSTACK',
    ];
    const pre = ['DUP'];
    for (let d = 2; d <= 16; d++) pre.push(d, 'PICK', 'ADD');
    const post = [
      'SWAP', 'DUP', 'ADD', 'OVER', 'SWAP', 'SUB',
      P2_PK, 'ADD', 'TOALTSTACK',
    ];
    for (let i = 15; i >= 2; i--) post.push('SWAP', i - 1, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK');
    post.push('ADD');
    for (let i = 0; i < 15; i++) post.push('FROMALTSTACK');
    defRaw(RFN.PART_STEP, Uint8Array.from([...asm(...sbox, ...pre), ...CANON17_BYTES, ...asm(...post)]));
  }

  // 75 & 69. Unrolled CANON4_ALT & CANON3_ALT
  def(RFN.CANON4_ALT,
    FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
  );
  def(RFN.CANON3_ALT,
    FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    FN.CANON17, 'INVOKE', 'TOALTSTACK',
  );

  // 78, 79, 67. Compact Group 3 partial-round schedulers (direct PART_STEP -> ZERO PART_RAW wrapper!)
  def(RFN.RAW4,
    RFN.PART_STEP, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK',
    RFN.PART_STEP, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK',
    RFN.PART_STEP, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK',
    RFN.PART_STEP, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  def(RFN.HI7,
    RFN.PART_STEP, 'INVOKE',
    'TOALTSTACK', RFN.CANON4_ALT, 'INVOKE', RFN.CANON3_ALT, 'INVOKE',
    ...Array(10).fill('FROMALTSTACK'),
  );
  def(RFN.HI12,
    RFN.PART_STEP, 'INVOKE',
    'TOALTSTACK', RFN.CANON4_ALT, 'INVOKE', RFN.CANON4_ALT, 'INVOKE', RFN.CANON4_ALT, 'INVOKE',
    ...Array(15).fill('FROMALTSTACK'),
  );

  // 85. BUILD_D5 (24 B, shared by Leaf d1 & d2 -> -40 B!): [g4, g3, g2, g1, g0, d0, tag12] -> [canon(tag12 + sum g_i*c_i)]
  def(RFN.BUILD_D5,
    5, 'BEGIN',
      '1SUB', 'TOALTSTACK',
      'ROT', 2, 'PICK', 'PICK', 'MUL', 'ADD',
      'SWAP', 2, 'SUB', 'SWAP',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'NIP',
    RFN.FOLD5_C, 'INVOKE',
  );

  // 91. MI_INV_SM_STK: [dNxt0] -> [sSm(canon), u0(canon)]
  def(RFN.MI_INV_SM_STK,
    'DUP', '1ADD', 'PICK', 'DUP', 'TOALTSTACK',
    13, 'LSHIFTNUM', FN.P_PK, 'INVOKE', 13, 'LSHIFTNUM', 'SWAP', 'SUB',
    'SWAP', '1SUB', 'SWAP', 14,
    'BEGIN',
      2, 'PICK', 3, 'ADD', 'PICK',
      'OVER', 'LSHIFTNUM', 'ROT', 'ADD',
      'ROT', '1SUB', 'ROT', 'ROT', 'SWAP',
      '1SUB', 'DUP', -1, 'NUMEQUAL',
    'UNTIL',
    'DROP', 'NIP',
    FN.CANON17, 'INVOKE', INV_40959, 'MUL', FN.CANON17, 'INVOKE',
    'DUP', 'FROMALTSTACK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', INV_2, 'MUL', FN.CANON17, 'INVOKE',
  );

  // 76. E3_MUL_DOT3_H (3-MUL bilinear identity!!): [a0..a2(<2P), b0..b2(<P), p2, p1] -> [hB, hAB]
  //     h(a*b) = a0*(b0*p2 + b1*p1 + b2) + a1*(b0*p1 + b1 + 7*b2*p2) + a2*(b0 + 7*(b1*p2 + b2*p1))
  //     Returns BOTH hB = h(b) (FREE!) and hAB = h(a*b), saving ~62k ops & -75 B vs Karatsuba E3_MUL!
  {
    const kb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2', 'p2', 'p1']);
    // u0 = hB = canon(b0*p2 + b1*p1 + b2)
    kb.pick('b0'); kb.pick('p2'); kb.op(2, null, 'MUL');
    kb.pick('b1'); kb.pick('p1'); kb.op(3, null, 'MUL', 'ADD');
    kb.pick('b2'); kb.op(2, 'u0', 'ADD', RFN.FOLD5_C, 'INVOKE');
    // u1 = canon(b0*p1 + b1 + 7*b2*p2) (sum K = 8 <= 8 -> FOLD5_C!)
    kb.pick('b0'); kb.pick('p1'); kb.op(2, null, 'MUL');
    kb.pick('b2'); kb.pick('p2'); kb.op(3, null, 'MUL', 7, 'MUL', 'ADD');
    kb.pick('b1'); kb.op(2, 'u1', 'ADD', RFN.FOLD5_C, 'INVOKE');
    // u2 = canon(b0 + 7*(b1*p2 + b2*p1))
    kb.roll('b1'); kb.roll('p2'); kb.op(2, null, 'MUL');
    kb.roll('b2'); kb.roll('p1'); kb.op(3, null, 'MUL', 'ADD', 7, 'MUL');
    kb.roll('b0'); kb.op(2, 'u2', 'ADD', RFN.FOLD5_BIG, 'INVOKE');
    // hAB = canon(a0*u0 + a1*u1 + a2*u2)
    kb.roll('a0'); kb.pick('u0'); kb.op(2, null, 'MUL');
    kb.roll('a1'); kb.roll('u1'); kb.op(3, null, 'MUL', 'ADD');
    kb.roll('a2'); kb.roll('u2'); kb.op(3, 'hAB', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    def(RFN.E3_MUL_DOT3, ...kb.finish());
  }

  // 83. RC4_COMB_ADD (reversed [c3,c2,c1,c0] 9-byte -> ZERO B0 CAT, ZERO post-SPLIT SWAP, inlined CANON17!)
  defRaw(RFN.RC4_COMB_ADD, Uint8Array.from([
    ...asm(
      27, 'SPLIT', 'BIN2NUM', 7, 'PICK', 'MUL',
      'SWAP', 18, 'SPLIT', 'BIN2NUM', 7, 'PICK', 'MUL', 'ROT', 'ADD',
      'SWAP', 9, 'SPLIT', 'BIN2NUM', 6, 'PICK', 'MUL', 'ROT', 'ADD',
      'SWAP', 'BIN2NUM', 'ADD',
      'ADD',
    ),
    ...CANON17_BYTES,
  ]));

  def(RFN.M_BLK_CC, 'MUL', 'ROT', 'ROT', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
  def(RFN.M_ADD_CC, 'ROT', 'ROT', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

  // 86. BOOL_LOOP (hoisted P_PK-1, x*(x + P - 1) -> -12.3k ops!): [v_{k-1}..v_0, k] -> []
  def(RFN.BOOL_LOOP,
    FN.P_PK, 'INVOKE', '1SUB', 'SWAP',
    'BEGIN',
      '1SUB', 'ROT',
      'DUP', 3, 'PICK', 'ADD', 'MUL',
      5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
      hPushId, 'INVOKE',
      'DUP', 'NOT',
    'UNTIL', '2DROP',
  );

  def(RFN.ENC_MIN, ...encMinPush);

  // 88. COMB4_GEN: [m0..m3, d0..d3(<2P), lam] -> [canon(P + lam*Q)]
  {
    const cb = new StackBuilder(['m0', 'm1', 'm2', 'm3', 'd0', 'd1', 'd2', 'd3', 'lam']);
    cb.pick('d0'); cb.pick('d1'); cb.op(2, 'd01', FN.MULE_PK, 'INVOKE');
    cb.pick('d2'); cb.pick('d3'); cb.op(2, 'd23', FN.MULE_PK, 'INVOKE');
    cb.roll('m0'); cb.roll('d1'); cb.op(2, null, 'MUL');
    cb.roll('m1'); cb.roll('d0'); cb.op(3, null, 'MUL', 'ADD');
    cb.roll('lam'); cb.pick('d01'); cb.op(3, 'p01L', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    cb.roll('m2'); cb.roll('d3'); cb.op(2, null, 'MUL');
    cb.roll('m3'); cb.roll('d2'); cb.op(3, 'p23', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    cb.roll('d23'); cb.roll('p01L'); cb.op(2, null, 'MUL');
    cb.roll('d01'); cb.roll('p23'); cb.op(3, 'out', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    def(RFN.COMB4_GEN, ...cb.finish());
  }

  const buildB5Zero = (n) => {
    const ops = ['ROT'];
    for (let k = 0; k < n; k++) {
      ops.push(2, 'PICK', ...(k ? [k, 'SUB'] : []), 'PICK');
      ops.push(2, 'PICK', k + 1, 'ADD', 'PICK');
      ops.push('MUL', 'ADD');
    }
    ops.push('NIP', 'NIP');
    return ops;
  };
  def(RFN.B5_ZERO4, ...buildB5Zero(4));
  def(RFN.B5_ZERO3, ...buildB5Zero(3));
  {
    const ops = [3, 'ROLL', FN.P_PK, 'INVOKE', 'SWAP'];
    for (let k = 0; k < 4; k++) {
      const aOff = 1 - k, bOff = 2 - k;
      ops.push(4, 'PICK', ...(aOff === 1 ? ['1ADD'] : aOff === -1 ? ['1SUB'] : aOff < -1 ? [-aOff, 'SUB'] : []), 'PICK');
      ops.push(4, 'PICK', ...(bOff === 2 ? [2, 'ADD'] : bOff === 1 ? ['1ADD'] : bOff === -1 ? ['1SUB'] : []), 'PICK');
      ops.push('SUB', 2, 'PICK', 'ADD');
      ops.push(3, 'PICK', 2 + k, 'ADD', 'PICK');
      ops.push('MUL', 'ADD');
    }
    ops.push('TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK');
    def(RFN.B5_DIFF4, ...ops);
  }

  def(RFN.B5_DOT3,
    'OVER', 'PICK',
    'OVER', '1ADD', 'PICK', 'MUL',
    2, 'PICK', 'PICK',
    2, 'PICK', 3, 'ADD', 'PICK', 'MUL', 'ADD',
    'ROT', 2, 'SUB', 'PICK', 'ADD', 'NIP',
    RFN.FOLD5_C, 'INVOKE',
  );

  // 97. FUSED_IND (uses RFN.PACK1 -> -62 B!): [eqL, eq0, clk, sh, rzB, rlB] -> [eqL', eq0', clk', sh']
  def(RFN.FUSED_IND,
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', RFN.PACK1, 'INVOKE',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK', RFN.PACK1, 'INVOKE',
      'TUCK', 'SWAP',
      6, 'ROLL', 'ROT', 'ROT',
      RFN.EQ_BIT, 'INVOKE', 'TOALTSTACK',
      'DUP', 4, 'ROLL', 'SWAP', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'OVER', 'LSHIFTNUM', 'ROT', 'ADD',
      'SWAP', '1ADD',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SWAP', '2SWAP',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', '2DROP',
  );

  // ========================================================================= MAIN ENTRY (`entryId`)
  // Stack in: [rzc, rlf, col, nxt, chals]
  const sb = new StackBuilder(['rzc', 'rlf', 'col', 'nxt', 'chals']);

  const SUBR = ['SUB', FN.P_PK, 'INVOKE', 'ADD'];
  const OMR  = [FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB'];
  let hasPPk = false;
  const pickPPk = () => { if (hasPPk) sb.pick('pPk'); else sb.op(0, null, FN.P_PK, 'INVOKE'); };
  const mul  = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, FN.MULE_PK, 'INVOKE'); };
  const mulR = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.MULE_RAW, 'INVOKE'); };
  const sub  = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.SUB_PK, 'INVOKE'); };
  const subR = (a, b, out = null) => {
    sb.pick(a); sb.pick(b);
    if (hasPPk) { sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, out, 'ADD'); }
    else sb.op(2, out, ...SUBR);
  };
  const addR = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, 'ADD'); };
  const om   = (a, out = null) => {
    if (hasPPk) { sb.pick('pPk'); sb.pick(a); sb.op(2, out, 'SWAP', '1ADD', 'SWAP', 'SUB'); }
    else { sb.pick(a); sb.op(1, out, ...OMR); }
  };
  const C    = (idx) => `c${idx}`;
  const N    = (idx) => `n${idx}`;

  let accIsCanon = true;
  const pushH = () => { sb.op(1, [], hPushId, 'INVOKE'); accIsCanon = false; };
  const popAccCanon = () => {
    sb.push(null, 'FROMALTSTACK');
    if (!accIsCanon) sb.op(1, null, FN.CANON17, 'INVOKE');
  };

  const pushAPow = (m) => {
    if (m <= 11) { sb.pick(`p${m}`); return; }
    if (m === 16) { sb.pick('a16'); return; }
    if (m === 32) { sb.pick('a32'); return; }
    const parts = [];
    let rem = m;
    if (rem >= 32) { parts.push('a32'); rem -= 32; }
    if (rem >= 16) { parts.push('a16'); rem -= 16; }
    if (rem >= 11) { parts.push('p11'); rem -= 11; }
    if (rem > 0)   { parts.push(`p${rem}`); }
    sb.pick(parts[0]);
    for (let i = 1; i < parts.length; i++) {
      sb.pick(parts[i]); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    }
  };

  const mergeCanonSub = (m, flagExpr = null) => {
    sb.renameTop(1, ['_sub']);
    popAccCanon();
    pushAPow(m);
    if (flagExpr === null) {
      sb.roll('_sub');
      sb.op(3, [], RFN.M_ADD_CC, 'INVOKE', 'TOALTSTACK');
    } else {
      if (typeof flagExpr === 'string') sb.pick(flagExpr);
      else flagExpr();
      sb.roll('_sub');
      sb.op(4, [], RFN.M_BLK_CC, 'INVOKE', 'TOALTSTACK');
    }
    accIsCanon = true;
  };

  const combineSub = (mB) => {
    sb.renameTop(2, ['_sA', '_sB']);
    sb.roll('_sA');
    pushAPow(mB);
    sb.roll('_sB');
    sb.op(3, null, RFN.M_ADD_CC, 'INVOKE');
  };

  const beginSub = (saveName = 'accS') => {
    popAccCanon();
    sb.renameTop(1, [saveName]);
    sb.emit(0, 'TOALTSTACK');
    accIsCanon = true;
  };
  const endSubMerge = (m, flagExpr, saveName = 'accS') => {
    sb.roll(saveName);
    pushAPow(m);
    if (typeof flagExpr === 'string') sb.pick(flagExpr);
    else flagExpr();
    sb.push(null, 'FROMALTSTACK');
    if (!accIsCanon) sb.op(1, null, FN.CANON17, 'INVOKE');
    sb.op(4, [], RFN.M_BLK_CC, 'INVOKE', 'TOALTSTACK');
    accIsCanon = true;
  };

  const b5Term = (pIdx) => {
    if (pIdx === 0) sb.op(2, null, 'ADD');
    else { sb.pick(`p${pIdx}`); sb.op(3, null, 'MUL', 'ADD'); }
  };

  const b5Zero = (startName, pIdx, n) => {
    const m = startName.match(/^([cn])(\d+)$/);
    const prefix = m[1], base = Number(m[2]);
    let off = 0, rem = n;
    while (rem >= 4) {
      const dV = sb.depth(`${prefix}${base + off}`) + 2;
      const dP = sb.depth(`p${pIdx - off}`) + 2;
      sb.push(null, dV); sb.push(null, dP);
      sb.op(3, null, RFN.B5_ZERO4, 'INVOKE');
      off += 4; rem -= 4;
    }
    if (rem === 3) {
      const dV = sb.depth(`${prefix}${base + off}`) + 2;
      const dP = sb.depth(`p${pIdx - off}`) + 2;
      sb.push(null, dV); sb.push(null, dP);
      sb.op(3, null, RFN.B5_ZERO3, 'INVOKE');
    } else {
      for (let k = 0; k < rem; k++) {
        sb.pick(`${prefix}${base + off + k}`);
        b5Term(pIdx - off - k);
      }
    }
  };

  const b5Diff = (startA, startB, pIdx, n) => {
    const mA = startA.match(/^([cn])(\d+)$/);
    const mB = startB.match(/^([cn])(\d+)$/);
    const pA = mA[1], bA = Number(mA[2]);
    const pB = mB[1], bB = Number(mB[2]);
    let off = 0, rem = n;
    while (rem >= 4) {
      const dA = sb.depth(`${pA}${bA + off}`) + 3;
      const dB = sb.depth(`${pB}${bB + off}`) + 3;
      const dP = sb.depth(`p${pIdx - off}`) + 3;
      sb.push(null, dA); sb.push(null, dB); sb.push(null, dP);
      sb.op(4, null, RFN.B5_DIFF4, 'INVOKE');
      off += 4; rem -= 4;
    }
    for (let k = 0; k < rem; k++) {
      subR(`${pA}${bA + off + k}`, `${pB}${bB + off + k}`);
      b5Term(pIdx - off - k);
    }
  };

  const b5Dot3 = (startName, outName = null) => {
    const dV = sb.depth(startName) + 2;
    const dP = sb.depth('p2') + 2;
    sb.push(null, dV); sb.push(null, dP);
    sb.op(2, outName, RFN.B5_DOT3, 'INVOKE');
  };
  const emitBoolLoop = (vars) => {
    for (let i = vars.length - 1; i >= 0; i--) sb.pick(vars[i]);
    sb.push(null, vars.length);
    sb.op(vars.length + 1, [], RFN.BOOL_LOOP, 'INVOKE');
    accIsCanon = false;
  };

  // ---------------- 1. Unpack chals & Single-eq0 Fused Row Indicators + eq(r_leaf, r_zc) ----------------
  sb.roll('chals');
  sb.op(1, ['al24', 'gam', 'bet', 'lam'],
    24, 'SPLIT', 'SWAP', 'TOALTSTACK',
    24, 'SPLIT', 'TOALTSTACK', RFN.PACK1, 'INVOKE', 'FROMALTSTACK',
    RFN.UNP24_2, 'INVOKE',
    'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
  );

  sb.roll('rzc');
  sb.op(1, ['rz0', 'rzLo9', 'r10', 'r11', 'rzHi'],
    24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP',
    216, 'SPLIT',
    24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP',
    24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP',
  );
  sb.roll('rlf');
  sb.op(1, ['rl0', 'rlLo9', 'rl10', 'rl11', 'rlHi'],
    24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP',
    216, 'SPLIT',
    24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP',
    24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP',
  );

  sb.pick('rz0'); sb.roll('rl0');
  sb.op(2, 'eqL',
    '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
    'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD', FN.CANON17, 'INVOKE',
  );
  om('rz0', 'lo10_0'); // < 2*P! (ZERO CANON17!)
  sb.roll('rz0'); sb.renameTop(1, ['clk']);
  sb.push('sh', 1);
  sb.roll('rzLo9'); sb.roll('rlLo9');
  sb.op(6, ['eqL', 'lo10_0', 'clk', 'sh'], RFN.FUSED_IND, 'INVOKE');
  sb.drop('sh');

  sb.roll('eqL'); sb.pick('r10'); sb.roll('rl10'); sb.op(3, 'eqL', RFN.EQ_BIT, 'INVOKE');
  sb.roll('eqL'); sb.pick('r11'); sb.roll('rl11'); sb.op(3, 'eqL', RFN.EQ_BIT, 'INVOKE');
  sb.roll('clk'); sb.pick('r10'); sb.op(2, null, 10, 'LSHIFTNUM', 'ADD');
  sb.pick('r11'); sb.op(2, 'clk', 11, 'LSHIFTNUM', 'ADD');

  if (logRows > 12) {
    sb.roll('rzHi'); sb.op(1, ['rz12', 'rzHiRest'], 24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP');
    sb.roll('rlHi'); sb.op(1, ['rl12', 'rlHiRest'], 24, 'SPLIT', 'SWAP', RFN.PACK1, 'INVOKE', 'SWAP');
    sb.roll('eqL'); sb.pick('rz12'); sb.roll('rl12'); sb.op(3, 'eqL', RFN.EQ_BIT, 'INVOKE');
    sb.roll('clk'); sb.pick('rz12'); sb.op(2, 'clk', 12, 'LSHIFTNUM', 'ADD');
    sb.roll('rz12'); sb.op(1, 'hi12_0', ...OMR); // < 2*P! (ZERO CANON17!)
    if (logRows > 13) {
      sb.roll('eqL'); sb.roll('hi12_0'); sb.roll('clk');
      sb.push('sh', 13);
      sb.roll('rzHiRest'); sb.roll('rlHiRest');
      sb.op(6, ['eqLeaf', 'hi12_0', 'clk', 'sh'], RFN.FUSED_IND, 'INVOKE');
      sb.drop('sh');
    } else {
      sb.drop('rzHiRest'); sb.drop('rlHiRest');
      sb.roll('eqL'); sb.renameTop(1, ['eqLeaf']);
    }
    sb.roll('clk'); sb.op(1, 'clk', FN.CANON17, 'INVOKE');
  } else {
    sb.drop('rzHi'); sb.drop('rlHi');
    sb.roll('eqL'); sb.renameTop(1, ['eqLeaf']);
    sb.push('hi12_0', 1);
    sb.roll('clk'); sb.op(1, 'clk', FN.CANON17, 'INVOKE');
  }

  sb.roll('r11'); sb.pick('hi12_0'); sb.op(2, 'r11Hi0', FN.MULE_PK, 'INVOKE');
  subR('hi12_0', 'r11Hi0', 'isTbl');             // < 2*P! (ZERO CANON17!)
  sb.roll('r10'); sb.pick('r11Hi0'); sb.op(2, 'isExStWin', FN.MULE_PK, 'INVOKE');
  subR('r11Hi0', 'isExStWin', 'isBootWin');      // < 2*P! (ZERO CANON17!)
  sb.roll('hi12_0'); sb.op(1, null, ...OMR);
  sb.pick('isExStWin'); sb.op(2, 'isExecWin', 'ADD'); // < 4*P, multiplied by isCpu(<3P) -> 12 <= 15 safe for MULE_PK! (ZERO CANON17!)
  sb.drop('r11Hi0');
  mul('lo10_0', 'isBootWin', 'eqBootStart');
  sb.roll('lo10_0'); sb.roll('isExStWin'); sb.op(2, 'eqExecStart', FN.MULE_PK, 'INVOKE');

  // ---------------- 2. Unpack col[0..63] & nxt[0..31] ONCE (UNP768 -> -60 B & -3k ops!) ----------------
  sb.roll('col');
  sb.op(1, Array.from({length: 64}, (_, i) => `c${i}`),
    768, 'SPLIT', 'TOALTSTACK', RFN.UNP768, 'INVOKE', 'FROMALTSTACK', RFN.UNP768, 'INVOKE',
  );
  sb.roll('nxt');
  sb.op(1, Array.from({length: 32}, (_, i) => `n${i}`), RFN.UNP768, 'INVOKE');

  // ---------------- 3. 4-Fraction GKR Leaf + leafEqComb_24B ----------------
  {
    sb.pick('gam'); sb.op(1, 'g2', 'DUP', FN.MULE_PK, 'INVOKE');
    mul('g2', 'gam', 'g3');
    sb.pick('g2'); sb.op(1, 'g4', 'DUP', FN.MULE_PK, 'INVOKE');
    mul('g4', 'gam', 'g5');

    sb.pick(C(COL.M1)); sb.pick(C(COL.M2));
    sb.op(2, 'tag12', 'ADD', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 2, 'ADD', 'SWAP', 'SUB');

    sb.pick('isTbl'); sb.op(1, null, 3, 'MUL', '1ADD');
    sb.pick('gam'); sb.pick(C(COL.PC)); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('g2'); sb.pick(C(COL.INSTR_PACK)); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick('bet'); sb.op(2, 'd0', 'SWAP', ...SUBR);

    const buildD5 = (baseCol, outName) => {
      sb.pick('g5'); sb.pick('g4'); sb.pick('g3'); sb.pick('g2'); sb.pick('gam');
      sb.push(null, sb.depth(C(baseCol)) + 2);
      sb.pick('tag12');
      sb.op(7, null, RFN.BUILD_D5, 'INVOKE');
      sb.pick('bet'); sb.op(2, outName, 'SWAP', ...SUBR);
    };
    buildD5(COL.F1_A, 'd1');
    buildD5(COL.F2_A, 'd2');

    sb.pick('gam'); sb.pick(C(COL.F3_A)); sb.op(2, null, 'MUL', 4, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick('bet'); sb.op(2, 'd3', 'SWAP', ...SUBR);

    sb.drop('gam'); sb.drop('bet'); sb.drop('g2'); sb.drop('g3'); sb.drop('g4'); sb.drop('g5'); sb.drop('tag12');
    sb.pick(C(COL.M0)); sb.pick(C(COL.M1)); sb.pick(C(COL.M2)); sb.pick(C(COL.M3));
    sb.roll('d0'); sb.roll('d1'); sb.roll('d2'); sb.roll('d3');
    sb.roll('lam');
    sb.op(9, null, RFN.COMB4_GEN, 'INVOKE');
    sb.roll('eqLeaf'); sb.op(2, 'leafEq24', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  }

  // ---------------- 4. Precompute COLSK(alphaAir), p0..p11, a16, a32 & INTERLEAVED Runtime H_PUSH Closure (-69k ops!!) ----------------
  sb.roll('al24'); sb.op(1, ['p1', 'A1', 'A2'], HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');
  {
    const hHead = asm('FROMALTSTACK', 3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT', 'BIN2NUM', P, 'MOD');
    const hMid1 = asm('MUL', 'SWAP', 'BIN2NUM', P, 'MOD');
    const hMid2 = asm('MUL', 'ADD', 'SWAP', 'BIN2NUM', P, 'MOD');
    const hEnd  = asm('MUL', 'ADD', 'ADD', 'TOALTSTACK');
    // Stack: [p1(2), A1(1), A2(0)] -> encode A2, A1, A0(=p1) interleaved: hHead || eA2 || hMid1 || eA1 || hMid2 || eA0 || hEnd!
    sb.pick('p1'); sb.roll('A1'); sb.roll('A2');
    sb.op(3, [],
      RFN.ENC_MIN, 'INVOKE', hHead, 'SWAP', 'CAT', hMid1, 'CAT', 'TOALTSTACK', // alt: [hHead||eA2||hMid1]
      RFN.ENC_MIN, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', hMid2, 'CAT', 'TOALTSTACK', // alt: [...||eA1||hMid2]
      RFN.ENC_MIN, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', hEnd, 'CAT',
      hPushId, 'DEFINE',
      0, 'TOALTSTACK',
    );
    accIsCanon = true;
  }
  sb.push('p0', 1);
  sb.roll('p1');
  sb.op(2, Array.from({length: 12}, (_, i) => `p${i}`),
    'DUP', 'TOALTSTACK', 10,
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      'DUP', 'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP',
    'FROMALTSTACK', 'DROP',
  );
  sb.pick('p8'); sb.op(1, 'a16', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a16'); sb.op(1, 'a32', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.op(0, 'pPk', FN.P_PK, 'INVOKE');
  hasPPk = true;

  // ========================================================================= GROUP 1 (10 constraints!)
  addR(C(COL.IS_FULL2), C(COL.IS_PART), 'nonCpu'); // < 2*P!
  sb.pick('pPk'); sb.pick('nonCpu'); sb.op(2, 'isCpu', 'SWAP', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB'); // < 3*P! (ZERO CANON17!)
  sb.pick(C(COL.C_ALU)); sb.pick(C(COL.C_BF)); sb.pick(C(COL.C_DM));
  sb.op(3, 'cSum', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  mul('isCpu', 'isExecWin', 'isExec');
  sub('isExec', 'cSum', 'cSys');

  emitBoolLoop([C(COL.IS_FULL2), C(COL.IS_PART)]);
  mulR(C(COL.IS_FULL2), C(COL.IS_PART)); pushH();
  mulR('isCpu', C(COL.PERM_STEP)); pushH();
  mulR('isTbl', 'nonCpu'); pushH();

  emitBoolLoop([C(COL.C_ALU), C(COL.C_BF), C(COL.C_DM), 'cSum']);
  om('isExec'); sb.roll('cSum'); sb.op(2, [], HFN.MULE_RAW, 'INVOKE', hPushId, 'INVOKE'); accIsCanon = false;

  // Precompute Boot & Execution sub-selectors (skip CANON17 on bPerm, sub10, sub01, sub00, opAF, opRng!)
  sb.roll('isBootWin'); sb.roll('isCpu'); sb.op(2, 'isBC', FN.MULE_PK, 'INVOKE');
  sb.drop('isExecWin');
  mul('isBC', C(COL.S0), 'bAbs');
  subR('isBC', 'bAbs', 'bPerm'); // < 2*P!

  mul(C(COL.S0), C(COL.S1), 'sub11');
  subR(C(COL.S0), 'sub11', 'sub10'); // < 2*P! (ZERO CANON17!)
  subR(C(COL.S1), 'sub11', 'sub01'); // < 2*P! (ZERO CANON17!)
  sb.pick('sub11'); sb.pick(C(COL.S0)); sb.pick(C(COL.S1));
  sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'sub00', 'DUP', 'ADD', '1ADD', 'ADD'); // < 3*P!

  mul(C(COL.C_BF), 'sub01', 'opRot');
  mul(C(COL.C_DM), 'sub10', 'opAbs');
  mul(C(COL.C_DM), 'sub01', 'opFeed');
  mul(C(COL.C_DM), 'sub11', 'opSetSc');
  addR('opAbs', 'opFeed', 'opAF'); // < 2*P!
  sb.drop('opFeed');
  sb.pick(C(COL.C_DM)); sb.pick('opAF'); sb.pick('opSetSc');
  sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'opPerm', 3, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
  mul('cSys', 'sub10', 'opPub');
  mul('cSys', 'sub01', 'opLoop');
  mul('cSys', 'sub11', 'opHalt');
  sb.pick('cSys'); sb.pick('opPub'); sb.pick('opLoop'); sb.pick('opHalt');
  sb.op(4, null, 'ADD', 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'opRng', 3, 'MUL', 'ADD'); // < 4*P!

  // ========================================================================= GROUP 2 (41) + GROUP 2b `anyPerm` (19)
  {
    mul('a32', 'p9', 'a41'); // reused for Group 3 (a45 = a41 * p4 -> saves 1 MULE_PK = -6.9k ops!)
    sb.push(null, sb.depth('c32'));
    sb.op(1, Array.from({length: 16}, (_, i) => `mt${i}`), RFN.COPY16, 'INVOKE', RFN.APPLY_ME_RAW, 'INVOKE');
    sb.push(null, sb.depth('n0'));
    sb.op(1, Array.from({length: 16}, (_, i) => `mi${i}`), RFN.COPY16, 'INVOKE', RFN.APPLY_ME_INV_NEG_RAW, 'INVOKE');

    beginSub();
    emitBoolLoop([C(48), C(49), C(50), C(51)]);
    sb.push(null, 0);
    sb.pick(C(48)); sb.pick(C(49)); sb.pick(C(50)); sb.pick(C(51));
    sb.op(4, null, 'ADD', 'ADD', 'ADD'); sb.pick('pPk'); sb.op(2, null, 'ADD', '1SUB'); b5Term(4);
    sb.pick(C(COL.PERM_STEP));
    sb.pick(C(48)); sb.pick(C(49)); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.pick(C(50)); sb.op(2, null, 2, 'LSHIFTNUM', 'ADD');
    sb.pick(C(51)); sb.op(2, null, 5, 'MUL', 'ADD');
    sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 12, 'MUL', 'ADD'); b5Term(3);
    sb.pick(N(COL.PERM_STEP));
    sb.pick(C(48)); sb.op(1, null, 'DUP', 'ADD');
    sb.pick(C(49)); sb.op(2, null, 3, 'MUL', 'ADD');
    sb.pick(C(50)); sb.op(2, null, 5, 'MUL', 'ADD');
    sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 12, 'MUL', 'ADD'); b5Term(2);
    sb.pick(N(COL.IS_FULL2)); sb.pick(C(48)); sb.pick(C(50));
    sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(1);
    subR(N(COL.IS_PART), C(49)); b5Term(0);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(5, null);

    // Single compact 2-half loop over [RC_FULL_HI, RC_FULL_LO] with hoisted pPk (-3.2k ops!)
    const dMI0 = sb.depth('mi0') + 7;
    const offMT = sb.depth('mt0') - sb.depth('mi0');
    const offT  = sb.depth('c32') - sb.depth('mi0');
    const offS  = sb.depth('c0')  - sb.depth('mi0');
    sb.pick('pPk');
    sb.push(null, RC_FULL_HI);
    sb.pick(C(48)); sb.pick(C(49)); sb.pick(C(50));
    sb.push(null, dMI0);
    sb.push(null, RC_FULL_LO);
    sb.op(7, [],
      'BEGIN',
        'BEGIN',
          36, 'SPLIT', 'SWAP',
          2, 'PICK', offS + 1, 'ADD', 'PICK', 'SWAP',
          RFN.RC4_COMB_ADD, 'INVOKE',
          RFN.SBOX7_PK, 'INVOKE',
          2, 'PICK', offT + 1, 'ADD', 'PICK',
          'SUB', 7, 'PICK', 'ADD', hPushId, 'INVOKE',
          36, 'SPLIT', 'SWAP',
          2, 'PICK', offMT + 1, 'ADD', 'PICK', 'SWAP',
          RFN.RC4_COMB_ADD, 'INVOKE',
          RFN.SBOX7_PK, 'INVOKE',
          2, 'PICK', '1ADD', 'PICK',
          'ADD', hPushId, 'INVOKE',
          'SWAP', '1SUB', 'SWAP',
          'SIZE', 'NOT',
        'UNTIL',
        'DROP', 4, 'ROLL', 'SIZE', 'NOT',
        'IF', 0, 1, 'ELSE', 0, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 0, 'ENDIF',
      'UNTIL',
      '2DROP', '2DROP', '2DROP', 'DROP',
    );
    accIsCanon = false;
    sb.roll('accS'); sb.pick('a41'); sb.pick(C(COL.IS_FULL2));
    sb.push(null, 'FROMALTSTACK');
    if (!accIsCanon) sb.op(1, null, FN.CANON17, 'INVOKE');
    sb.op(4, [], RFN.M_BLK_CC, 'INVOKE', 'TOALTSTACK');
    accIsCanon = true;

    // Group 2b: Merged PERM_START (19 constraints, 2x-unrolled loop reusing mi[0..15]!)
    beginSub();
    const dMiLoop = sb.depth('mi0') + 2;
    const offSLoop = sb.depth('c0') - sb.depth('mi0');
    sb.push(null, dMiLoop);
    sb.push(null, 8);
    sb.op(2, [],
      'BEGIN',
        '1SUB', 'SWAP',
        'DUP', offSLoop, 'ADD', 'PICK', 'OVER', '1ADD', 'PICK', 'ADD', hPushId, 'INVOKE',
        '1SUB',
        'DUP', offSLoop, 'ADD', 'PICK', 'OVER', '1ADD', 'PICK', 'ADD', hPushId, 'INVOKE',
        '1SUB', 'SWAP',
        'DUP', 'NOT',
      'UNTIL', '2DROP',
    );
    accIsCanon = false;
    sb.push(null, 0);
    sb.pick(N(COL.PERM_STEP)); sb.op(1, null, 1, ...SUBR); b5Term(2);
    sb.pick(N(COL.IS_FULL2));  sb.op(1, null, 1, ...SUBR); b5Term(1);
    sb.pick(N(COL.IS_PART)); b5Term(0);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(3, null);
    endSubMerge(19, () => { addR('bPerm', 'opPerm'); });
    sb.dropTop(32);
  }

  // ========================================================================= GROUP 3: DM-GL16 Partial Rounds (45 constraints)
  {
    sb.push(null, sb.depth('n0'));
    sb.op(1, ['sSm', 'u0'], RFN.MI_INV_SM_STK, 'INVOKE');

    beginSub();
    sb.push(null, 0);
    sb.pick(C(COL.PERM_STEP)); sb.op(1, null, 3, ...SUBR); b5Term(3);
    sb.pick(N(COL.PERM_STEP)); sb.op(1, null, 4, ...SUBR); b5Term(2);
    sb.pick(N(COL.IS_FULL2));  sb.op(1, null, 1, ...SUBR); b5Term(1);
    sb.pick(N(COL.IS_PART)); b5Term(0);
    sb.op(1, [], RFN.FOLD5_C, 'INVOKE', 'FROMALTSTACK', 'DROP', 'TOALTSTACK');
    accIsCanon = true;

    // Compact 25 partial rounds via RAW4/HI7/HI12/PART_RAW (only ~30 B in MAIN!)
    sb.push(null, sb.depth('c0'));
    sb.op(1, Array.from({length: 16}, () => null), RFN.COPY16, 'INVOKE', 15, 'ROLL');
    const dY0 = sb.depth('c32') + 2;
    sb.push(null, dY0);
    sb.push(null, RC_INT25_BLOB);
    sb.op(18, Array.from({length: 16}, () => null),
      RFN.RAW4, 'INVOKE', RFN.HI7, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.HI12, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.HI7, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.HI12, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.PART_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', '2DROP',
    );
    sb.pick('u0');
    sb.op(2, [], 'SWAP', RC_INT[R_P - 1], 'ADD', RFN.SBOX7_PK, 'INVOKE', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', hPushId, 'INVOKE');
    // Split 12 + 3 SM checks with BIAS_SM = P_PK << 68
    const dN1 = sb.depth('n1') + 4;
    sb.pick('pPk'); sb.op(1, null, 68, 'LSHIFTNUM');
    sb.pick('sSm');
    sb.push(null, dN1);
    sb.push(null, 0);
    const smBody = (doCanon) => [
      18, 'OVER', 'SUB', 'ROLL',
      ...(doCanon ? [FN.CANON17, 'INVOKE'] : []),
      'OVER', 'LSHIFTNUM',
      2, 'PICK', 'PICK',
      4, 'PICK', 'SUB', 'SWAP', 'SUB',
      4, 'PICK', 'ADD', hPushId, 'INVOKE',
      'SWAP', 2, 'SUB', 'SWAP', '1ADD',
    ];
    sb.op(19, [],
      'BEGIN', ...smBody(false), 'DUP', 12, 'NUMEQUAL', 'UNTIL',
      'BEGIN', ...smBody(true),  'DUP', 15, 'NUMEQUAL', 'UNTIL',
      '2DROP', '2DROP',
    );
    accIsCanon = false;
    // Reuse a41 * p4 = a45 (saves 1 MULE_PK = -6.9k ops!)
    sb.roll('accS'); sb.roll('a41'); sb.pick('p4'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick(C(COL.IS_PART));
    sb.push(null, 'FROMALTSTACK');
    if (!accIsCanon) sb.op(1, null, FN.CANON17, 'INVOKE');
    sb.op(4, [], RFN.M_BLK_CC, 'INVOKE', 'TOALTSTACK');
    accIsCanon = true;
    sb.drop('sSm'); sb.drop('u0');
  }

  // ========================================================================= GROUP 4: Table Window (7) & Boot Start (19) = 26 constraints
  {
    sb.push(null, 0);
    subR(C(COL.PC), 'clk'); b5Term(6);
    subR(C(COL.F1_A), 'clk'); b5Term(5);
    subR(C(COL.F2_A), C(COL.F1_A)); b5Term(4);
    sb.pick(C(COL.F3_A)); sb.pick('clk'); sb.op(2, null, 2048, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(3);
    sb.pick(C(COL.INSTR_PACK)); b5Term(2);
    sb.pick(C(COL.M1)); sb.op(1, null, 1, ...SUBR); b5Term(1);
    sb.pick(C(COL.M2)); sb.op(1, null, '1ADD'); b5Term(0);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(7, 'isTbl');

    sb.push(null, 0); b5Zero(C(0), 10, 11); sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(11, 'eqBootStart');
    sb.push(null, 0);
    sb.pick(C(11)); sb.op(1, null, DOMAIN_ROM, ...SUBR); b5Term(7);
    b5Zero(C(12), 6, 4);
    sb.pick(C(COL.PC)); sb.op(1, null, nRom, ...SUBR); b5Term(2);
    sb.pick('nonCpu'); b5Term(1);
    sb.pick(C(COL.LOOP_CNT)); b5Term(0);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(8, 'eqBootStart');
    sb.drop('eqBootStart');
  }

  // ========================================================================= GROUP 5: Boot Window + Merged nonCpu M0..M3 (25 constraints)
  {
    // Fuse ALL 4 M0..M3 zeros into ONE FOLD5_C + ONE mergeCanonSub(4, null) (-15k ops!)
    //   (nonCpu + bPerm)*M0*p3 + (nonCpu + isBC)*(M1*p2 + M2*p1 + M3)
    addR('nonCpu', 'bPerm'); sb.pick(C(COL.M0)); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.pick('p3'); sb.op(2, null, 'MUL');
    addR('nonCpu', 'isBC'); sb.push(null, 0); b5Zero(C(COL.M1), 2, 3); sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(4, null);

    // 11 bootAbs
    sb.push(null, 0);
    b5Diff(N(0), C(1), 10, 9);
    sb.pick(N(9)); sb.pick(C(0)); sb.pick(C(COL.INSTR_PACK));
    sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(1);
    sb.pick(N(COL.LOOP_CNT)); sb.pick(C(COL.LOOP_CNT)); sb.op(2, null, '1ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(0);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(11, 'bAbs');

    // 2 bootPerm + 8 eqExecStart merged into ONE mergeCanonSub(10, null) (-3.7k ops!)
    sb.push(null, 0);
    sb.pick(C(COL.LOOP_CNT)); sb.op(1, null, BOOT_RATE, ...SUBR); b5Term(9);
    sb.pick(N(COL.LOOP_CNT)); b5Term(8);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    sb.pick('bPerm'); sb.op(2, null, 'MUL');

    // 8 eqExecStart (compact 45-byte pre-signed romHash[0..4] loop -> -22 B!)
    const romBlob = Uint8Array.from(Buffer.concat(romHash.map(u64le9)));
    const dC0Rom = sb.depth('c0') + 4;
    const dP7Rom = sb.depth('p7') + 4;
    sb.push(null, dC0Rom);
    sb.push(null, dP7Rom);
    sb.push(null, 0);
    sb.push(null, romBlob);
    sb.op(4, null,
      'BEGIN',
        9, 'SPLIT', 'SWAP', 'BIN2NUM',
        4, 'PICK', '1ADD', 'PICK', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD',
        3, 'PICK', '1ADD', 'PICK', 'MUL',
        'ROT', 'ADD', 'SWAP',
        '2SWAP', '1ADD', 'SWAP', '1SUB', 'SWAP', '2SWAP',
        'SIZE', 'NOT',
      'UNTIL', 'DROP', 'TOALTSTACK', '2DROP', 'FROMALTSTACK',
    );
    sb.pick('nonCpu'); b5Term(2);
    sb.pick(C(COL.PC)); sb.op(1, null, 1, ...SUBR); b5Term(1);
    sb.pick(C(COL.LOOP_CNT)); b5Term(0);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    sb.roll('eqExecStart'); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(10, null);
  }

  // ========================================================================= GROUP 6: Direct-VLIW Execution + Unified Transitions (73 constraints!)
  {
    addR(C(COL.MEM_LD), C(COL.MEM_ST), 'isMem');

    // 1 merged boot/exec s0 bool: (isBC + isExec) * s0 * (s0 - 1) == 0 (-16k ops!)
    sb.roll('isBC'); sb.pick('isExec'); sb.op(2, null, 'ADD');
    sb.pick(C(COL.S0)); sb.op(1, null, 'DUP', 1, ...SUBR, FN.MULE_PK, 'INVOKE');
    sb.op(2, [], HFN.MULE_RAW, 'INVOKE', hPushId, 'INVOKE'); accIsCanon = false;

    // 12 isExec-factored: 10 bools + memLd*memSt + instrPack (ZERO CANON17 on packExp via P_PK << 12!)
    beginSub();
    emitBoolLoop([C(COL.S1), C(COL.RB0), C(COL.RB1), C(COL.MEM_LD), C(COL.MEM_ST), C(COL.USE_PTR1), C(COL.INC_PTR), C(COL.DT_B0), C(COL.DT_B1), C(COL.DT_B2)]);
    mulR(C(COL.MEM_LD), C(COL.MEM_ST)); pushH();
    {
      const fields = [C(COL.IMM), C(COL.INC_PTR), C(COL.USE_PTR1), C(COL.MEM_ST), C(COL.MEM_LD), C(COL.RB1), C(COL.RB0), C(COL.S1), C(COL.S0), C(COL.C_DM), C(COL.C_BF), C(COL.C_ALU)];
      sb.pick(fields[0]);
      for (let i = 1; i < fields.length; i++) {
        sb.op(1, null, 'DUP', 'ADD');
        sb.pick(fields[i]);
        sb.op(2, null, 'ADD');
      }
      sb.pick(C(COL.INSTR_PACK)); sb.op(2, null, 'SWAP', 'SUB'); sb.pick('pPk'); sb.op(2, [], 12, 'LSHIFTNUM', 'ADD', hPushId, 'INVOKE');
    }
    accIsCanon = false;
    endSubMerge(12, 'isExec');

    // 5 constraints (conflict + 4 LogUp) in ONE FOLD5_BIG!
    mul('isExec', C(COL.MEM_LD), 'exLd');
    mul('isExec', C(COL.MEM_ST), 'exSt');
    addR('exLd', 'exSt', 'exMem');

    sb.pick(C(COL.C_DM)); sb.roll('cSys'); sb.pick('opRot');
    sb.op(3, null, 'ADD', 'ADD'); // < 3*P, isMem < 2*P -> 6 <= 15 safe for MULE_PK! (ZERO CANON17!)
    sb.roll('isMem'); sb.op(2, 'kCnf', FN.MULE_PK, 'INVOKE');

    sb.push(null, 0); b5Zero(C(COL.M0), 3, 4); sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    sb.pick('isExec'); sb.op(2, null, 'MUL');
    subR('isExec', 'opHalt'); b5Term(3);
    sb.pick('exMem'); sb.pick('opRng'); sb.pick('opPub'); sb.op(3, null, 'ADD', 'ADD'); b5Term(2);
    sb.pick('opRng'); sb.pick('exMem'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(1);
    sb.pick('exMem'); sb.pick('opRng'); sb.op(2, null, 'ADD'); b5Term(0);
    sb.roll('kCnf'); b5Term(4);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(5, null);

    // Merged 7 RAM constraints (4 addr/ts + 3 val -> deletes b5Dot3(F2_V0) & 1 mergeCanonSub = -15.8k ops & -30 B!)
    b5Dot3(C(COL.F1_V0), 'hF1v');
    b5Dot3(C(0), 'hR0');

    sb.push(null, 0);
    om(C(COL.USE_PTR1)); sb.pick(C(COL.PTR0)); sb.op(2, null, 'MUL');
    sb.pick(C(COL.USE_PTR1)); sb.pick(C(COL.PTR1)); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(COL.IMM)); sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick(C(COL.F1_A)); sb.op(2, null, 'SWAP', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); b5Term(6);
    subR(C(COL.F2_A), C(COL.F1_A)); b5Term(5);
    sb.pick(C(COL.F2_TS)); sb.pick('clk'); sb.op(2, null, '1ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(4);
    sb.roll('clk'); sb.pick(C(COL.F1_TS)); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD');
    sb.pick(C(COL.F3_A));
    sb.pick(C(COL.DT_B0)); sb.op(2, null, 12, 'LSHIFTNUM', 'ADD');
    sb.pick(C(COL.DT_B1)); sb.op(2, null, 13, 'LSHIFTNUM', 'ADD');
    sb.pick(C(COL.DT_B2)); sb.op(2, null, 14, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); b5Term(3);
    b5Zero(C(COL.F2_V0), 2, 3);
    sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    sb.pick('exMem'); sb.op(2, null, 'MUL');
    sb.pick('exLd'); sb.pick('pPk'); sb.pick('hF1v'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('exSt'); sb.pick('pPk'); sb.pick('hR0'); sb.op(2, null, 'SUB');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(7, null);

    // 2x 3-MUL Bilinear E3_MUL_DOT3_H -> returns BOTH hR2/hR3 (FREE!) AND hPm/hPb (only 1 MULE_PK for R4[0]!!)
    sb.pick(C(3)); sb.pick(C(4)); sb.pick(C(5));
    sb.pick(C(6)); sb.pick(C(7)); sb.pick(C(8));
    sb.pick('p2'); sb.pick('p1');
    sb.op(8, ['hR2', 'hPm'], RFN.E3_MUL_DOT3, 'INVOKE');

    for (let L = 0; L < 3; L++) subR(C(3 + L), C(6 + L), `dm${L}`);
    sb.roll('dm0'); sb.roll('dm1'); sb.roll('dm2');
    sb.pick(C(9)); sb.pick(C(10)); sb.pick(C(11));
    sb.pick('p2'); sb.pick('p1');
    sb.op(8, ['hR3', '_hPb0'], RFN.E3_MUL_DOT3, 'INVOKE');
    sb.roll('_hPb0'); sb.pick(C(12)); sb.op(2, 'hPb', FN.MULE_PK, 'INVOKE');

    b5Dot3(C(3), 'hR1');
    b5Dot3(N(0), 'hN0');
    b5Dot3(C(20), 'hR5');
    b5Dot3(C(26), 'hR7');

    // Unified R0, R1, R2 WITH DM_ABSORB, DM_FEEDFWD, and OP_ROT_6 ALL merged in!
    subR('isExec', 'opPerm', 'gateR0');
    addR('hR1', 'hR2', 'hR1p2');
    subR('hR1', 'hR2', 'hR1m2');

    sb.roll('sub00'); sb.pick('hPm'); sb.op(2, null, 'MUL');
    sb.pick('sub10'); sb.pick('hR1p2'); sb.pick('hR0'); sb.op(2, null, ...SUBR); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('sub01'); sb.roll('hR1m2'); sb.pick('hR0'); sb.op(2, null, ...SUBR); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('sub11'); sb.roll('hPm'); sb.pick('hR0'); sb.op(2, null, ...SUBR);
    sb.op(3, 'dAlu', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');

    sb.roll('sub10'); sb.roll('hR1p2'); sb.roll('hPb'); sb.op(2, null, 'ADD');
    sb.pick('hR0'); sb.op(2, null, ...SUBR); sb.op(2, null, 'MUL');
    sb.roll('sub01'); subR('hR7', 'hR0'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('sub11'); mul(C(COL.IMM), 'p2'); sb.pick('hR0'); sb.op(2, null, ...SUBR);
    sb.op(3, 'dBf', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');

    // r0Sub: sum K = 4 + 1 + 1 + 2 = 8 <= 8 -> FOLD5_C!
    sb.pick('gateR0'); sb.roll('hN0'); sb.pick('hR0'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(2, null, 'MUL');
    sb.pick(C(COL.C_ALU)); sb.pick('pPk'); sb.roll('dAlu'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(COL.C_BF)); sb.pick('pPk'); sb.roll('dBf'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('opAF'); sb.pick('pPk'); sb.pick('hR5'); sb.op(2, null, 'SUB');
    sb.op(3, 'r0Sub', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    mul('exLd', C(COL.RB0), 'wLd2');
    sb.roll('exLd'); sb.pick('wLd2'); sb.op(2, 'wLd1', 'SUB'); sb.pick('pPk'); sb.op(2, 'wLd1', 'ADD');
    sb.pick(C(23)); sb.pick('p2'); sb.op(2, null, 'MUL');
    sb.pick(C(24)); sb.pick('p1'); sb.op(3, 'hR6hi', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    b5Dot3(N(3), '_hN1');
    sb.pick('gateR0'); sb.roll('_hN1'); sb.pick('hR1'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(2, null, 'MUL');
    sb.roll('wLd1'); sb.roll('hR1'); sb.pick('hF1v'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('opAF'); sb.pick('pPk'); sb.pick('hR6hi'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('opAbs'); sb.pick('pPk'); sb.pick(C(25)); sb.op(2, null, 'SUB');
    sb.op(3, 'r1Sub', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');

    // r2Sub: sum K = 4 + 2 + 1 = 7 <= 8 -> FOLD5_C!
    b5Dot3(N(6), '_hN2');
    sb.pick('gateR0'); sb.roll('_hN2'); sb.pick('hR2'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(2, null, 'MUL');
    sb.roll('wLd2'); sb.roll('hR2'); sb.roll('hF1v'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('opAbs'); sb.pick('pPk'); sb.pick('hR7'); sb.op(2, null, 'SUB');
    sb.op(3, 'r2Sub', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    sb.roll('r0Sub'); sb.pick('p6'); sb.op(2, null, 'MUL');
    sb.roll('r1Sub'); sb.pick('p3'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('r2Sub'); sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(9, null);

    // Unified R3..R7 WITH OP_ROT_6 merged in! (hR3 ALREADY computed for FREE by E3_MUL_DOT3_H!)
    sb.roll('hR6hi'); sb.pick(C(25)); sb.op(2, 'hR6', 'ADD');
    b5Dot3(C(12), 'hR4');

    addR('gateR0', 'bAbs', 'gateS10');
    sb.roll('gateS10');
    sb.push(null, 0); b5Diff(N(10), C(10), 4, 5); sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    sb.op(2, null, 'MUL');
    sb.roll('gateR0'); subR(N(9), C(9)); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick('p5'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('opRot');
    sb.pick('hR3'); sb.roll('hR0'); sb.op(2, null, ...SUBR); sb.pick('p3'); sb.op(2, null, 'MUL');
    sb.pick('hR4'); sb.roll('hR3'); sb.op(2, null, ...SUBR); sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.op(3, 'r34Sub', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');

    // omTbl = 2*P_PK + 1 - isTbl (< 3*P, safe since isTbl < 2*P!)
    sb.pick('pPk'); sb.pick('isTbl'); sb.op(2, null, 'SWAP', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB');
    sb.push(null, 0); b5Diff(N(20), C(20), 8, 9); sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    sb.op(2, null, 'MUL');
    sb.roll('opRot');
    sb.pick('hR5'); sb.roll('hR4'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.pick('p6'); sb.op(2, null, 'MUL');
    sb.pick('hR6'); sb.roll('hR5'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.pick('p3'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('hR7'); sb.roll('hR6'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.op(3, 'r57Sub', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    // Direct mergeCanonSub(6) + mergeCanonSub(9) deletes pushAPow(15) + r34*p9+r57 (-6.9k ops & -20 B!)
    sb.roll('r34Sub'); mergeCanonSub(6, null);
    sb.roll('r57Sub'); mergeCanonSub(9, null);

    // Unified F1_V0..F1_TS + OP_PUB_CONSUME (5 constraints)
    sb.roll('isTbl'); sb.pick('opRng'); sb.pick('opPub'); sb.op(3, 'gTRP', 'ADD', 'ADD');
    sb.roll('gTRP'); sb.push(null, 0); b5Zero(C(COL.F1_V0), 4, 4); sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    sb.op(2, null, 'MUL');
    sb.pick('opPub');
    sb.pick('pPk'); sb.pick(C(0)); sb.op(2, null, 'SUB'); sb.pick('p4'); sb.op(2, null, 'MUL');
    subR(C(COL.F1_A), C(COL.IDX)); sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(5, null);

    // OP_RANGE_36 remaining (5 constraints)
    sb.push(null, 0);
    sb.pick(C(0));
    sb.pick(C(COL.F1_A)); sb.pick(C(COL.F2_A)); sb.op(2, null, 12, 'LSHIFTNUM', 'ADD');
    sb.pick(C(COL.F3_A)); sb.op(2, null, 24, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, ...SUBR); b5Term(4);
    b5Zero(C(COL.F2_V0), 3, 4);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(5, 'opRng');
    sb.drop('opRng');

    // OP_LOOP_DEC (5 constraints via fast interleaved H_PUSH, ZERO MULE_PK / FOLD5_C -> -7.2k ops!)
    beginSub();
    om(C(COL.F1_V1), 'omLcZ');
    emitBoolLoop([C(COL.F1_V1)]);
    mulR(C(COL.F1_V1), C(COL.LOOP_CNT)); pushH();
    mulR(C(COL.LOOP_CNT), C(COL.F1_V0)); sb.pick('omLcZ');
    sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, [], 'DUP', 'ADD', 'ADD', hPushId, 'INVOKE');
    // N_LC - omLcZ*(LC - 1) == N_LC + omLcZ*(1 - LC) (< 60*P^2 + P, safe for H_PUSH, ZERO MULE_PK!)
    sb.pick('omLcZ'); om(C(COL.LOOP_CNT)); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.pick(N(COL.LOOP_CNT)); sb.op(2, [], 'ADD', hPushId, 'INVOKE');
    // N_PC - F1_V1*(PC + 1) - omLcZ*IMM == N_PC + F1_V1*(2P - 1 - PC) + omLcZ*(P - IMM) (K=4 -> FOLD5_RAW + H_PUSH!)
    sb.pick(C(COL.F1_V1)); sb.pick('pPk'); sb.pick(C(COL.PC)); sb.op(2, null, 'SWAP', 'DUP', 'ADD', '1SUB', 'SWAP', 'SUB'); sb.op(2, null, 'MUL');
    sb.roll('omLcZ'); sb.pick('pPk'); sb.pick(C(COL.IMM)); sb.op(2, null, 'SUB');
    sb.op(3, null, 'MUL', 'ADD', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
    sb.pick(N(COL.PC)); sb.op(2, [], 'ADD', hPushId, 'INVOKE');
    accIsCanon = false;
    endSubMerge(5, 'opLoop');

    // Unified mode (3 constraints)
    sb.pick('isExec'); sb.roll('opPerm'); sb.op(2, null, ...SUBR);
    sb.pick('bAbs'); sb.op(2, 'gateM', 'ADD');
    sb.push(null, 0); b5Zero(N(COL.PERM_STEP), 2, 3); sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(3, 'gateM');

    // Unified OP_HALT + PC + 4 scalar transitions (6 constraints via direct H_PUSH + canon gatePtr -> -11k ops & -45 B!)
    sb.pick('opHalt'); sb.pick(C(COL.PC)); sb.op(2, [], HFN.MULE_RAW, 'INVOKE', hPushId, 'INVOKE'); accIsCanon = false;

    sb.pick('isExec'); sb.pick('opLoop'); sb.pick('opHalt');
    sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.roll('bPerm'); sb.op(2, 'gatePc', 'ADD');
    sb.pick('nonCpu'); sb.pick('gatePc'); sb.pick('bAbs'); sb.roll('opHalt');
    sb.op(4, null, 'ADD', 'ADD', 'ADD');
    subR(N(COL.PC), C(COL.PC)); sb.op(2, null, 'MUL');
    sb.roll('bAbs'); sb.roll('gatePc'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 5, 'MUL', 'ADD');
    sb.op(2, [], 'ADD', RFN.FOLD5_BIG, 'INVOKE', hPushId, 'INVOKE');

    mul('opSetSc', C(COL.RB1), 'setRb1');
    mul('opSetSc', C(COL.RB0), 'setRb0');
    mul('setRb1', C(COL.RB0), 'wSc11');
    subR('setRb1', 'wSc11', 'wSc01');
    subR('setRb0', 'wSc11', 'wSc10');
    sb.roll('opSetSc'); sb.roll('setRb0'); sb.pick('wSc01');
    sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'wSc00', 3, 'MUL', 'ADD');
    sb.drop('setRb1');

    sb.roll('gateM'); subR(N(COL.IDX), C(COL.IDX)); sb.op(2, null, 'MUL');
    sb.pick('pPk'); sb.roll('opPub'); sb.op(3, null, 'SUB', 'ADD');
    sb.roll('wSc00'); subR(C(COL.IDX), C(COL.IMM)); sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE', hPushId, 'INVOKE');

    sb.roll('nonCpu'); sb.roll('isExec'); sb.op(2, 'gatePtr', 'ADD', FN.CANON17, 'INVOKE'); // < P!
    sb.pick('gatePtr'); sb.roll('opLoop'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD');
    subR(N(COL.LOOP_CNT), C(COL.LOOP_CNT)); sb.op(2, null, 'MUL');
    sb.roll('wSc10'); subR(C(COL.LOOP_CNT), C(COL.IMM)); sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE', hPushId, 'INVOKE');

    mul('exMem', C(COL.INC_PTR), 'exInc');
    sb.drop('exMem');
    sb.pick('gatePtr'); subR(N(COL.PTR0), C(COL.PTR0)); sb.op(2, null, 'MUL');
    sb.pick('exInc'); sb.pick('pPk'); sb.pick(C(COL.USE_PTR1)); sb.op(2, null, 'SWAP', '1SUB', 'ADD'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('wSc01'); subR(C(COL.PTR0), C(COL.IMM)); sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE', hPushId, 'INVOKE');

    sb.roll('gatePtr'); subR(N(COL.PTR1), C(COL.PTR1)); sb.op(2, null, 'MUL');
    sb.roll('exInc'); sb.pick('pPk'); sb.pick(C(COL.USE_PTR1)); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('wSc11'); subR(C(COL.PTR1), C(COL.IMM));
    // sum K = 2 + 1 + 2 = 5 -> FOLD5_RAW (< 75*P^2) + acc*alpha (< 15*P^2) = 90*P^2 < 128*P^2 -> ZERO FOLD5_C!
    sb.op(3, [], 'MUL', 'ADD', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD', hPushId, 'INVOKE');
  }

  // ---------------- Final Output: airV_24B || leafEqComb_24B (48 B) + 4x-unrolled cleanup ----------------
  popAccCanon();
  sb.op(1, 'airV24', HFN.PK17_TO_24, 'INVOKE');
  sb.roll('leafEq24');
  sb.op(2, 'res48', 'CAT');

  const nRem = sb.frame.length - 1;
  if (nRem > 0) {
    const q4 = Math.floor(nRem / 4), r4 = nRem % 4;
    const cl = ['TOALTSTACK'];
    if (q4 > 0) cl.push(q4, 'BEGIN', 'TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP');
    for (let i = 0; i < r4; i++) cl.push('DROP');
    cl.push('FROMALTSTACK');
    sb.op(nRem + 1, ['res48'], ...cl);
  }

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...Object.values(FN), ...Object.values(HFN), 58, 59, 60, 61, 62, ...reservedIds,
    entryId, hPushId, 98, 99, 125, 126, 127,
  ]);
  // Freeze ONLY hot/loop-invoked helpers; let compactProgram fold MAIN + cold helpers!
  const frozenOrigIds = new Set([
    RFN.SBOX7_PK, RFN.PART_STEP, RFN.CANON4_ALT, RFN.CANON3_ALT,
    RFN.RAW4, RFN.HI7, RFN.HI12,
    RFN.RC4_COMB_ADD, RFN.M_BLK_CC, RFN.M_ADD_CC,
    RFN.COPY16, RFN.B5_DOT3,
  ]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, minSave: 6, maxOutlines: 240, skipLoops: true}).bytecode;
}
