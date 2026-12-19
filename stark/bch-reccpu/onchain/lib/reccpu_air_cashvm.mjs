// Real Compacted CashVM (BCH-2026) Evaluator for `BCH-RecCPU` 64-Column Algebraic AIR + 4-Frac GKR Leaf:
//   - 100% bit-exact with `reccpu_air_spec.mjs::evalRecCpuCombined` (`235` constraints) on all Goldilocks^3 points!
//   - Locked Micro-ISA:
//       * `ROM_EMIT4` Boot Window (`128` blocks x `8` rows = `1,024` rows, `N_ROM = 1,408` instructions!)
//       * `DM_ABSORB` (`rb0=1` advice `cols[42..50]`, `rb1=1` fused `PERM_START` reusing `anyPerm` `M_E^{-1}`)
//       * Fused `MERKLE3_STEP` (`6` rows/level exact, folded feedforward + mux + `ptr0/ptr1` + fused `R7` `y_base_inv` powering)
//       * `BF_STEP` w/ ROM `IMM` as `rot_m` (`memAddr = ptr + (1 - opBf)*imm` for VLIW `LOAD`/`STORE`)
//       * Full 1-cycle `EQ_STEP` (`NOP` w/ `rb0=1, rb1=0`: `R0 *= 1 - R1 - R2 + 2*R1*R2`, VLIW `LOAD R2`)
//       * `ADV_EF` (`SET_R0` w/ `rb0=1`) + `ASSERT_ZERO` / `ASSERT_EQ_PTR0` (`NOP` w/ `rb1=1`)
//
// Calling convention (`entryId = 98`):
//   Stack in:  [r_zc(24*L B), r_leaf(24*L B), col(1536 B), nxt(768 B), chals(96 B)]
//              where chals = alphaAir || gamma || beta || lam (4 x 24 B)
//   Stack out: [airV_24B || leafEqComb_24B] (48 B, where leafEqComb = eq(r_leaf, r_zc) * (P + lam * Q))
import {asm} from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import {P, INV_2, fSub} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {FN, SHL, SL, P_PACKED} from '../../../recursive-rv32im/onchain/lib/kernels.mjs';
import {HFN, StackBuilder} from '../../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {compactProgramV2} from './compact_v2.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  MULE_PK as IR_MULE_PK, CANON17 as IR_CANON17, UNPK_SK as IR_UNPK_SK,
} from '../../../cashir/kernels/whir_kernels.mjs';
import {
  COL, R_P, DOMAIN_ROM, DOMAIN_NODE_3, INV_175, INV_40959,
  RC_INIT, RC_INT, RC_FINAL,
} from './reccpu_air_spec.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const NEG_INV_175 = P - INV_175;         // 60-bit scalar! 245 * P * NEG_INV_175 = 8.4 * P^2 < 2^132!
const P2_PK = 2n * P_PACKED;             // 2*P_PACKED
const P_PK_P1 = P_PACKED + 1n;           // P_PACKED + 1

const u64le8 = (v) => {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(BigInt(v), 0);
  return b;
};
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

// Reversed [c3, c2, c1, c0] compact 8-byte Affine 3-MUL RC_FULL blobs (2 x 512 B halves, saves 128 B!):
const mkRcFullHalf = (startLane, endLane) => Uint8Array.from(Buffer.concat(
  Array.from({length: endLane - startLane}, (_, k) => {
    const i = startLane + k;
    const a3 = RC_FINAL[2][i], b3 = RC_FINAL[3][i];
    return Buffer.concat([
      u64le8(a3), u64le8(fSub(RC_FINAL[0][i], a3)), u64le8(fSub(RC_INIT[2][i], a3)), u64le8(fSub(RC_INIT[0][i], a3)),
      u64le8(b3), u64le8(fSub(RC_FINAL[1][i], b3)), u64le8(fSub(RC_INIT[3][i], b3)), u64le8(fSub(RC_INIT[1][i], b3)),
    ]);
  }),
));
const RC_FULL_LO = mkRcFullHalf(0, 8);   // 512 B
const RC_FULL_HI = mkRcFullHalf(8, 16);  // 512 B
const RC_INT25_BLOB = Uint8Array.from(Buffer.concat(RC_INT.slice(0, R_P - 1).map(u64le8))); // 200 B

const MULE_PK_BYTES = compileFn(IR_MULE_PK, {}).bytecode;
const CANON17_BYTES = compileFn(IR_CANON17, {}).bytecode;
const CANON17_OPS = [
  51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
  'BIN2NUM', P, 'MOD', 136, 'LSHIFTNUM',
  'SWAP', 'BIN2NUM', P, 'MOD', 'ADD', 136, 'LSHIFTNUM',
  'SWAP', 'BIN2NUM', P, 'MOD', 'ADD',
];
const FOLD5_C_OPS = [
  5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
  ...CANON17_OPS,
];
const MULE_PK_OPS = ['MUL', ...FOLD5_C_OPS];
const FOLD5_C_BYTES = asm(...FOLD5_C_OPS);

// Shared generic Goldilocks^3 / GKR / Horner IDs (defined in coreDefs on IN 0) + local AIR IDs:
const RFN = {
  PACK1: 58,
  FOLD5_C: 59,
  FOLD5_BIG: 60,
  UNP24_2: 61,
  EQ_BIT: 62,
  FOLD5_RAW: 63,
  UNP768: 64,
  UNP192: 65,
  E3_MUL_DOT3: 76,
  M_BLK_CC: 84,
  BUILD_D5: 85,
  ENC_MIN: 87,
  COMB4_GEN: 88,
  B5_DOT5: 89,
  M_ADD_CC: 90,
  COPY16: 93,
  B5_DOT3: 94,
  B5_ZERO4: 95,
  B5_DIFF4: 96,
  FUSED_IND: 97,
  DROP16: 68,
  POW11: 80,

  // Local DM-GL16 / RecCPU-AIR helpers (defined inside buildRecCpuAirBlob):
  MUL_HPUSH: 16,
  SBOX7_PK: 70,
  M4_PK: 71,
  APPLY_ME_RAW: 72,
  APPLY_ME_INV_NEG_RAW: 73,
  PART_STEP: 74,
  CANON4_ALT: 75,
  CANON3_ALT: 69,
  COL_SUM4: 77,
  RAW4: 78,
  HI7: 79,
  HI12: 67,
  HI10: 66,
  RC4_COMB_ADD: 83,
  BOOL_LOOP: 86,
  MI_INV_SM_STK: 91,
  M4_INV_NEG_RAW: 92,
};

const USED_CORE_IDS = [
  FN.UNPK_SK, FN.CANON17, FN.MULE_PK, FN.P_PK, FN.COLSK,
  HFN.UNPF_FAST, HFN.PK17_TO_24, HFN.MULE_RAW, HFN.SUB_PK, HFN.ADD_PK, HFN.ONE_M_PK,
  58, 59, 60, 61, 62, 63, 64, 65, 68,
  76, 80, 84, 85, 87, 88, 89, 90, 93, 94, 95, 96, 97,
];

// Shared generic Goldilocks^3 / GKR / Horner library defs carried on IN 0 (ZERO AIR/Poseidon2 specifics!):
export function buildRecCpuCoreDefs() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defRaw = (id, bodyBytes) => defs.push(asm(bodyBytes, id, 'DEFINE'));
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
  def(HFN.SUB_PK, 'SWAP', P_PACKED, 'ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');
  def(HFN.ADD_PK, 'ADD', FN.CANON17, 'INVOKE');
  def(HFN.ONE_M_PK, P_PK_P1, 'SWAP', 'SUB', FN.CANON17, 'INVOKE');

  def(RFN.PACK1, ...pack1);
  defRaw(RFN.FOLD5_C, FOLD5_C_BYTES);
  def(RFN.FOLD5_BIG,
    5 * SL, 'NUM2BIN',
    SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 3, 'ROLL', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', 7, 'MUL', 'ROT', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD',
    SHL, 'LSHIFTNUM', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ADD',
    SHL, 'LSHIFTNUM', 'ADD',
  );
  def(RFN.FOLD5_RAW,
    5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
  );
  def(RFN.UNP24_2,
    24, 'SPLIT', 'SWAP', ...pack1, 'SWAP', ...pack1,
  );
  {
    const u8 = [];
    for (let i = 0; i < 7; i++) u8.push(24, 'SPLIT', 'SWAP', ...pack1, 'SWAP');
    u8.push(...pack1);
    def(RFN.UNP192, ...u8);
  }
  def(RFN.UNP768,
    192, 'SPLIT', 'TOALTSTACK', RFN.UNP192, 'INVOKE',
    'FROMALTSTACK', 192, 'SPLIT', 'TOALTSTACK', RFN.UNP192, 'INVOKE',
    'FROMALTSTACK', 192, 'SPLIT', 'TOALTSTACK', RFN.UNP192, 'INVOKE',
    'FROMALTSTACK', RFN.UNP192, 'INVOKE',
  );
  defRaw(RFN.EQ_BIT, Uint8Array.from([
    ...asm('2DUP'), ...MULE_PK_BYTES,
    ...asm('DUP', 'ADD', 'SWAP', 'SUB', 'SWAP', 'SUB', P2_PK + 1n, 'ADD'),
    ...MULE_PK_BYTES,
  ]));
  def(RFN.COPY16,
    '1ADD',
    ...Array.from({length: 15}, () => ['DUP', 'PICK', 'SWAP']).flat(),
    '1SUB', 'PICK',
  );
  defRaw(RFN.BUILD_D5, Uint8Array.from([
    ...asm(
      ...Array.from({length: 4}, () => ['ROT', 2, 'PICK', 'PICK', 'MUL', 'ADD', 'SWAP', 2, 'SUB', 'SWAP']).flat(),
      'ROT', 'ROT', '1SUB', 'PICK', 'MUL', 'ADD',
    ),
    ...FOLD5_C_BYTES,
  ]));
  {
    const kb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2', 'p2', 'p1']);
    kb.pick('b0'); kb.pick('p2'); kb.op(2, null, 'MUL');
    kb.pick('b1'); kb.pick('p1'); kb.op(3, null, 'MUL', 'ADD');
    kb.pick('b2'); kb.op(2, 'u0', 'ADD', RFN.FOLD5_C, 'INVOKE');
    kb.pick('b0'); kb.pick('p1'); kb.op(2, null, 'MUL');
    kb.pick('b2'); kb.pick('p2'); kb.op(3, null, 'MUL', 7, 'MUL', 'ADD');
    kb.pick('b1'); kb.op(2, 'u1', 'ADD', RFN.FOLD5_C, 'INVOKE');
    kb.roll('b1'); kb.roll('p2'); kb.op(2, null, 'MUL');
    kb.roll('b2'); kb.roll('p1'); kb.op(3, null, 'MUL', 'ADD', 7, 'MUL');
    kb.roll('b0'); kb.op(2, 'u2', 'ADD', RFN.FOLD5_BIG, 'INVOKE');
    kb.roll('a0'); kb.pick('u0'); kb.op(2, null, 'MUL');
    kb.roll('a1'); kb.roll('u1'); kb.op(3, null, 'MUL', 'ADD');
    kb.roll('a2'); kb.roll('u2'); kb.op(3, 'hAB', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    def(RFN.E3_MUL_DOT3, ...kb.finish());
  }
  defRaw(RFN.M_BLK_CC, Uint8Array.from([...asm('MUL', 'ROT', 'ROT', 'MUL', 'ADD'), ...FOLD5_C_BYTES]));
  defRaw(RFN.M_ADD_CC, Uint8Array.from([...asm('ROT', 'ROT', 'MUL', 'ADD'), ...FOLD5_C_BYTES]));
  def(RFN.ENC_MIN, ...encMinPush);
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
  {
    const ops = ['ROT'];
    for (let k = 0; k < 4; k++) {
      ops.push(2, 'PICK', ...(k ? [k, 'SUB'] : []), 'PICK');
      ops.push(2, 'PICK', k + 1, 'ADD', 'PICK');
      ops.push('MUL', 'ADD');
    }
    ops.push('NIP', 'NIP');
    def(RFN.B5_ZERO4, ...ops);
    defRaw(RFN.B5_DOT5, Uint8Array.from([
      ...asm('OVER', 5, 'SUB', 'PICK', 'ROT', 'ROT', ...ops),
      ...FOLD5_C_BYTES,
    ]));
  }
  {
    const ops = [3, 'ROLL', P_PACKED, 'SWAP'];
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
  defRaw(RFN.B5_DOT3, Uint8Array.from([
    ...asm(
      'OVER', 'PICK',
      'OVER', '1ADD', 'PICK', 'MUL',
      2, 'PICK', 'PICK',
      2, 'PICK', 3, 'ADD', 'PICK', 'MUL', 'ADD',
      'ROT', 2, 'SUB', 'PICK', 'ADD', 'NIP',
    ),
    ...FOLD5_C_BYTES,
  ]));
  defRaw(RFN.FUSED_IND, Uint8Array.from([
    ...asm('BEGIN', 24, 'SPLIT', 'TOALTSTACK', ...pack1, 'SWAP', 24, 'SPLIT', 'TOALTSTACK', ...pack1),
    ...asm('TUCK', 'SWAP', 6, 'ROLL', 'ROT', 'ROT', '2DUP'),
    ...MULE_PK_BYTES,
    ...asm('DUP', 'ADD', 'SWAP', 'SUB', 'SWAP', 'SUB', P2_PK + 1n, 'ADD'),
    ...MULE_PK_BYTES,
    ...asm('TOALTSTACK', 'DUP', 4, 'ROLL', 'SWAP', P_PK_P1, 'SWAP', 'SUB'),
    ...MULE_PK_BYTES,
    ...asm(
      'TOALTSTACK',
      'OVER', 'LSHIFTNUM', 'ROT', 'ADD',
      'SWAP', '1ADD',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SWAP', '2SWAP',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
      'UNTIL', '2DROP',
    ),
  ]));
  def(RFN.DROP16, '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP');
  def(RFN.POW11,
    1, 'SWAP',
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 2, 'PICK', FN.MULE_PK, 'INVOKE',
    'OVER', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 4, 'PICK', FN.MULE_PK, 'INVOKE',
    2, 'PICK', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 6, 'PICK', FN.MULE_PK, 'INVOKE',
    3, 'PICK', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 8, 'PICK', FN.MULE_PK, 'INVOKE',
    4, 'PICK', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 10, 'PICK', FN.MULE_PK, 'INVOKE',
    3, 'PICK', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}

export function buildRecCpuAirBlob({
  romHash,
  logRows = 15,
  compact = true,
  reservedIds = new Set(),
  entryId = 98,
} = {}) {
  if (!romHash || romHash.length !== 5) throw new Error('buildRecCpuAirBlob requires romHash[5]');
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defRaw = (id, bodyBytes) => defs.push(asm(bodyBytes, id, 'DEFINE'));

  const hPushId = !reservedIds.has(0) ? 0 : 124;

  // 16. MUL_HPUSH (1-byte ID: fused MULE_RAW + H_PUSH -> saves -46 B in blobRaw!)
  def(RFN.MUL_HPUSH,
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    hPushId, 'INVOKE',
  );

  // 70. SBOX7_PK (1x inlined MULE_PK + 2x global MULE_PK + inlined MULE_RAW tail -> optimal byte/op balance!)
  defRaw(RFN.SBOX7_PK, Uint8Array.from([
    ...asm('DUP', 'DUP'), ...MULE_PK_BYTES,
    ...asm('DUP', 'DUP', FN.MULE_PK, 'INVOKE'),
    ...asm('ROT', 'ROT', FN.MULE_PK, 'INVOKE'),
    ...asm('MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD'),
  ]));

  // 71. M4_PK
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

  // 77. COL_SUM4
  def(RFN.COL_SUM4,
    4, 'BEGIN',
      16, 'PICK', 13, 'PICK', 'ADD', 9, 'PICK', 'ADD', 5, 'PICK', 'ADD',
      'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',
  );

  // 72. APPLY_ME_RAW (unrolled 4x M4_PK -> -40 ops!)
  def(RFN.APPLY_ME_RAW,
    RFN.M4_PK, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    RFN.M4_PK, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    RFN.M4_PK, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    RFN.M4_PK, 'INVOKE',
    ...Array(12).fill('FROMALTSTACK'),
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

  // 92. M4_INV_NEG_RAW (factored: 3*(x0+x1+x2+x3) + 7*(2*d + 28*P_PK - 2*c - a), reusing caller's 4*P_PK!)
  def(RFN.M4_INV_NEG_RAW,
    3, 'PICK', 3, 'PICK', 'ADD', 2, 'PICK', 'ADD', 'OVER', 'ADD', 3, 'MUL',
    6, 'PICK', 7, 'MUL', 4,
    'BEGIN',
      3, 'PICK', 'DUP', 'ADD', 2, 'PICK', 'ADD',
      5, 'PICK', 'DUP', 'ADD', 'SUB',
      7, 'PICK', 'SUB', 7, 'MUL',
      3, 'PICK', 'ADD', NEG_INV_175, 'MUL', 'TOALTSTACK',
      6, 'ROLL', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      '1SUB', 'DUP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', '2SWAP', 'SWAP',
  );

  // 73. APPLY_ME_INV_NEG_RAW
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

  // 74. Fused PART_STEP (8-byte RC_INT + global CANON17 -> saves -56 B!)
  {
    const sbox = [
      8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      3, 'ROLL', 'ADD', RFN.SBOX7_PK, 'INVOKE',
      2, 'PICK', 'PICK',
      'TUCK', 'SUB', P_PACKED, 'ADD', hPushId, 'INVOKE',
      'SWAP', 'TOALTSTACK',
      'SWAP', '1SUB', 'TOALTSTACK',
    ];
    const pre = ['DUP'];
    for (let d = 2; d <= 16; d++) pre.push(d, 'PICK', 'ADD');
    const post = [
      'DUP', 'ROT', 'DUP', 'ADD', 'SUB',
      P2_PK, 'ADD', 'TOALTSTACK',
    ];
    for (let i = 15; i >= 3; i--) post.push('SWAP', i - 1, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK');
    post.push('SWAP', 'DUP', 'ADD', 'OVER', 'ADD', 'TOALTSTACK');
    post.push('ADD');
    for (let i = 0; i < 15; i++) post.push('FROMALTSTACK');
    def(RFN.PART_STEP, ...sbox, ...pre, FN.CANON17, 'INVOKE', ...post);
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

  // 78, 79, 67, 66. Compact Group 3 partial-round schedulers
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
  def(RFN.HI10,
    RFN.PART_STEP, 'INVOKE',
    'TOALTSTACK', RFN.CANON4_ALT, 'INVOKE', RFN.CANON3_ALT, 'INVOKE', RFN.CANON3_ALT, 'INVOKE',
    ...Array(13).fill('FROMALTSTACK'),
  );

  // 91. MI_INV_SM_STK (single-counter loop: dBase + sh === depth(n_{15-sh})!)
  def(RFN.MI_INV_SM_STK,
    'DUP', 13, 'ADD', 'PICK', 'DUP', 'TOALTSTACK',
    13, 'LSHIFTNUM', FN.P_PK, 'INVOKE', 13, 'LSHIFTNUM', 'SWAP', 'SUB',
    14,
    'BEGIN',
      2, 'PICK', 'OVER', 'ADD', 'PICK',
      'OVER', 'LSHIFTNUM', 'ROT', 'ADD', 'SWAP',
      '1SUB', 'DUP', -1, 'NUMEQUAL',
    'UNTIL',
    'DROP', 'NIP',
    FN.CANON17, 'INVOKE', INV_40959, 'MUL', FN.CANON17, 'INVOKE',
    'DUP', 'FROMALTSTACK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', INV_2, 'MUL', FN.CANON17, 'INVOKE',
  );

  // 83. RC4_COMB_ADD (8-byte constants + global CANON17 -> saves -150 B w/ RC_FULL!)
  def(RFN.RC4_COMB_ADD,
    24, 'SPLIT', B0, 'CAT', 'BIN2NUM', 7, 'PICK', 'MUL',
    'SWAP', 16, 'SPLIT', B0, 'CAT', 'BIN2NUM', 7, 'PICK', 'MUL', 'ROT', 'ADD',
    'SWAP', 8, 'SPLIT', B0, 'CAT', 'BIN2NUM', 6, 'PICK', 'MUL', 'ROT', 'ADD',
    'SWAP', B0, 'CAT', 'BIN2NUM', 'ADD',
    'ADD',
    FN.CANON17, 'INVOKE',
  );

  // 86. BOOL_LOOP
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

  // ========================================================================= MAIN ENTRY (`entryId`)
  // Stack in: [rzc, rlf, col, nxt, chals]
  const sb = new StackBuilder(['rzc', 'rlf', 'col', 'nxt', 'chals']);

  const SUBR = ['SUB', FN.P_PK, 'INVOKE', 'ADD'];
  const OMR  = [FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB'];
  let hasPPk = false;
  const mul  = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, FN.MULE_PK, 'INVOKE'); };
  const mulR = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.MULE_RAW, 'INVOKE'); };
  const addPPk = (out = null) => { sb.pick('pPk'); sb.op(2, out, 'ADD'); };
  const subC = (k, out = null) => {
    sb.op(1, null, ...(k === 1 ? ['1SUB'] : [k, 'SUB']));
    addPPk(out);
  };
  const subTop = (out = null) => { sb.op(2, null, 'SUB'); addPPk(out); };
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
  const mulH = (a, b) => { sb.pick(a); sb.pick(b); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE'); accIsCanon = false; };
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
    for (let k = 0; k < rem; k++) {
      sb.pick(`${prefix}${base + off + k}`);
      b5Term(pIdx - off - k);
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

  const b5Dot5 = (startName, outName = null) => {
    const dV = sb.depth(startName) + 3;
    const dP = sb.depth('p4') + 3;
    sb.push(null, dV); sb.push(null, dP);
    sb.op(2, outName, RFN.B5_DOT5, 'INVOKE');
  };

  const emitBoolLoop = (vars) => {
    for (let i = vars.length - 1; i >= 0; i--) sb.pick(vars[i]);
    sb.push(null, vars.length);
    sb.op(vars.length + 1, [], RFN.BOOL_LOOP, 'INVOKE');
    accIsCanon = false;
  };

  // ---------------- 1. Unpack chals & Single-eq0 Fused Row Indicators (keeping rz0, rz1!) + eq(r_leaf, r_zc) ----------------
  sb.roll('chals');
  sb.op(1, ['al24', 'gam', 'bet', 'lam'],
    24, 'SPLIT', 'SWAP', 'TOALTSTACK',
    24, 'SPLIT', 'TOALTSTACK', RFN.PACK1, 'INVOKE', 'FROMALTSTACK',
    RFN.UNP24_2, 'INVOKE',
    'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
  );

  sb.roll('rzc');
  sb.op(1, ['rz0', 'rz1', 'rzLo8', 'r10', 'r11', 'rzHi'],
    48, 'SPLIT', 'SWAP', RFN.UNP24_2, 'INVOKE', 'ROT',
    192, 'SPLIT',
    48, 'SPLIT', 'SWAP', RFN.UNP24_2, 'INVOKE', 'ROT',
  );
  sb.roll('rlf');
  sb.op(1, ['rl0', 'rl1', 'rlLo8', 'rl10', 'rl11', 'rlHi'],
    48, 'SPLIT', 'SWAP', RFN.UNP24_2, 'INVOKE', 'ROT',
    192, 'SPLIT',
    48, 'SPLIT', 'SWAP', RFN.UNP24_2, 'INVOKE', 'ROT',
  );

  sb.pick('rz0'); sb.roll('rl0');
  sb.op(2, 'eqL',
    '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
    'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD', FN.CANON17, 'INVOKE',
  );
  sb.roll('eqL'); sb.pick('rz1'); sb.roll('rl1'); sb.op(3, 'eqL', RFN.EQ_BIT, 'INVOKE');
  om('rz0'); om('rz1'); sb.op(2, 'lo10_0', FN.MULE_PK, 'INVOKE');
  sb.pick('rz0'); sb.pick('rz1'); sb.op(2, 'clk', 'DUP', 'ADD', 'ADD');
  sb.push('sh', 2);
  sb.roll('rzLo8'); sb.roll('rlLo8');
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
    sb.roll('rz12'); sb.op(1, 'hi12_0', ...OMR);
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
  subR('hi12_0', 'r11Hi0', 'isTbl');             // < 2*P!
  sb.roll('r10'); sb.pick('r11Hi0'); sb.op(2, 'isExStWin', FN.MULE_PK, 'INVOKE');
  subR('r11Hi0', 'isExStWin', 'isBootWin');      // < 2*P!
  sb.roll('hi12_0'); sb.op(1, null, ...OMR);
  sb.pick('isExStWin'); sb.op(2, 'isExecWin', 'ADD', FN.CANON17, 'INVOKE'); // canonical < P!
  sb.drop('r11Hi0');
  mul('lo10_0', 'isBootWin', 'eqBootStart');
  sb.roll('lo10_0'); sb.roll('isExStWin'); sb.op(2, 'eqExecStart', FN.MULE_PK, 'INVOKE');

  // ---------------- 2. Unpack col[0..63] & nxt[0..31] ONCE (unrolled UNP192!) ----------------
  sb.roll('col');
  sb.op(1, Array.from({length: 64}, (_, i) => `c${i}`),
    768, 'SPLIT', 'TOALTSTACK', RFN.UNP768, 'INVOKE', 'FROMALTSTACK', RFN.UNP768, 'INVOKE',
  );
  sb.roll('nxt');
  sb.op(1, Array.from({length: 32}, (_, i) => `n${i}`), RFN.UNP768, 'INVOKE');

  // ---------------- 3. 4-Fraction GKR Leaf + leafEqComb_24B ----------------
  sb.op(0, 'pPk', FN.P_PK, 'INVOKE');
  hasPPk = true;
  {
    sb.pick('gam'); sb.op(1, 'g2', 'DUP', FN.MULE_PK, 'INVOKE');
    mul('g2', 'gam', 'g3');
    sb.pick('g2'); sb.op(1, 'g4', 'DUP', FN.MULE_PK, 'INVOKE');
    mul('g4', 'gam', 'g5');

    sb.pick('isTbl'); sb.op(1, null, 3, 'MUL', '1ADD');
    sb.pick('gam'); sb.pick(C(COL.PC)); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('g2'); sb.pick(C(COL.INSTR_PACK)); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick('bet'); sb.op(2, null, 'SWAP', 'SUB'); addPPk('d0');

    const buildD5 = (baseCol, outName) => {
      sb.pick('g5'); sb.pick('g4'); sb.pick('g3'); sb.pick('g2'); sb.pick('gam');
      sb.push(null, sb.depth(C(baseCol)) + 2);
      sb.pick(C(COL.TAG12));
      sb.op(7, null, RFN.BUILD_D5, 'INVOKE');
      sb.pick('bet'); sb.op(2, null, 'SWAP', 'SUB'); addPPk(outName);
    };
    buildD5(COL.F1_A, 'd1');
    buildD5(COL.F2_A, 'd2');

    sb.pick('pPk'); sb.op(1, null, 6, 'MUL', 4, 'ADD');
    sb.pick('isBootWin'); sb.op(2, null, 3, 'MUL', 'SUB');
    sb.pick('gam'); sb.pick(C(COL.F3_A)); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('g2'); sb.pick(C(COL.F3_V0)); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick('bet'); sb.op(2, null, 'SWAP', 'SUB'); addPPk('d3');

    sb.drop('gam'); sb.drop('bet'); sb.drop('g2'); sb.drop('g3'); sb.drop('g4'); sb.drop('g5');
    sb.pick(C(COL.M0)); sb.pick(C(COL.M1)); sb.pick(C(COL.M2)); sb.pick(C(COL.M3));
    sb.roll('d0'); sb.roll('d1'); sb.roll('d2'); sb.roll('d3');
    sb.roll('lam');
    sb.op(9, null, RFN.COMB4_GEN, 'INVOKE');
    sb.roll('eqLeaf'); sb.op(2, 'leafEq24', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  }

  // ---------------- 4. Precompute COLSK(alphaAir), p0..p11, a16, a32 & Interleaved Runtime H_PUSH Closure ----------------
  sb.roll('al24'); sb.op(1, ['p1', 'A1', 'A2'], HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');
  {
    const hHead = asm('FROMALTSTACK', 3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT', 'BIN2NUM', P, 'MOD');
    const hMid1 = asm('MUL', 'SWAP', 'BIN2NUM', P, 'MOD');
    const hMid2 = asm('MUL', 'ADD', 'SWAP', 'BIN2NUM', P, 'MOD');
    const hEnd  = asm('MUL', 'ADD', 'ADD', 'TOALTSTACK');
    sb.pick('p1'); sb.roll('A1'); sb.roll('A2');
    sb.op(3, [],
      RFN.ENC_MIN, 'INVOKE', hHead, 'SWAP', 'CAT', hMid1, 'CAT', 'TOALTSTACK',
      RFN.ENC_MIN, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', hMid2, 'CAT', 'TOALTSTACK',
      RFN.ENC_MIN, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', hEnd, 'CAT',
      hPushId, 'DEFINE',
      0, 'TOALTSTACK',
    );
    accIsCanon = true;
  }
  sb.roll('p1');
  sb.op(1, [...Array.from({length: 12}, (_, i) => `p${i}`), 'a16', 'a32'], RFN.POW11, 'INVOKE');

  // ========================================================================= GROUP 1 (10 constraints!)
  addR(C(COL.IS_FULL2), C(COL.IS_PART), 'nonCpu'); // < 2*P!
  sb.pick('pPk'); sb.pick('nonCpu'); sb.op(2, 'isCpu', 'SWAP', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB'); // < 3*P!
  sb.pick(C(COL.C_ALU)); sb.pick(C(COL.C_BF)); sb.pick(C(COL.C_DM));
  sb.op(3, 'cSum', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  mul('isCpu', 'isExecWin', 'isExec');
  subR('isExec', 'cSum', 'cSys');                  // < 2*P!

  emitBoolLoop([C(COL.IS_FULL2), C(COL.IS_PART)]);
  mulH(C(COL.IS_FULL2), C(COL.IS_PART));
  mulH('isCpu', C(COL.PERM_STEP));
  mulH('isTbl', 'nonCpu');

  emitBoolLoop([C(COL.C_ALU), C(COL.C_BF), C(COL.C_DM), 'cSum']);
  om('isExec'); sb.roll('cSum'); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE'); accIsCanon = false;

  // Precompute Boot (`128 x 8` analytic mod-8) & Execution sub-selectors
  sb.roll('isBootWin'); sb.roll('isCpu'); sb.op(2, 'isBC', FN.MULE_PK, 'INVOKE');
  mul('isBC', 'rz1', 'bootP');
  subR('isBC', 'bootP', 'bootAB');               // < 2*P!
  mul('bootAB', 'rz0', 'bootB');
  subR('bootAB', 'bootB', 'bootA');              // < 3*P!

  mul(C(COL.S0), C(COL.S1), 'sub11');
  subR(C(COL.S0), 'sub11', 'sub10');             // < 2*P!
  subR(C(COL.S1), 'sub11', 'sub01');             // < 2*P!
  sb.pick('sub11'); sb.pick(C(COL.S0)); sb.pick(C(COL.S1));
  sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'sub00', 'DUP', 'ADD', '1ADD', 'ADD'); // < 3*P!

  mul(C(COL.C_BF), 'sub10', 'opBf');
  mul(C(COL.C_BF), 'sub01', 'opRot');
  mul(C(COL.C_DM), 'sub10', 'opAbs');
  mul('opAbs', C(COL.RB1), 'opAbsP');
  subR('opAbs', 'opAbsP'); sb.op(1, 'opAbsS', FN.CANON17, 'INVOKE'); // canonical < P!
  sb.drop('opAbs');
  mul(C(COL.C_DM), 'sub01', 'opM3');
  mul(C(COL.C_DM), 'sub11', 'opSetSc');
  mul('cSys', 'sub10', 'opPub');
  mul('cSys', 'sub01', 'opLoop');
  mul('cSys', 'sub11', 'opHalt');
  sb.pick('cSys'); sb.pick('opPub'); sb.pick('opLoop'); sb.pick('opHalt');
  sb.op(4, null, 'ADD', 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'opRng', 3, 'MUL', 'ADD'); // < 5*P!

  // ========================================================================= GROUP 2 (41) + GROUP 2b `anyPerm` (16 + 3 = 19)
  {
    mul('a32', 'p9', 'a41');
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

    // Single compact 2-half loop over [RC_FULL_HI, RC_FULL_LO] with hoisted pPk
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
          32, 'SPLIT', 'SWAP',
          2, 'PICK', offS + 1, 'ADD', 'PICK', 'SWAP',
          RFN.RC4_COMB_ADD, 'INVOKE',
          RFN.SBOX7_PK, 'INVOKE',
          2, 'PICK', offT + 1, 'ADD', 'PICK',
          'SUB', 7, 'PICK', 'ADD', hPushId, 'INVOKE',
          32, 'SPLIT', 'SWAP',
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

    // Group 2b: Split 16 (S[0..15]) + 3 (nxt[PS, F2, PT]) -> DELETES 2x MULE_PK (a16*p3 & H_m3*p3 = -17k ops!)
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
    popAccCanon();
    sb.renameTop(1, ['sub16']);
    sb.roll('accS'); sb.op(1, [], 'TOALTSTACK');
    accIsCanon = true;
    sb.op(33, ['sub16'],
      'TOALTSTACK', RFN.DROP16, 'INVOKE', RFN.DROP16, 'INVOKE', 'FROMALTSTACK',
    );

    // Precompute shared Group 6 E3_MULs (Pmul, Peq, Pbf) + hR0..hR7 + hAbs9 HERE so Group 2b reuses hR0,hR2..hR7,hAbs9!
    // Copy R1 (c3..c5) & R2 (c6..c8) onto top of stack ONCE so all Pmul/eqTerm picks use 1-2B shallow depths!
    sb.pick(C(3)); sb.renameTop(1, ['_a0']);
    sb.pick(C(4)); sb.renameTop(1, ['_a1']);
    sb.pick(C(5)); sb.renameTop(1, ['_a2']);
    sb.pick(C(6)); sb.renameTop(1, ['_b0']);
    sb.pick(C(7)); sb.renameTop(1, ['_b1']);
    sb.pick(C(8)); sb.renameTop(1, ['_b2']);
    // Pmul = E3_MUL(R1, R2) = (pm0, pm1, pm2)
    sb.pick('_a1'); sb.pick('_b2'); sb.op(2, null, 'MUL');
    sb.pick('_a2'); sb.pick('_b1'); sb.op(3, null, 'MUL', 'ADD', 7, 'MUL');
    sb.pick('_a0'); sb.pick('_b0'); sb.op(3, 'pm0', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');
    sb.pick('_a2'); sb.pick('_b2'); sb.op(2, null, 'MUL', 7, 'MUL');
    sb.pick('_a0'); sb.pick('_b1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('_a1'); sb.pick('_b0'); sb.op(3, 'pm1', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');
    sb.pick('_a0'); sb.pick('_b2'); sb.op(2, null, 'MUL');
    sb.pick('_a1'); sb.pick('_b1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('_a2'); sb.pick('_b0'); sb.op(3, 'pm2', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    sb.pick('pm0'); sb.pick('p2'); sb.op(2, null, 'MUL');
    sb.pick('pm1'); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('pm2'); sb.op(2, 'hPm', 'ADD', RFN.FOLD5_C, 'INVOKE');

    // eqTerm = (1,0,0) - R1 - R2 + 2*Pmul (canonical < P!), then E3_MUL_DOT3(eqTerm, R0, p2, p1) -> (hR0, hPeq)!
    sb.roll('pm0'); sb.op(1, null, 'DUP', 'ADD', '1ADD');
    sb.roll('_a0'); sb.roll('_b0'); sb.op(3, null, 'ADD', 'SUB');
    sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    sb.roll('pm1'); sb.op(1, null, 'DUP', 'ADD');
    sb.roll('_a1'); sb.roll('_b1'); sb.op(3, null, 'ADD', 'SUB');
    sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    sb.roll('pm2'); sb.op(1, null, 'DUP', 'ADD');
    sb.roll('_a2'); sb.roll('_b2'); sb.op(3, null, 'ADD', 'SUB');
    sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick(C(0)); sb.pick(C(1)); sb.pick(C(2));
    sb.pick('p2'); sb.pick('p1');
    sb.op(8, ['hR0', 'hPeq'], RFN.E3_MUL_DOT3, 'INVOKE');

    b5Dot3(C(6), 'hR2');

    for (let L = 0; L < 3; L++) subR(C(3 + L), C(6 + L), `dm${L}`);
    sb.roll('dm0'); sb.roll('dm1'); sb.roll('dm2');
    sb.pick(C(9)); sb.pick(C(10)); sb.pick(C(11));
    sb.pick('p2'); sb.pick('p1');
    sb.op(8, ['hR3', '_hPb0'], RFN.E3_MUL_DOT3, 'INVOKE');
    sb.roll('_hPb0'); sb.pick(C(COL.IMM)); sb.op(2, 'hPb', FN.MULE_PK, 'INVOKE');

    b5Dot3(C(12), 'hR4');
    b5Dot3(C(20), 'hR5');
    b5Dot3(C(23), 'hR6');
    b5Dot3(C(26), 'hR7');

    // hBootW012 = canon(w0*p2 + w1*p1 + w2) (reused in Group 6 bootA/bootB!)
    sb.pick(C(COL.INSTR_PACK)); sb.pick('p2'); sb.op(2, null, 'MUL');
    sb.pick(C(COL.F1_V0)); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(COL.F2_V0)); sb.op(2, 'hBW012', 'ADD', RFN.FOLD5_C, 'INVOKE');

    // MERKLE3_STEP: derive hS0, hR56, hS5_15 directly from hR0, hR2, hR3, hR4, hR5
    sb.pick('hR0'); sb.pick('p2'); sb.op(2, null, 'MUL');
    sb.pick(C(3)); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(4)); sb.op(2, 'hS0', 'ADD', RFN.FOLD5_C, 'INVOKE');

    sb.pick('hR5'); sb.pick('p2'); sb.op(2, null, 'MUL');
    sb.pick(C(23)); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(24)); sb.op(2, 'hR56', 'ADD', RFN.FOLD5_C, 'INVOKE');

    sb.pick(C(5)); sb.pick('p10'); sb.op(2, null, 'MUL');
    sb.pick('hR2'); sb.pick('p7'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('hR3'); sb.pick('p4'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('hR4'); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(15)); sb.op(2, '_hS515', 'ADD', RFN.FOLD5_C, 'INVOKE');

    b5Dot5(C(42), 'hSib0');
    // Share B5_ZERO4(c47..c50) for BOTH hSib1 (= hAdvLo4*p1 + c51) AND hAdv9 (= hSib0*p4 + hAdvLo4)!
    sb.push(null, 0); b5Zero(C(47), 3, 4); sb.op(1, '_hAdv4', RFN.FOLD5_C, 'INVOKE');
    sb.pick('_hAdv4'); sb.pick('p1'); sb.op(2, null, 'MUL');
    sb.pick(C(51)); sb.op(2, 'hSib1', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick('hSib0'); sb.pick('p4'); sb.op(2, null, 'MUL');
    sb.roll('_hAdv4'); sb.op(2, '_hAdv9', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick('hR5'); sb.pick('p6'); sb.op(2, null, 'MUL');
    sb.pick('hR6'); sb.pick('p3'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('hR7'); sb.op(2, '_hR567', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick(C(COL.RB0)); sb.roll('_hAdv9'); sb.pick('_hR567'); subTop(); sb.op(2, null, 'MUL');
    sb.roll('_hR567'); sb.op(2, 'hAbs9', 'ADD', RFN.FOLD5_C, 'INVOKE');

    addR('hS0', 'hR56', 'hCur');
    addR(C(COL.DT_B0), C(COL.DT_B1), '_t01');
    sb.roll('_t01'); sb.pick('hSib0'); sb.pick('hCur'); sb.op(2, null, 'SUB');
    sb.pick('pPk'); sb.op(3, null, 'DUP', 'ADD', 'ADD', 'MUL');
    sb.pick('hCur'); sb.op(2, 'hX0', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick(C(COL.DT_B0)); subR('hCur', 'hSib0'); sb.op(2, null, 'MUL');
    sb.pick(C(COL.DT_B1)); subR('hSib1', 'hSib0'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('hSib0'); sb.op(2, '_hX1', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick(C(COL.DT_B1)); subR('hCur', 'hSib1'); sb.op(2, null, 'MUL');
    sb.roll('hSib1'); sb.op(2, '_hX2', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.drop('hCur');

    // H_m3Delta_16 (NO * p3 MULE_PK! directly aligned to 16 lanes!)
    subR('hX0', 'hS0'); sb.pick('p11'); sb.op(2, null, 'MUL');
    sb.roll('_hX1'); sb.pick('p6'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('_hX2'); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('pPk'); sb.roll('_hS515'); sb.op(3, '_hM3D', 'SUB', DOMAIN_NODE_3, 'ADD', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.drop('hS0');

    // Merge 16 constraints with a16 directly (opPerm + opM3 + opAbsPerm === cDm - opAbsStay - opSetSc!)
    sb.pick('bootP'); sb.pick(C(COL.C_DM)); sb.op(2, null, 'ADD');
    sb.pick('opAbsS'); sb.pick('opSetSc'); sb.op(3, null, 'ADD', 'SUB');
    sb.pick('pPk'); sb.op(2, '_anyP', 'DUP', 'ADD', 'ADD'); // < 4*P!
    sb.pick('_anyP'); sb.roll('sub16'); sb.op(2, null, 'MUL');
    sb.pick('bootP'); mul('hBW012', 'p5'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('opM3'); sb.roll('_hM3D'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('opAbsP'); mul('hAbs9', 'p7'); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(16, null);

    // Remaining 3 constraints of Group 2b: anyPerm * (nxt[PS]-1, nxt[F2]-1, nxt[PT])
    sb.push(null, 0);
    sb.pick(N(COL.PERM_STEP)); subC(1); b5Term(2);
    sb.pick(N(COL.IS_FULL2));  subC(1); b5Term(1);
    sb.pick(N(COL.IS_PART)); b5Term(0);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(3, '_anyP');
    sb.drop('_anyP');
  }

  // ========================================================================= GROUP 3: DM-GL16 Partial Rounds (45 constraints)
  {
    sb.push(null, sb.depth('n15') + 3);
    sb.op(1, ['sSm', 'u0'], RFN.MI_INV_SM_STK, 'INVOKE');

    beginSub();
    sb.push(null, 0);
    sb.pick(C(COL.PERM_STEP)); subC(3); b5Term(3);
    sb.pick(N(COL.PERM_STEP)); subC(4); b5Term(2);
    sb.pick(N(COL.IS_FULL2));  subC(1); b5Term(1);
    sb.pick(N(COL.IS_PART)); b5Term(0);
    sb.op(1, [], RFN.FOLD5_C, 'INVOKE', 'FROMALTSTACK', 'DROP', 'TOALTSTACK');
    accIsCanon = true;

    sb.push(null, sb.depth('c0'));
    sb.op(1, Array.from({length: 16}, () => null), RFN.COPY16, 'INVOKE', 15, 'ROLL');
    const dY0 = sb.depth('c32') + 2;
    sb.push(null, dY0);
    sb.push(null, RC_INT25_BLOB);
    sb.op(18, Array.from({length: 16}, () => null),
      RFN.RAW4, 'INVOKE', RFN.HI7, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.HI12, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.HI7, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.HI10, 'INVOKE',
      RFN.RAW4, 'INVOKE', RFN.PART_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', '2DROP',
    );
    sb.pick('u0');
    sb.op(2, [], 'SWAP', RC_INT[R_P - 1], 'ADD', RFN.SBOX7_PK, 'INVOKE', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', hPushId, 'INVOKE');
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
    sb.roll('accS'); sb.roll('a41'); sb.pick('p4'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick(C(COL.IS_PART));
    sb.push(null, 'FROMALTSTACK');
    if (!accIsCanon) sb.op(1, null, FN.CANON17, 'INVOKE');
    sb.op(4, [], RFN.M_BLK_CC, 'INVOKE', 'TOALTSTACK');
    accIsCanon = true;
    sb.drop('sSm'); sb.drop('u0');
  }

  // ========================================================================= GROUP 4: Table Window (7) & Boot Start (17) = 24 constraints
  {
    sb.push(null, 0);
    subR(C(COL.PC), 'clk'); b5Term(6);
    subR(C(COL.F1_A), 'clk'); b5Term(5);
    subR(C(COL.F2_A), C(COL.F1_A)); b5Term(4);
    sb.pick(C(COL.F3_A)); sb.pick('clk'); sb.op(2, null, 2048, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); b5Term(3);
    sb.pick(C(COL.INSTR_PACK)); b5Term(2);
    sb.pick(C(COL.M1)); subC(1); b5Term(1);
    sb.pick(C(COL.M2)); sb.op(1, null, '1ADD'); b5Term(0);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(7, 'isTbl');

    sb.push(null, 0); b5Zero(C(0), 10, 11); sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(11, 'eqBootStart');
    sb.push(null, 0);
    sb.pick(C(11)); subC(DOMAIN_ROM); b5Term(5);
    b5Zero(C(12), 4, 4);
    sb.pick('nonCpu'); b5Term(0);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(6, 'eqBootStart');
    sb.drop('eqBootStart');
  }

  // ========================================================================= GROUP 5: ROM_EMIT4 Boot + nonCpu M0..M3 + eqExecStart (17 constraints)
  {
    // 3 consecutive M0..M2 via B5_DOT3 + mergeCanonSub (-8.4k ops) + 1 direct M3
    b5Dot3(C(COL.M0));
    mergeCanonSub(3, 'nonCpu');
    sb.roll('nonCpu'); sb.roll('bootP'); sb.op(2, null, 'ADD');
    sb.pick(C(COL.M3)); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');
    accIsCanon = false;

    sb.push(null, 0);
    sb.pick(C(COL.PC)); sb.op(1, null, 3, 'LSHIFTNUM');
    sb.pick('clk'); sb.op(2, null, 11, 'MUL', 'SUB');
    sb.roll('rz0'); sb.op(2, null, 21, 'MUL', 'SUB');
    sb.roll('rz1'); sb.op(2, null, 42, 'MUL', 'SUB');
    sb.pick('pPk'); sb.op(2, null, 75, 'MUL', 22520, 'ADD', 'ADD', FN.CANON17, 'INVOKE'); b5Term(4);
    subR(C(COL.F1_A), C(COL.PC)); subC(1); b5Term(3);
    subR(C(COL.F2_A), C(COL.PC)); subC(2); b5Term(2);
    subR(C(COL.F3_A), C(COL.PC)); subC(3); b5Term(1);
    sb.pick(C(COL.TAG12)); subC(1); b5Term(0);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(5, 'isBC');

    const romBlob = Uint8Array.from(Buffer.concat(romHash.map(u64le9)));
    const dC0Rom = sb.depth('c0') + 5;
    const dP7Rom = sb.depth('p7') + 5;
    sb.pick('pPk');
    sb.push(null, dC0Rom);
    sb.push(null, dP7Rom);
    sb.push(null, 0);
    sb.push(null, romBlob);
    sb.op(5, null,
      'BEGIN',
        9, 'SPLIT', 'SWAP', 'BIN2NUM',
        4, 'PICK', '1ADD', 'PICK', 'SWAP', 'SUB', 5, 'PICK', 'ADD',
        3, 'PICK', '1ADD', 'PICK', 'MUL',
        'ROT', 'ADD', 'SWAP',
        '2SWAP', '1ADD', 'SWAP', '1SUB', 'SWAP', '2SWAP',
        'SIZE', 'NOT',
      'UNTIL', 'DROP', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    );
    addR(C(COL.IS_FULL2), C(COL.IS_PART)); b5Term(2);
    sb.pick(C(COL.PC)); subC(1); b5Term(1);
    sb.pick(C(COL.LOOP_CNT)); b5Term(0);
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(8, 'eqExecStart');
    sb.drop('eqExecStart');
  }

  // ========================================================================= GROUP 6: Direct-VLIW Execution + MERKLE3 + ADV_EF + ASSERT_ZERO (79 constraints!)
  {
    addR(C(COL.MEM_LD), C(COL.MEM_ST), 'isMem');
    mul('isExec', C(COL.MEM_LD), 'exLd');
    mul('isExec', C(COL.MEM_ST), 'exSt');
    addR('exLd', 'exSt', 'exMem');

    // 11 bools via endSubMerge(11, 'isExec') (uses p11 directly -> NO p11*p2 MULE_PK!) + 2 direct MULE_RAW + hPushId!
    beginSub();
    emitBoolLoop([C(COL.S0), C(COL.S1), C(COL.RB0), C(COL.RB1), C(COL.MEM_LD), C(COL.MEM_ST), C(COL.USE_PTR1), C(COL.INC_PTR), C(COL.DT_B0), C(COL.DT_B1), C(COL.DT_B2)]);
    endSubMerge(11, 'isExec');

    mulH('exLd', C(COL.MEM_ST));
    {
      const fields = [C(COL.IMM), C(COL.INC_PTR), C(COL.USE_PTR1), C(COL.MEM_ST), C(COL.MEM_LD), C(COL.RB1), C(COL.RB0), C(COL.S1), C(COL.S0), C(COL.C_DM), C(COL.C_BF), C(COL.C_ALU)];
      sb.pick(fields[0]);
      for (let i = 1; i < fields.length; i++) {
        sb.op(1, null, 'DUP', 'ADD');
        sb.pick(fields[i]);
        sb.op(2, null, 'ADD');
      }
      sb.pick(C(COL.INSTR_PACK)); sb.op(2, null, 'SWAP', 'SUB'); sb.pick('pPk');
      sb.op(2, null, 12, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
      sb.pick('isExec'); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');
    }

    // 4 guards + 4 LogUp numerators
    sb.pick(C(COL.C_DM)); sb.roll('cSys'); sb.pick('opRot'); sb.op(3, null, 'ADD', 'ADD');
    sb.roll('isMem'); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');
    mul(C(COL.DT_B0), C(COL.DT_B1)); sb.pick('opM3'); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');
    addR('isTbl', 'isExec');
    sb.pick(C(COL.TAG12)); sb.pick(C(COL.M1)); sb.pick(C(COL.M2)); sb.op(3, null, 'ADD', 'ADD');
    sb.pick('pPk'); sb.op(2, null, 'DUP', 'ADD', 2, 'SUB', 'ADD');
    sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');
    sb.pick('isTbl'); sb.pick('exMem'); sb.pick('opRng'); sb.op(3, null, 'ADD', 'ADD');
    sb.pick(C(COL.F3_V0)); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');

    mulR('isExec', C(COL.M0)); subR('isExec', 'opHalt'); sb.op(2, [], 'ADD', hPushId, 'INVOKE');
    mulR('isExec', C(COL.M1)); sb.pick('exMem'); sb.pick('opRng'); sb.pick('opPub'); sb.op(4, [], 'ADD', 'ADD', 'ADD', hPushId, 'INVOKE');
    mulR('isExec', C(COL.M2)); sb.pick('opRng'); sb.pick('exMem'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(3, [], 'DUP', 'ADD', 'ADD', 'ADD', hPushId, 'INVOKE');
    mulR('isExec', C(COL.M3)); sb.pick('exMem'); sb.pick('opRng'); sb.op(3, [], 'ADD', 'ADD', hPushId, 'INVOKE');
    accIsCanon = false;

    // Merged 7 RAM constraints
    b5Dot3(C(COL.F1_V0), 'hF1v');

    sb.push(null, 0);
    om(C(COL.USE_PTR1)); sb.pick(C(COL.PTR0)); sb.op(2, null, 'MUL');
    sb.pick(C(COL.USE_PTR1)); sb.pick(C(COL.PTR1)); sb.op(3, null, 'MUL', 'ADD');
    om('opBf'); sb.pick(C(COL.IMM)); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.drop('opBf');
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
    sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    sb.pick('exMem'); sb.op(2, null, 'MUL');
    sb.pick('exLd'); sb.pick('pPk'); sb.pick('hF1v'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('exSt'); sb.pick('pPk'); sb.pick('hR0'); sb.op(2, null, 'SUB');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(7, null);

    // Remaining register Horner dots
    b5Dot3(C(3), 'hR1');
    b5Dot3(N(0), 'hN0');

    // Unified R0, R1, R2 (opPerm + opM3 + opAbsPerm === cDm - opAbsStay - opSetSc!)
    sb.pick('isExec'); sb.roll('bootAB'); sb.pick('opAbsS'); sb.pick('opSetSc');
    sb.op(4, null, 'ADD', 'ADD', 'ADD');
    sb.pick(C(COL.C_DM)); sb.op(2, null, 'SUB');
    sb.pick('pPk'); sb.op(2, 'gateR0', 'ADD', FN.CANON17, 'INVOKE'); // < P!

    mul('sub11', C(COL.RB0), '_s11R0');
    subR('sub11', '_s11R0', '_s11Im');

    addR('hR1', 'hR2', 'hR1p2');
    subR('hR1', 'hR2', 'hR1m2');

    sb.pick('sub00'); sb.pick('hPm'); sb.op(2, null, 'MUL');
    sb.pick('sub10'); sb.pick('hR1p2'); sb.pick('hR0'); subTop(); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('sub01'); sb.roll('hR1m2'); sb.pick('hR0'); subTop(); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('sub11'); sb.roll('hPm'); sb.pick('hR0'); subTop();
    sb.op(3, 'dAlu', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    sb.roll('sub00'); sb.pick(C(COL.RB0)); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.roll('hPeq'); sb.pick('hR0'); subTop(); sb.op(2, null, 'MUL');
    sb.roll('sub10'); sb.roll('hR1p2'); sb.roll('hPb'); sb.op(2, null, 'ADD');
    sb.pick('hR0'); subTop(); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('sub01'); subR('hR7', 'hR0'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('_s11Im'); mul(C(COL.IMM), 'p2'); sb.pick('hR0'); subTop(); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('_s11R0'); subR('hN0', 'hR0');
    sb.op(3, 'dBf', 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');

    sb.pick('gateR0'); sb.roll('hN0'); sb.pick('hR0'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(2, null, 'MUL');
    sb.pick(C(COL.C_ALU)); sb.pick('pPk'); sb.roll('dAlu'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(COL.C_BF)); sb.pick('pPk'); sb.roll('dBf'); sb.op(2, null, 'SUB');
    sb.op(3, 'r0Sub', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    mul('exLd', C(COL.RB0), 'wLd2');
    sb.roll('exLd'); sb.pick('wLd2'); sb.op(2, 'wLd1', 'SUB'); sb.pick('pPk'); sb.op(2, 'wLd1', 'ADD');
    b5Dot3(N(3), '_hN1');
    sb.pick('gateR0'); sb.roll('_hN1'); sb.pick('hR1'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(2, null, 'MUL');
    sb.roll('wLd1'); sb.roll('hR1'); sb.pick('hF1v'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD');
    sb.op(3, 'r1Sub', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    b5Dot3(N(6), '_hN2');
    sb.pick('gateR0'); sb.roll('_hN2'); sb.pick('hR2'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.op(2, null, 'MUL');
    sb.roll('wLd2'); sb.roll('hR2'); sb.roll('hF1v'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD');
    sb.op(3, 'r2Sub', 'MUL', 'ADD');

    sb.roll('hBW012'); sb.pick('p1'); sb.op(2, null, 'MUL');
    sb.pick(C(COL.F3_V0)); sb.op(2, '_hBW4', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.roll('bootA'); sb.pick('p5'); sb.op(2, null, 'MUL');
    sb.roll('bootB'); sb.pick('p1'); sb.op(3, '_bABp', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');

    sb.roll('r0Sub'); sb.pick('p6'); sb.op(2, null, 'MUL');
    sb.roll('r1Sub'); sb.pick('p3'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('r2Sub'); sb.op(2, null, 'ADD');
    sb.roll('_bABp'); sb.pick('pPk'); sb.roll('_hBW4'); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('opAbsS'); sb.pick('pPk'); sb.roll('hAbs9'); sb.op(2, null, 'SUB');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_BIG, 'INVOKE');
    mergeCanonSub(9, null);

    // Unified R3, R4 (6 constraints)
    sb.pick('gateR0');
    sb.push(null, 0); b5Diff(N(9), C(9), 5, 6); sb.op(1, null, RFN.FOLD5_C, 'INVOKE');
    sb.op(2, null, 'MUL');
    sb.pick('opRot');
    sb.pick('hR3'); sb.pick('hR0'); subTop(); sb.pick('p3'); sb.op(2, null, 'MUL');
    sb.pick('hR4'); sb.roll('hR3'); subTop(); sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(6, null);

    // Unified R5, R6, R7 (9 constraints)
    sb.pick('pPk'); sb.pick('isTbl'); sb.op(2, null, 'SWAP', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB');
    sb.push(null, 0); b5Diff(N(20), C(20), 8, 9); sb.op(1, null, RFN.FOLD5_BIG, 'INVOKE');
    sb.op(2, null, 'MUL');
    sb.roll('opRot');
    sb.pick('hR5'); sb.roll('hR4'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.pick('p6'); sb.op(2, null, 'MUL');
    sb.pick('hR6'); sb.roll('hR5'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD'); sb.pick('p3'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('hR7'); sb.roll('hR6'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.op(3, null, 'MUL', 'ADD');
    // Fused y_base_inv powering inside MERKLE3_STEP (R7[0] *= fac, R7[1] = R7[1]^3; ZERO extra constraints/cols!)
    sb.pick(C(27)); sb.op(1, '_m3w2', 'DUP', FN.MULE_PK, 'INVOKE');
    mul('_m3w2', C(27), '_m3w3');
    sb.pick('pPk'); sb.pick(C(COL.DT_B0)); sb.pick(C(COL.DT_B1));
    sb.op(3, null, 'ADD', 'SWAP', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB');
    sb.pick(C(COL.DT_B0)); sb.pick(C(27)); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(COL.DT_B1)); sb.roll('_m3w2'); sb.op(3, '_m3fac', 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.pick(C(26)); sb.roll('_m3fac'); sb.op(2, '_m3yn', FN.MULE_PK, 'INVOKE');

    sb.pick('opM3');
    sb.roll('hR56'); sb.roll('hX0'); subTop(); sb.pick('p4'); sb.op(2, null, 'MUL');
    sb.pick(C(26)); sb.roll('_m3yn'); subTop(); sb.pick('p2'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick(C(27)); sb.roll('_m3w3'); subTop(); sb.pick('p1'); sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(9, null);

    // ASSERT_ZERO / ASSERT_EQ_PTR0 (3 constraints: opAssertZ = cBf * rb1)
    mul(C(COL.C_BF), C(COL.RB1), '_opAz');
    sb.pick('pPk'); mul(C(COL.USE_PTR1), C(COL.PTR0)); sb.op(2, null, 'SUB');
    sb.pick('p2'); sb.op(2, null, 'MUL');
    sb.roll('hR0'); sb.op(2, null, 'ADD', RFN.FOLD5_C, 'INVOKE');
    mergeCanonSub(3, '_opAz');
    sb.drop('_opAz');

    // Unified F1_V0..F1_TS + OP_PUB_CONSUME + isBootCpu F1_V1..F1_TS (3 consecutive via B5_DOT3 -> -8.4k ops!)
    sb.roll('isTbl'); sb.pick('opRng'); sb.pick('opPub'); sb.op(3, 'gTRP', 'ADD', 'ADD');
    sb.pick('gTRP'); sb.pick(C(COL.F1_V0)); sb.op(2, null, 'MUL');
    sb.pick('opPub'); sb.pick('pPk'); sb.pick(C(0)); sb.op(2, null, 'SUB');
    sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_RAW, 'INVOKE', hPushId, 'INVOKE');
    accIsCanon = false;
    sb.roll('gTRP'); sb.pick('isBC'); sb.op(2, '_gTRPB', 'ADD');
    b5Dot3(C(COL.F1_V1));
    mergeCanonSub(3, '_gTRPB');
    sb.drop('_gTRPB');
    sb.pick('opPub'); subR(C(COL.F1_A), C(COL.IDX)); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');

    // OP_RANGE_36 + isBootCpu F2_V1..F2_TS (3 consecutive via B5_DOT3 -> -8.4k ops!)
    sb.pick('opRng');
    sb.pick(C(0));
    sb.pick(C(COL.F1_A)); sb.pick(C(COL.F2_A)); sb.op(2, null, 12, 'LSHIFTNUM', 'ADD');
    sb.pick(C(COL.F3_A)); sb.op(2, null, 24, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    subTop(); sb.op(2, [], RFN.MUL_HPUSH, 'INVOKE');
    mulH('opRng', C(COL.F2_V0));
    sb.roll('opRng'); sb.roll('isBC'); sb.op(2, '_gRB', 'ADD');
    b5Dot3(C(COL.F2_V1));
    mergeCanonSub(3, '_gRB');
    sb.drop('_gRB');

    // OP_LOOP_DEC (5 constraints via fast interleaved H_PUSH)
    beginSub();
    om(C(COL.F1_V1), 'omLcZ');
    sb.pick(C(COL.F1_V1)); sb.pick('pPk'); sb.op(2, [], '1SUB', 'OVER', 'ADD', RFN.MUL_HPUSH, 'INVOKE');
    mulH(C(COL.F1_V1), C(COL.LOOP_CNT));
    mulR(C(COL.LOOP_CNT), C(COL.F1_V0)); sb.pick('omLcZ');
    sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, [], 'DUP', 'ADD', 'ADD', hPushId, 'INVOKE');
    sb.pick('omLcZ'); om(C(COL.LOOP_CNT)); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.pick(N(COL.LOOP_CNT)); sb.op(2, [], 'ADD', hPushId, 'INVOKE');
    sb.pick(C(COL.F1_V1)); sb.pick('pPk'); sb.pick(C(COL.PC)); sb.op(2, null, 'SWAP', 'DUP', 'ADD', '1SUB', 'SWAP', 'SUB'); sb.op(2, null, 'MUL');
    sb.roll('omLcZ'); sb.pick('pPk'); sb.pick(C(COL.IMM)); sb.op(2, null, 'SUB');
    sb.op(3, null, 'MUL', 'ADD', RFN.FOLD5_RAW, 'INVOKE');
    sb.pick(N(COL.PC)); sb.op(2, [], 'ADD', hPushId, 'INVOKE');
    accIsCanon = false;
    endSubMerge(5, 'opLoop');

    // Unified mode (3 constraints; gateMode === gateR0!)
    b5Dot3(N(COL.PERM_STEP));
    mergeCanonSub(3, 'gateR0');

    // Unified OP_HALT + PC + 4 scalar transitions (ALL 5 use FOLD5_RAW!)
    mulH('opHalt', C(COL.PC));

    subR('isExecWin', 'opLoop', 'gExNL'); // < 2*P!
    sb.pick('gExNL'); subR(N(COL.PC), C(COL.PC)); sb.op(2, null, 'MUL');
    sb.pick('opLoop'); sb.roll('opHalt'); sb.op(2, null, 'ADD');
    sb.roll('isExec'); sb.op(2, null, 'SUB'); sb.pick('pPk'); sb.op(2, null, 'ADD');
    sb.op(2, [], 'ADD', RFN.FOLD5_RAW, 'INVOKE', hPushId, 'INVOKE');
    sb.drop('opLoop');

    mul('opSetSc', C(COL.RB1), 'setRb1');
    mul('opSetSc', C(COL.RB0), 'setRb0');
    mul('setRb1', C(COL.RB0), 'wSc11');
    subR('setRb1', 'wSc11', 'wSc01');
    subR('setRb0', 'wSc11', 'wSc10');
    sb.roll('opSetSc'); sb.roll('setRb0'); sb.pick('wSc01');
    sb.op(3, null, 'ADD', 'SUB'); sb.pick('pPk'); sb.op(2, 'wSc00', 3, 'MUL', 'ADD');
    sb.drop('setRb1');

    sb.roll('gateR0'); subR(N(COL.IDX), C(COL.IDX)); sb.op(2, null, 'MUL');
    sb.pick('pPk'); sb.roll('opPub'); sb.op(3, null, 'SUB', 'ADD');
    sb.roll('wSc00'); subR(C(COL.IDX), C(COL.IMM)); sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_RAW, 'INVOKE', hPushId, 'INVOKE');

    sb.roll('gExNL'); subR(N(COL.LOOP_CNT), C(COL.LOOP_CNT)); sb.op(2, null, 'MUL');
    sb.roll('wSc10'); subR(C(COL.LOOP_CNT), C(COL.IMM)); sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_RAW, 'INVOKE', hPushId, 'INVOKE');

    mul('exMem', C(COL.INC_PTR), 'exInc');
    sb.drop('exMem');

    sb.pick(C(COL.DT_B0)); sb.pick(C(COL.DT_B1)); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.pick(C(COL.PTR1)); sb.op(2, '_tPtr1', FN.MULE_PK, 'INVOKE');

    sb.pick('isExecWin'); subR(N(COL.PTR0), C(COL.PTR0)); sb.op(2, null, 'MUL');
    sb.pick('exInc'); sb.pick('pPk'); sb.pick(C(COL.USE_PTR1)); sb.op(2, null, 'SWAP', '1SUB', 'ADD'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('wSc01'); subR(C(COL.PTR0), C(COL.IMM)); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('opM3'); sb.pick('pPk'); sb.roll('_tPtr1'); sb.op(2, null, 'SUB');
    sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_RAW, 'INVOKE', hPushId, 'INVOKE');

    sb.roll('isExecWin'); subR(N(COL.PTR1), C(COL.PTR1)); sb.op(2, null, 'MUL');
    sb.roll('exInc'); sb.pick('pPk'); sb.pick(C(COL.USE_PTR1)); sb.op(2, null, 'SUB'); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('wSc11'); subR(C(COL.PTR1), C(COL.IMM)); sb.op(3, null, 'MUL', 'ADD');
    sb.roll('opM3'); sb.pick('pPk'); sb.pick(C(COL.PTR1)); sb.op(2, null, 'SUB', 'DUP', 'ADD');
    sb.op(3, [], 'MUL', 'ADD', RFN.FOLD5_RAW, 'INVOKE', hPushId, 'INVOKE');
  }

  // ---------------- Final Output: airV_24B || leafEqComb_24B (48 B) + 4x-unrolled cleanup ----------------
  popAccCanon();
  sb.op(1, 'airV24', HFN.PK17_TO_24, 'INVOKE');
  sb.roll('leafEq24');
  sb.op(2, 'res48', 'CAT');

  const nRem = sb.frame.length - 1;
  if (nRem > 0) {
    const q16 = Math.floor(nRem / 16), r16 = nRem % 16;
    const cl = ['TOALTSTACK'];
    for (let i = 0; i < q16; i++) cl.push(RFN.DROP16, 'INVOKE');
    for (let i = 0; i < Math.floor(r16 / 2); i++) cl.push('2DROP');
    if (r16 & 1) cl.push('DROP');
    cl.push('FROMALTSTACK');
    sb.op(nRem + 1, ['res48'], ...cl);
  }

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...USED_CORE_IDS, ...reservedIds,
    entryId, hPushId, RFN.MUL_HPUSH, 98, 99, 125, 126, 127,
  ]);
  const frozenOrigIds = new Set([
    RFN.MUL_HPUSH, RFN.SBOX7_PK, RFN.M4_PK, RFN.APPLY_ME_RAW, RFN.APPLY_ME_INV_NEG_RAW,
    RFN.PART_STEP, RFN.CANON4_ALT, RFN.CANON3_ALT, RFN.COL_SUM4,
    RFN.RAW4, RFN.HI7, RFN.HI12, RFN.HI10, RFN.RC4_COMB_ADD, RFN.BOOL_LOOP,
    RFN.MI_INV_SM_STK, RFN.M4_INV_NEG_RAW,
  ]);
  return compactProgramV2(raw, {
    pinnedIds,
    frozenOrigIds,
    localOneBytePool: [10, 11, 12, 14],
    mode: 'density',
    minSave: 6,
    maxOutlines: 3,
    skipLoops: true,
  }).bytecode;
}
