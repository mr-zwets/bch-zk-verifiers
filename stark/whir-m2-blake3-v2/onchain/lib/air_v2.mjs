// CashVM (BCH-2026) M2-BLAKE3-v2 (2048x64, N_NEXT=0, DEG_ZC=9) AIR + 8-Group GKR4 Leaf Evaluator.
//   - 29 analytic AIR constraints (1-Full-G/row, dual-width [6,6,7,7,6]/[7,7,6,6,6], inline carries,
//     exact ROTR16/ROTR12/ROTR8/ROTR7, direct analytic BLAKE3_IV on local 0..3, dir constancy,
//     c=0 sk/cm handoff, public NF & ROOT)
//   - 32 LogUp slots / 8 groups of 4 with factored looped T_XOR6 + T_XOR7 table generator (0 CANON17 in loop!)
//   - Deferred CANON17 (MULE_RAW + raw subtractions + P_PK bias) & sequential altstack tTbl pop
//   - Designed for compact_v2.mjs hierarchical IDs (Global 0..9 pinned, Local 10..16 auto-allocated!)
import {asm} from './asm.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  MULE_PK as IR_MULE_PK,
  OBS as IR_OBS, CANON17 as IR_CANON17, UNPK_SK as IR_UNPK_SK,
} from '../../../cashir/kernels/whir_kernels.mjs';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const SL = 17;
export const SHL = 8 * SL; // 136 bits
export const B_SLOT = 1n << BigInt(SHL);
export const P_PACKED = P * (1n + B_SLOT + B_SLOT * B_SLOT);
export const BIAS16_PACKED = (16n * P * P) * (1n + B_SLOT + B_SLOT * B_SLOT);
export const INV_2_32 = 0xFFFFFFFE00000002n;

export const BLAKE3_IV = [
  0x6A09E667n, 0xBB67AE85n, 0x3C6EF372n, 0xA54FF53An,
  0x510E527Fn, 0x9B05688Cn, 0x1F83D9ABn, 0x5BE0CD19n,
];

export const G_INDICES = [
  [0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15],
  [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14],
];

export const MSG_SCHED = [
  [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15]],
  [[2, 6], [3, 10], [7, 0], [4, 13], [1, 11], [12, 5], [9, 14], [15, 8]],
  [[3, 4], [10, 12], [13, 2], [7, 14], [6, 5], [9, 0], [11, 15], [8, 1]],
  [[10, 7], [12, 9], [14, 3], [13, 15], [4, 0], [11, 2], [5, 8], [1, 6]],
  [[12, 13], [9, 11], [15, 10], [14, 8], [7, 2], [5, 3], [0, 1], [6, 4]],
  [[9, 14], [11, 5], [8, 12], [15, 1], [13, 3], [0, 10], [2, 6], [4, 7]],
  [[11, 15], [5, 0], [1, 9], [8, 6], [14, 10], [2, 12], [3, 4], [7, 13]],
];

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

// Tier-0 Global 1-Byte IDs (0..9, pinned across CODE_CORE, CODE_AIR, GKR4!)
export const GID = Object.freeze({
  MULE_PK: 0,      // OP_0 (200 ops/call!)
  CANON17: 1,      // OP_1
  P_PK: 2,         // OP_2
  MULE_RAW: 3,     // OP_3
  UNP_PK_CANON: 4, // OP_4
  PK17_TO_24: 5,   // OP_5
  UNPK_SK: 6,      // OP_6
  COLSK: 7,        // OP_7
  GET_PK17: 8,     // OP_8
  OBS: 9,          // OP_9
});

// Local helper IDs inside CODE_AIR (disjoint from CODE_CORE CID 0..58, remapped into 10..16 + 60.. by compact_v2!)
export const AID = Object.freeze({
  SUB_PK: 60,
  ADD_PK: 61,
  ONE_M_PK: 62,
  RECON_A: 63,
  RECON_B: 64,
  EQ3_PK: 65,
  COMBINE4_PK: 66,
  ENC4_PK: 67,
  ENC5_PK: 68,
  SUB_RAW: 69,
  FINISH_N: 70,
  FINISH_D: 71,
  AIR_LEAF_MAIN: 99,
});

export const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
export const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

export function buildTier0GlobalDefs() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defIR = (id, irFn) => defs.push(asm(compileFn(irFn).bytecode, id, 'DEFINE'));

  defIR(GID.MULE_PK, IR_MULE_PK);
  defIR(GID.CANON17, IR_CANON17);
  def(GID.P_PK, P_PACKED);
  def(GID.MULE_RAW, 'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
  def(GID.UNP_PK_CANON,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT',
    '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN', 'VERIFY',
    ...pk17,
  );
  def(GID.PK17_TO_24,
    51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  );
  defIR(GID.UNPK_SK, IR_UNPK_SK);
  def(GID.COLSK,
    'DUP', SHL, 'LSHIFTNUM', 2, 'PICK', 'ADD', SHL, 'LSHIFTNUM', 3, 'PICK', 'ADD', 'TOALTSTACK',
    7, 'MUL', P, 'MOD',
    'OVER', SHL, 'LSHIFTNUM', 3, 'PICK', 'ADD', SHL, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK',
    'ROT', SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'SWAP', 7, 'MUL', P, 'MOD', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
  );
  def(GID.GET_PK17, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', ...pk24To17);
  defIR(GID.OBS, IR_OBS);

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}

/**
 * Build standalone `blob_air` (defining local helpers + `AIR_LEAF_MAIN`, then invoking `AIR_LEAF_MAIN`).
 *
 * Stack in:  [r_zc(264B), col(1536B), nf(32B), alpha_air(24B), gamma_lu(24B), beta_lu(24B), r_group(72B), lambda_lu(24B)]
 * Stack out: [air_v_24B, leaf_v_24B]
 */
export function buildAirV2RawBlob(rootWords) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  const mul = [GID.MULE_PK, 'INVOKE'];
  const mraw = [GID.MULE_RAW, 'INVOKE'];
  const canon = [GID.CANON17, 'INVOKE'];
  const ppk = [GID.P_PK, 'INVOKE'];
  const add = [AID.ADD_PK, 'INVOKE'];
  const sub = [AID.SUB_PK, 'INVOKE'];
  const subRaw = [AID.SUB_RAW, 'INVOKE']; // [a, b] -> [a + P_PK - b] (< 2*P, ZERO CANON17!)
  const om = [AID.ONE_M_PK, 'INVOKE'];

  def(AID.SUB_PK, 'SWAP', ...ppk, 'ADD', 'SWAP', 'SUB', ...canon);
  def(AID.SUB_RAW, 'SWAP', ...ppk, 'ADD', 'SWAP', 'SUB');
  def(AID.ADD_PK, 'ADD', ...canon);
  def(AID.ONE_M_PK, ...ppk, '1ADD', 'SWAP', 'SUB', ...canon);

  // FINISH_N: [n_act, tblSel, col_s] -> [canon(n_act + 16*P^2_PK - MULE_RAW(tblSel, col_s))] (1 CANON17 instead of 2!)
  def(AID.FINISH_N, ...mraw, BIAS16_PACKED, 'SWAP', 'SUB', 'ADD', ...canon);

  // FINISH_D: [ac, d_act] + pops 51B from tTbl on altstack -> [canon(MULE_RAW(ac, d_act) + tTbl_s)]
  def(AID.FINISH_D,
    ...mraw,
    'FROMALTSTACK', 51, 'SPLIT', 'TOALTSTACK', 'BIN2NUM',
    'ADD', ...canon,
  );

  // RECON_A: [colBlob, startColIdx] -> [v0 + v1*2^6 + v2*2^12 + v3*2^19 + v4*2^26]
  def(AID.RECON_A,
    24, 'MUL', 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    96, 'SPLIT', ...pk24To17,
    7, 'LSHIFTNUM', 'SWAP', 72, 'SPLIT', ...pk24To17, 'ROT', 'ADD',
    7, 'LSHIFTNUM', 'SWAP', 48, 'SPLIT', ...pk24To17, 'ROT', 'ADD',
    6, 'LSHIFTNUM', 'SWAP', 24, 'SPLIT', ...pk24To17, 'ROT', 'ADD',
    6, 'LSHIFTNUM', 'SWAP', ...pk24To17, 'ADD',
    ...canon,
  );

  // RECON_B: [colBlob, startColIdx] -> [v0 + v1*2^7 + v2*2^14 + v3*2^20 + v4*2^26]
  def(AID.RECON_B,
    24, 'MUL', 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    96, 'SPLIT', ...pk24To17,
    6, 'LSHIFTNUM', 'SWAP', 72, 'SPLIT', ...pk24To17, 'ROT', 'ADD',
    6, 'LSHIFTNUM', 'SWAP', 48, 'SPLIT', ...pk24To17, 'ROT', 'ADD',
    7, 'LSHIFTNUM', 'SWAP', 24, 'SPLIT', ...pk24To17, 'ROT', 'ADD',
    7, 'LSHIFTNUM', 'SWAP', ...pk24To17, 'ADD',
    ...canon,
  );

  // EQ3_PK: [x0, x1, x2] -> [eq7(7), eq6(6), ..., eq1(1), eq0(0)] (eq0 on TOP!)
  def(AID.EQ3_PK,
    'TOALTSTACK',
    'OVER', ...om, 'OVER', ...om,
    '2DUP', ...mul, 'TOALTSTACK',
    3, 'PICK', 'OVER', ...mul, 'TOALTSTACK',
    'DROP',
    'OVER', ...mul, 'TOALTSTACK',
    ...mul,
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'DUP', ...om,
    2, 'PICK', 'OVER', ...mul, 'TOALTSTACK',
    3, 'PICK', 'OVER', ...mul, 'TOALTSTACK',
    4, 'PICK', 'OVER', ...mul, 'TOALTSTACK',
    5, 'PICK', 'SWAP', ...mul, 'TOALTSTACK',
    'SWAP', 'OVER', ...mul, 'TOALTSTACK',
    'SWAP', 'OVER', ...mul, 'TOALTSTACK',
    'SWAP', 'OVER', ...mul, 'TOALTSTACK',
    ...mul, 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // COMBINE4_PK (uses MULE_RAW + deferred CANON17!):
  def(AID.COMBINE4_PK,
    3, 'PICK', 3, 'PICK', ...mul, 'TOALTSTACK',
    1, 'PICK', 1, 'PICK', ...mul, 'TOALTSTACK',
    5, 'ROLL', 'SWAP', ...mraw,
    'SWAP', 4, 'ROLL', ...mraw, 'ADD', ...canon, 'TOALTSTACK',
    3, 'ROLL', 'SWAP', ...mraw,
    'ROT', 'ROT', ...mraw, 'ADD', ...canon,
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    '2DUP', ...mul, 'TOALTSTACK',
    'ROT', ...mraw,
    'ROT', 'ROT', ...mraw, 'ADD', ...canon,
    'FROMALTSTACK',
  );

  // ENC4_PK: [gam, b1, b2, b3, t0, t1, t2, t3] -> [canon(gam + t0 + b1*t1 + b2*t2 + b3*t3)]
  def(AID.ENC4_PK,
    4, 'ROLL', ...mraw, 'TOALTSTACK',
    3, 'ROLL', ...mraw, 'FROMALTSTACK', 'ADD', 'TOALTSTACK',
    2, 'ROLL', ...mraw, 'FROMALTSTACK', 'ADD',
    'ADD', 'ADD', ...canon,
  );

  // ENC5_PK: [gam, b1, b2, b3, b4, t0, t1, t2, t3, t4] -> [canon(gam + t0 + b1*t1 + b2*t2 + b3*t3 + b4*t4)]
  def(AID.ENC5_PK,
    5, 'ROLL', ...mraw, 'TOALTSTACK',
    4, 'ROLL', ...mraw, 'FROMALTSTACK', 'ADD', 'TOALTSTACK',
    3, 'ROLL', ...mraw, 'FROMALTSTACK', 'ADD', 'TOALTSTACK',
    2, 'ROLL', ...mraw, 'FROMALTSTACK', 'ADD',
    'ADD', 'ADD', ...canon,
  );

  // =========================================================================
  // Main Body: AIR_LEAF_MAIN
  // Stack in: [rzc(264B), col(1536B), nf(32B), al(24B), gam(24B), bet(24B), rgr(72B), lam(24B)]
  // =========================================================================
  const frame = ['rzc', 'col', 'nf', 'al', 'gam', 'bet', 'rgr', 'lam'];
  const ops = [];
  const dep = (name, extra = 0) => {
    const idx = frame.lastIndexOf(name);
    if (idx < 0) throw new Error('missing frame var: ' + name);
    return (frame.length - 1 - idx) + extra;
  };
  const pushVar = (name, ...expr) => { ops.push(...expr); frame.push(name); };
  const pk = (name, extra = 0) => [dep(name, extra), 'PICK'];
  // Split col(1536B) into colLo(0..31 = 768B) and colHi(32..63 = 768B) so every GET_PK17 pushes 768B instead of 1536B!
  ops.push(...pk('col'), 768, 'SPLIT');
  frame.push('colLo', 'colHi');
  const getCol = (c, extra = 0) => c < 32
    ? [dep('colLo', extra), 'PICK', c * 24, GID.GET_PK17, 'INVOKE']
    : [dep('colHi', extra), 'PICK', (c - 32) * 24, GID.GET_PK17, 'INVOKE'];
  const getR = (b, extra = 0) => [dep('rzc', extra), 'PICK', b * 24, GID.GET_PK17, 'INVOKE'];
  const reconA = (c, extra = 0) => [dep('colLo', extra), 'PICK', c, AID.RECON_A, 'INVOKE'];
  const reconB = (c, extra = 0) => c >= 32
    ? [dep('colHi', extra), 'PICK', c - 32, AID.RECON_B, 'INVOKE']
    : [dep('col', extra), 'PICK', c, AID.RECON_B, 'INVOKE'];
  const sc = (k) => {
    if (k === 1) return [];
    if (typeof k === 'number' && k > 0 && (k & (k - 1)) === 0) return [Math.log2(k), 'LSHIFTNUM'];
    return [k, 'MUL'];
  };

  // 1. Unpack r_zc[0..10]
  for (let b = 0; b < 11; b++) pushVar(`x${b}`, ...getR(b));

  // 2. Row & compression selectors
  pushVar('o2', ...pk('x2'), ...om);
  pushVar('o6', ...pk('x6'), ...om);
  pushVar('o7', ...pk('x7'), ...om);
  pushVar('o8', ...pk('x8'), ...om);
  pushVar('o9', ...pk('x9'), ...om);
  pushVar('o10', ...pk('x10'), ...om);

  ops.push(...pk('x3'), ...pk('x4', 1), ...pk('x5', 2), AID.EQ3_PK, 'INVOKE');
  for (let r = 7; r >= 0; r--) frame.push(`eqR${r}`);

  ops.push(...pk('x0'), ...pk('x1', 1), ...pk('x2', 2), AID.EQ3_PK, 'INVOKE');
  for (let g = 7; g >= 0; g--) frame.push(`eqG${g}`);

  for (let i = 0; i < 4; i++) {
    pushVar(`eq2_${i}`, ...pk(`eqG${i}`), ...pk(`eqG${i + 4}`, 1), ...add);
  }

  pushVar('isT7', ...pk('x10'), ...pk('x9', 1), ...mul);
  pushVar('isT6', ...pk('x10'), ...pk('o9', 1), ...mul, ...pk('x8', 1), ...mul, ...pk('x7', 1), ...mul);
  pushVar('tblSel', ...pk('isT7'), ...pk('isT6', 1), ...add);
  pushVar('ac', ...pk('tblSel'), ...om);

  pushVar('o9_o10', ...pk('o9'), ...pk('o10', 1), ...mul);
  pushVar('o7_10', ...pk('o7'), ...pk('o8', 1), ...mul, ...pk('o9_o10', 1), ...mul);
  pushVar('isC0', ...pk('o6'), ...pk('o7_10', 1), ...mul);
  pushVar('isC1', ...pk('x6'), ...pk('o7_10', 1), ...mul);
  pushVar('isC21', ...pk('x6'), ...pk('o7', 1), ...mul, ...pk('x8', 1), ...mul, ...pk('o9', 1), ...mul, ...pk('x10', 1), ...mul);
  pushVar('isC4_7', ...pk('o9_o10'), ...pk('x8', 1), ...mul);
  pushVar('isFinMuxC', ...pk('ac'), ...pk('isC1', 1), ...sub, ...pk('isC21', 1), ...sub);

  pushVar('r7', ...pk('eqR7'));
  pushVar('isG', ...pk('r7'), ...om);
  pushVar('isIv', ...pk('eqR0'), ...pk('o2', 1), ...mul);
  pushVar('isStRd', ...pk('isG'), ...pk('isIv', 1), ...sub);
  pushVar('isFin', ...pk('r7'), ...pk('o2', 1), ...mul);
  pushVar('isFin0', ...pk('isFin'), ...pk('eq2_0', 1), ...mul);
  pushVar('is60_63', ...pk('r7'), ...pk('x2', 1), ...mul);

  pushVar('acG', ...pk('ac'), ...pk('isG', 1), ...mul);
  pushVar('acIv', ...pk('ac'), ...pk('isIv', 1), ...mul);
  pushVar('acFin', ...pk('ac'), ...pk('isFin', 1), ...mul);
  pushVar('finMux', ...pk('isFinMuxC'), ...pk('isFin', 1), ...mul);

  // Hoisted composite selectors for AIR (used 2x each!)
  pushVar('c0Fin', ...pk('isC0'), ...pk('isFin', 1), ...mul);
  pushVar('c0Ho', ...pk('isC0'), ...pk('is60_63', 1), ...mul);
  pushVar('c1Fin', ...pk('isC1'), ...pk('isFin', 1), ...mul);
  pushVar('c21Fin', ...pk('isC21'), ...pk('isFin', 1), ...mul);

  // 3. Reconstructions & rotated values
  pushVar('dIn', ...reconA(0));
  pushVar('a1', ...reconA(5));
  pushVar('outE', ...reconA(10));
  pushVar('bIn', ...reconA(15));
  pushVar('c1', ...reconA(20));
  pushVar('outO', ...reconA(25));
  pushVar('d1', ...reconB(30));
  pushVar('a2', ...reconB(35));
  pushVar('c2', ...reconB(45));

  pushVar('b1',
    ...getCol(26), 6, 'LSHIFTNUM', ...getCol(25, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(29, 1), 'ADD',
    7, 'LSHIFTNUM', ...getCol(28, 1), 'ADD',
    7, 'LSHIFTNUM', ...getCol(27, 1), 'ADD', ...canon,
  );

  pushVar('aIn', ...getCol(55));
  pushVar('cIn', ...getCol(56));
  pushVar('mx', ...getCol(57));
  pushVar('my', ...getCol(58));
  pushVar('rb0', ...getCol(59));
  pushVar('rb1', ...getCol(60));
  pushVar('rb2', ...getCol(61));
  pushVar('b8', ...getCol(62));
  pushVar('z2hi6', ...getCol(63));

  pushVar('hi3', ...pk('rb2'), 1, 'LSHIFTNUM', ...pk('rb1', 1), 'ADD', 1, 'LSHIFTNUM', ...pk('rb0', 1), 'ADD', ...canon);
  pushVar('lo4', ...getCol(12), ...pk('hi3', 1), 4, 'LSHIFTNUM', ...canon, ...sub);
  pushVar('r16',
    ...pk('lo4'), 6, 'LSHIFTNUM', ...getCol(11, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(10, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(14, 1), 'ADD',
    7, 'LSHIFTNUM', ...getCol(13, 1), 'ADD',
    3, 'LSHIFTNUM', ...pk('hi3', 1), 'ADD', ...canon,
  );
  pushVar('r8',
    ...pk('b8'), 7, 'LSHIFTNUM', ...getCol(40, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(44, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(43, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(42, 1), 'ADD',
    6, 'LSHIFTNUM', ...pk('z2hi6', 1), 'ADD', ...canon,
  );
  pushVar('r7z3',
    ...getCol(50), 6, 'LSHIFTNUM', ...getCol(54, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(53, 1), 'ADD',
    6, 'LSHIFTNUM', ...getCol(52, 1), 'ADD',
    7, 'LSHIFTNUM', ...getCol(51, 1), 'ADD', ...canon,
  );

  // Inline carries k0..k3 (zero intermediate CANON17 before INV_2_32 MUL!)
  pushVar('k0', ...pk('aIn'), ...pk('bIn', 1), 'ADD', ...pk('mx', 1), 'ADD', ...ppk, 'ADD', ...pk('a1', 1), 'SUB', INV_2_32, 'MUL', ...canon);
  pushVar('k1', ...pk('cIn'), ...pk('d1', 1), 'ADD', ...ppk, 'ADD', ...pk('c1', 1), 'SUB', INV_2_32, 'MUL', ...canon);
  pushVar('k2', ...pk('a1'), ...pk('b1', 1), 'ADD', ...pk('my', 1), 'ADD', ...ppk, 'ADD', ...pk('a2', 1), 'SUB', INV_2_32, 'MUL', ...canon);
  pushVar('k3', ...pk('c1'), ...pk('r8', 1), 'ADD', ...ppk, 'ADD', ...pk('c2', 1), 'SUB', INV_2_32, 'MUL', ...canon);

  // Factored Merkle mux deltas: dMuxE = dir*(sibE - outE), dMuxO = dir*(sibO - outO)
  // => leftE = outE + dMuxE, rightE = sibE - dMuxE (saves 2 MULE_RAW + 2 CANON17!)
  pushVar('sibE', ...getCol(30));
  pushVar('sibO', ...getCol(31));
  pushVar('dMuxE', ...pk('b8'), ...pk('sibE', 1), ...pk('outE', 2), ...subRaw, ...mul);
  pushVar('dMuxO', ...pk('b8'), ...pk('sibO', 1), ...pk('outO', 2), ...subRaw, ...mul);

  const lin4 = (arr) => {
    const o = [];
    for (let i = 0; i < 4; i++) {
      o.push(...pk(`eq2_${i}`, i > 0 ? 1 : 0), arr[i], 'MUL', ...(i > 0 ? ['ADD'] : []));
    }
    o.push(...canon);
    return o;
  };
  pushVar('ivA', ...lin4(BLAKE3_IV.slice(0, 4)));
  pushVar('ivB', ...lin4(BLAKE3_IV.slice(4, 8)));
  pushVar('ivD', ...pk('eq2_2'), 6, 'LSHIFTNUM', ...pk('eq2_3', 1), 0x0B, 'MUL', 'ADD', ...canon);

  const nfMle = (odd) => {
    const o = [];
    for (let i = 0; i < 4; i++) {
      const wIdx = 2 * i + odd;
      o.push(
        ...pk(`eq2_${i}`, i > 0 ? 1 : 0),
        dep('nf', i > 0 ? 2 : 1), 'PICK', wIdx * 4, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
        'MUL', ...(i > 0 ? ['ADD'] : []),
      );
    }
    o.push(...canon);
    return o;
  };
  pushVar('nfE', ...nfMle(0));
  pushVar('nfO', ...nfMle(1));
  pushVar('rtE', ...lin4([0, 2, 4, 6].map((i) => BigInt(rootWords[i]))));
  pushVar('rtO', ...lin4([1, 3, 5, 7].map((i) => BigInt(rootWords[i]))));

  // 4. Evaluate ALL 29 AIR constraints via reverse Horner with alpha_air (subRaw -> ZERO inner CANON17!)
  pushVar('alPk', ...pk('al'), ...pk24To17);
  ops.push(0); // air_acc on top (extra = 1)
  const P1 = (name, ex = 0) => pk(name, 1 + ex);
  const C1 = (c, ex = 0) => getCol(c, 1 + ex);
  // Note: termOps returns MULE_RAW(sel_canon, diff_<3P) < 45*P^2; alPk*acc_canon < 15*P^2; sum < 60*P^2 << 2^135!
  const horner = (termOps, first = false) => (first
    ? [...termOps, ...canon, 'NIP']
    : [...P1('alPk'), ...mraw, ...termOps, 'ADD', ...canon]);

  const airRev = [
    [...P1('c21Fin'), ...P1('outO', 1), ...P1('rtO', 2), ...subRaw, ...mraw],
    [...P1('c21Fin'), ...P1('outE', 1), ...P1('rtE', 2), ...subRaw, ...mraw],
    [...P1('c1Fin'), ...P1('outO', 1), ...P1('nfO', 2), ...subRaw, ...mraw],
    [...P1('c1Fin'), ...P1('outE', 1), ...P1('nfE', 2), ...subRaw, ...mraw],
    [...P1('c0Ho'), ...C1(52, 1), ...C1(42, 2), ...subRaw, ...mraw],
    [...P1('c0Ho'), ...C1(44, 1), ...P1('mx', 2), ...subRaw, ...mraw],
    [...P1('c0Fin'), ...C1(52, 1), ...P1('outO', 2), ...subRaw, ...mraw],
    [...P1('c0Fin'), ...C1(44, 1), ...P1('outE', 2), ...subRaw, ...mraw],
    // 20..17: rightO = sibO - dMuxO => col[43] + dMuxO - sibO; leftO = outO + dMuxO => col[42] - outO - dMuxO
    [...P1('finMux'), ...C1(43, 1), ...P1('dMuxO', 2), 'ADD', ...P1('sibO', 2), ...subRaw, ...mraw],
    [...P1('finMux'), ...C1(42, 1), ...P1('outO', 2), ...P1('dMuxO', 3), 'ADD', ...canon, ...subRaw, ...mraw],
    [...P1('finMux'), ...P1('my', 1), ...P1('dMuxE', 2), 'ADD', ...P1('sibE', 2), ...subRaw, ...mraw],
    [...P1('finMux'), ...P1('mx', 1), ...P1('outE', 2), ...P1('dMuxE', 3), 'ADD', ...canon, ...subRaw, ...mraw],
    [...P1('acFin'), ...P1('a2', 1), ...P1('b8', 2), ...subRaw, ...mraw],
    [...P1('acFin'), ...P1('cIn', 1), ...P1('c1', 2), ...subRaw, ...mraw],
    [...P1('acFin'), ...P1('aIn', 1), ...P1('a1', 2), ...subRaw, ...mraw],
    // 13: is_iv * (ac * (dIn - ivD) - eq2_3 * (0x20*isC0 + 0x40*isC1))
    [...P1('isIv'), ...P1('ac', 1), ...P1('dIn', 2), ...P1('ivD', 3), ...subRaw, ...mul,
      ...P1('eq2_3', 2), ...P1('isC0', 3), 5, 'LSHIFTNUM', ...P1('isC1', 4), 6, 'LSHIFTNUM', 'ADD', ...canon, ...mul, ...subRaw, ...mraw],
    [...P1('acIv'), ...P1('cIn', 1), ...P1('ivA', 2), ...subRaw, ...mraw],
    [...P1('acIv'), ...P1('bIn', 1), ...P1('ivB', 2), ...subRaw, ...mraw],
    [...P1('acIv'), ...P1('aIn', 1), ...P1('ivA', 2), ...subRaw, ...mraw],
    // 9: ac_g * (col[41] - b8 - 2*z2hi6)
    [...P1('acG'), ...C1(41, 1), ...ppk, 3, 'MUL', 'ADD', ...P1('b8', 2), 'SUB', ...P1('z2hi6', 2), 1, 'LSHIFTNUM', 'SUB', ...mraw],
    // 8: ac * (isG + isFin) * b8 * (b8 - 1)
    [...P1('ac'), ...P1('isG', 1), ...P1('isFin', 2), 'ADD', ...mul, ...P1('b8', 1), 'DUP', 1, ...subRaw, ...mul, ...mraw],
    // 7: ac_g * (d1 - r16)
    [...P1('acG'), ...P1('d1', 1), ...P1('r16', 2), ...subRaw, ...mraw],
    // 6..3: bool checks (x * (x - 1))
    [...P1('acG'), ...P1('rb2', 1), 'DUP', 1, ...subRaw, ...mul, ...mraw],
    [...P1('acG'), ...P1('rb1', 1), 'DUP', 1, ...subRaw, ...mul, ...mraw],
    [...P1('acG'), ...P1('rb0', 1), 'DUP', 1, ...subRaw, ...mul, ...mraw],
    [...P1('acG'), ...P1('k3', 1), 'DUP', 1, ...subRaw, ...mul, ...mraw],
    [...P1('acG'), ...P1('k2', 1), 'DUP', 1, ...subRaw, ...mul, ...P1('k2', 2), 2, ...subRaw, ...mul, ...mraw],
    [...P1('acG'), ...P1('k1', 1), 'DUP', 1, ...subRaw, ...mul, ...mraw],
    [...P1('acG'), ...P1('k0', 1), 'DUP', 1, ...subRaw, ...mul, ...P1('k0', 2), 2, ...subRaw, ...mul, ...mraw],
  ];
  for (let idx = 0; idx < airRev.length; idx++) {
    ops.push(...horner(airRev[idx], idx === 0));
  }
  ops.push(GID.PK17_TO_24, 'INVOKE', 'TOALTSTACK'); // alt: [air_v_24B]

  // =========================================================================
  // 5. GKR4 8-Group Leaf Evaluator (Factored T_XOR6/7 w/ ZERO loop CANON17!)
  // =========================================================================
  pushVar('gamPk', ...pk('gam'), ...pk24To17);
  pushVar('b1Pk', ...pk('bet'), ...pk24To17);
  pushVar('b2Pk', ...pk('b1Pk'), 'DUP', ...mul);
  pushVar('b3Pk', ...pk('b2Pk'), ...pk('b1Pk', 1), ...mul);
  pushVar('b4Pk', ...pk('b3Pk'), ...pk('b1Pk', 1), ...mul);

  const enc4Ops = (t0Ops, t1Ops, t2Ops, t3Ops, ex = 0) => [
    ...pk('gamPk', ex), ...pk('b1Pk', ex + 1), ...pk('b2Pk', ex + 2), ...pk('b3Pk', ex + 3),
    ...t0Ops(ex + 4), ...t1Ops(ex + 5), ...t2Ops(ex + 6), ...t3Ops(ex + 7),
    AID.ENC4_PK, 'INVOKE',
  ];
  const enc5Ops = (t0Ops, t1Ops, t2Ops, t3Ops, t4Ops, ex = 0) => [
    ...pk('gamPk', ex), ...pk('b1Pk', ex + 1), ...pk('b2Pk', ex + 2), ...pk('b3Pk', ex + 3), ...pk('b4Pk', ex + 4),
    ...t0Ops(ex + 5), ...t1Ops(ex + 6), ...t2Ops(ex + 7), ...t3Ops(ex + 8), ...t4Ops(ex + 9),
    AID.ENC5_PK, 'INVOKE',
  ];

  pushVar('a6lo5',
    ...pk('x5'), 1, 'LSHIFTNUM', ...pk('x4', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x3', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x2', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x1', 1), 'ADD', ...canon,
  );
  pushVar('a7lo5',
    ...pk('x6'), 1, 'LSHIFTNUM', ...pk('x5', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x4', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x3', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x2', 1), 'ADD', ...canon,
  );
  const xorBit = (xa, xb, ex = 0) => [
    ...pk(xa, ex), ...pk(xb, ex + 1), 'ADD',
    ...pk(xa, ex + 1), ...pk(xb, ex + 2), ...mul, 1, 'LSHIFTNUM', ...canon, ...sub,
  ];
  pushVar('d6Base', ...enc4Ops(
    () => [1],
    (e) => [...pk('a6lo5', e), ...pk('x6', e + 1), 5, 'LSHIFTNUM', 'ADD', ...canon],
    (e) => [...pk('x0', e), 5, 'LSHIFTNUM', ...canon],
    (e) => [...pk('a6lo5', e), ...xorBit('x6', 'x0', e + 1), 5, 'LSHIFTNUM', 'ADD', ...canon],
  ));
  pushVar('d7Base', ...enc4Ops(
    () => [2],
    (e) => [...pk('a7lo5', e), ...pk('x7', e + 1), 5, 'LSHIFTNUM', 'ADD', ...pk('x8', e + 1), 6, 'LSHIFTNUM', 'ADD', ...canon],
    (e) => [...pk('x0', e), 5, 'LSHIFTNUM', ...pk('x1', e + 1), 6, 'LSHIFTNUM', 'ADD', ...canon],
    (e) => [...pk('a7lo5', e), ...xorBit('x7', 'x0', e + 1), 5, 'LSHIFTNUM', 'ADD', ...xorBit('x8', 'x1', e + 1), 6, 'LSHIFTNUM', 'ADD', ...canon],
  ));
  pushVar('tBase', ...pk('isT6'), ...pk('d6Base', 1), ...mraw, ...pk('isT7', 1), ...pk('d7Base', 2), ...mraw, 'ADD', ...canon);

  // Build tTbl (1,632 B = 32 x 51B) w/ ZERO CANON17 in the 31-step loop (each entry < 6*P!), then push onto altstack!
  ops.push(...pk('tBase'), 51, 'NUM2BIN'); // extra = 1
  for (let k = 0; k < 5; k++) {
    ops.push(
      ...pk('tblSel', 1), ...pk('b2Pk', 2), ...mraw,
      ...pk('tblSel', 2),
      ...pk('isT6', 3), ...pk(`x${k + 1}`, 4), ...mraw,
      ...pk('isT7', 4), ...pk(`x${k + 2}`, 5), ...mraw, 'ADD', ...canon,
      1, 'LSHIFTNUM', ...canon, ...subRaw,
      ...pk('b3Pk', 3), ...mraw, 'ADD', ...canon,
      ...(k > 0 ? [k, 'LSHIFTNUM', ...canon] : []),
      new Uint8Array(0), 2, 'PICK',
      'BEGIN',
        51, 'SPLIT', 'TOALTSTACK',
        'BIN2NUM', 2, 'PICK', 'ADD', 51, 'NUM2BIN', 'CAT',    // ZERO CANON17! Limbs stay < 6*P << 2^135!
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'NIP', 'CAT',
    );
  }
  ops.push('TOALTSTACK'); // alt: [air_v_24B, tTbl_1632B]!

  // Shared bus indices & selectors
  pushVar('cVal',
    ...pk('x10'), 1, 'LSHIFTNUM', ...pk('x9', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x8', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x7', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x6', 1), 'ADD', ...canon,
  );
  pushVar('i2_2', ...pk('x1'), 2, 'LSHIFTNUM', ...pk('x0', 1), 1, 'LSHIFTNUM', 'ADD', ...canon);
  pushVar('epIn',
    ...pk('x5'), 1, 'LSHIFTNUM', ...pk('x4', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x3', 1), 'ADD',
    1, 'LSHIFTNUM', ...pk('x2', 1), 'ADD', ...canon,
  );
  pushVar('epOut', ...pk('epIn'), '1ADD', ...canon);

  for (let k = 0; k < 4; k++) {
    const o = [];
    let first = true;
    for (let g = 0; g < 8; g++) {
      const w = G_INDICES[g][k];
      if (w === 0) continue;
      o.push(...pk(`eqG${g}`, first ? 0 : 1), ...sc(w), ...(first ? [] : ['ADD']));
      first = false;
    }
    o.push(...canon);
    pushVar(['ia', 'ib', 'ic', 'id'][k], ...o);
  }

  for (let side = 0; side < 2; side++) {
    const o = [];
    for (let r = 0; r < 7; r++) {
      let first = true;
      for (let g = 0; g < 8; g++) {
        const w = MSG_SCHED[r][g][side];
        if (w === 0) continue;
        o.push(...pk(`eqG${g}`, (r > 0 ? 1 : 0) + (first ? 0 : 1)), ...sc(w), ...(first ? [] : ['ADD']));
        first = false;
      }
      o.push(...canon, ...pk(`eqR${r}`, r > 0 ? 2 : 1), ...mraw, ...(r > 0 ? ['ADD'] : []));
    }
    o.push(...canon);
    pushVar(side === 0 ? 'imx' : 'imy', ...o);
  }

  pushVar('isXor01', ...pk('ac'), ...pk('isG', 1), ...pk('isFin', 2), 'ADD', ...mul);
  pushVar('isStRdA', ...pk('ac'), ...pk('isStRd', 1), ...pk('isFin', 2), 'ADD', ...mul);
  pushVar('isGkrBl', ...pk('isC4_7'), ...pk('is60_63', 1), ...mul);
  pushVar('nMsgGWr', ...pk('acG'), ...pk('finMux', 1), ...pk('c0Ho', 2), 'ADD', 7, 'MUL', ...canon, ...sub);
  pushVar('nMsgC0', ...pk('acG'), ...pk('isC0', 1), ...pk('r7', 2), ...mul, 7, 'MUL', ...canon, ...sub);
  pushVar('nSw', ...ppk, ...pk('acG', 1), 'SUB', ...canon);
  pushVar('nSw0', ...pk('nSw'), ...pk('isFinMuxC', 1), ...pk('isFin', 2), ...pk('isFin0', 3), 2, 'LSHIFTNUM', ...canon, ...subRaw, ...mul, ...add);

  pushVar('tagT7B', ...pk('is60_63'), 3, 'MUL', 2, 'ADD', ...canon);
  pushVar('tagT6M', ...pk('r7'), 3, 'MUL', 1, 'ADD', ...canon);
  pushVar('cMsgDel', ...pk('o2'), ...pk('isC0', 1), '1ADD', ...mul);
  pushVar('cMsg', ...pk('cVal'), ...pk('r7', 1), ...pk('cMsgDel', 2), ...mul, ...add);
  pushVar('r7CMsg', ...pk('r7'), ...pk('cVal', 1), ...pk('cMsgDel', 2), 'ADD', ...mul);
  pushVar('off8O2', ...pk('o2'), 3, 'LSHIFTNUM', ...canon);
  pushVar('m7Bl',
    ...ppk, 7, 'MUL',
    ...pk('aIn', 1), 'SUB', ...pk('cIn', 1), 'SUB', ...pk('mx', 1), 'SUB',
    ...pk('my', 1), 'SUB', ...pk('rb0', 1), 'SUB', ...pk('rb1', 1), 'SUB', ...pk('rb2', 1), 'SUB',
    ...canon,
  );

  ops.push(
    ...pk('rgr'), 0, GID.GET_PK17, 'INVOKE',
    ...pk('rgr', 1), 24, GID.GET_PK17, 'INVOKE',
    ...pk('rgr', 2), 48, GID.GET_PK17, 'INVOKE',
    AID.EQ3_PK, 'INVOKE',
  );
  for (let g = 7; g >= 0; g--) frame.push(`eqGr${g}`);
  pushVar('lamPk', ...pk('lam'), ...pk24To17);

  const xorColD = (tagVar, a, b, c) => (ex) => enc4Ops(
    (e) => (typeof tagVar === 'number' ? [tagVar] : pk(tagVar, e)),
    (e) => getCol(a, e),
    (e) => getCol(b, e),
    (e) => getCol(c, e),
    ex,
  );
  const xorBlindN = (baseN, mVar) => (ex) => [
    ...pk(baseN, ex), ...pk('isGkrBl', ex + 1), ...pk(mVar, ex + 2), ...mraw, 'ADD',
  ];

  // Accumulate leaf_acc across all 8 groups (g = 0..7) using FINISH_N & FINISH_D!
  ops.push(0); // leaf_acc at extra = 1
  const emitGroup = (g, slots) => {
    for (let j = 0; j < 4; j++) {
      const s = 4 * g + j;
      const ex = 1 + j;
      ops.push(
        ...slots[j].n(ex),
        ...pk('tblSel', ex + 1), ...getCol(s, ex + 2),
        AID.FINISH_N, 'INVOKE',
      );
    }
    for (let j = 0; j < 4; j++) {
      const ex = 1 + 4 + j;
      ops.push(
        ...pk('ac', ex), ...slots[j].d(ex + 1),
        AID.FINISH_D, 'INVOKE',
      );
    }
    ops.push(
      AID.COMBINE4_PK, 'INVOKE',
      ...pk('lamPk', 3), ...mraw, 'ADD', ...canon,
      ...pk(`eqGr${g}`, 2), ...mraw, 'ADD', ...canon,
    );
  };

  emitGroup(0, [
    {n: xorBlindN('isXor01', 'aIn'), d: xorColD('tagT7B', 2, 7, 12)},
    {n: (e) => pk('isXor01', e), d: xorColD(1, 0, 5, 10)},
    {n: (e) => pk('isXor01', e), d: xorColD(1, 1, 6, 11)},
    {n: (e) => pk('isXor01', e), d: xorColD(1, 4, 9, 14)},
  ]);
  emitGroup(1, [
    {n: xorBlindN('isXor01', 'cIn'), d: xorColD('tagT7B', 3, 8, 13)},
    {n: (e) => pk('isXor01', e), d: xorColD(1, 15, 20, 25)},
    {n: (e) => pk('isXor01', e), d: xorColD(1, 16, 21, 26)},
    {n: (e) => pk('isXor01', e), d: xorColD(1, 19, 24, 29)},
  ]);
  emitGroup(2, [
    {n: xorBlindN('isXor01', 'mx'), d: xorColD('tagT7B', 17, 22, 27)},
    {n: (e) => pk('acG', e), d: xorColD(1, 25, 48, 53)},
    {n: (e) => pk('acG', e), d: xorColD(1, 26, 49, 54)},
    {n: (e) => pk('acG', e), d: (ex) => enc4Ops(() => [1], (e) => pk('lo4', e), () => [48], (e) => [...pk('lo4', e), 48, 'ADD', ...canon], ex)},
  ]);
  emitGroup(3, [
    {n: xorBlindN('isXor01', 'my'), d: xorColD('tagT7B', 18, 23, 28)},
    {n: (e) => pk('acG', e), d: (ex) => enc4Ops(() => [1], (e) => pk('z2hi6', e), () => [0], (e) => pk('z2hi6', e), ex)},
    {
      n: (e) => pk('nMsgGWr', e),
      d: (ex) => enc4Ops(
        (e) => pk('tagT6M', e),
        (e) => [...pk('isG', e), ...getCol(32, e + 1), ...mraw, ...pk('r7CMsg', e + 1), 'ADD', ...canon],
        (e) => [...pk('isG', e), ...getCol(37, e + 1), ...mraw, ...pk('r7', e + 1), ...pk('i2_2', e + 2), '1ADD', ...mraw, 'ADD', ...canon],
        (e) => getCol(42, e),
        ex,
      ),
    },
    {
      n: (e) => pk('nMsgGWr', e),
      d: (ex) => enc4Ops(
        (e) => pk('tagT6M', e),
        (e) => [...pk('isG', e), ...getCol(33, e + 1), ...mraw, ...pk('r7CMsg', e + 1), 'ADD', ...canon],
        (e) => [...pk('isG', e), ...getCol(38, e + 1), ...mraw, ...pk('r7', e + 1), ...pk('i2_2', e + 2), 9, 'ADD', ...mraw, 'ADD', ...canon],
        (e) => getCol(43, e),
        ex,
      ),
    },
  ]);
  emitGroup(4, [
    {n: xorBlindN('acG', 'rb0'), d: xorColD('tagT7B', 30, 35, 40)},
    {
      n: (e) => pk('nMsgC0', e),
      d: (ex) => enc4Ops(
        (e) => pk('tagT6M', e),
        (e) => [...pk('isG', e), ...getCol(34, e + 1), ...mraw, ...pk('r7', e + 1), 'ADD', ...canon],
        (e) => [...pk('isG', e), ...getCol(39, e + 1), ...mraw, ...pk('r7', e + 1), ...pk('off8O2', e + 2), ...pk('i2_2', e + 3), 'ADD', ...mraw, 'ADD', ...canon],
        (e) => getCol(44, e),
        ex,
      ),
    },
    {
      n: (e) => pk('nMsgC0', e),
      d: (ex) => enc4Ops(
        (e) => pk('tagT6M', e),
        (e) => [...pk('isG', e), ...getCol(29, e + 1), ...mraw, ...pk('r7', e + 1), 'ADD', ...canon],
        (e) => [...pk('isG', e), ...getCol(47, e + 1), ...mraw, ...pk('r7', e + 1), ...pk('off8O2', e + 2), ...pk('i2_2', e + 3), 'ADD', '1ADD', ...mraw, 'ADD', ...canon],
        (e) => getCol(52, e),
        ex,
      ),
    },
    {
      n: (e) => pk('nMsgGWr', e),
      d: (ex) => enc4Ops(
        () => [4],
        (e) => pk('cMsg', e),
        (e) => [...pk('imx', e), ...pk('r7', e + 1), ...pk('i2_2', e + 2), ...mraw, 'ADD', ...canon],
        (e) => pk('mx', e),
        ex,
      ),
    },
  ]);
  emitGroup(5, [
    {n: xorBlindN('acG', 'rb1'), d: xorColD('tagT7B', 31, 36, 41)},
    {
      n: (e) => pk('nMsgGWr', e),
      d: (ex) => enc4Ops(
        () => [4],
        (e) => pk('cMsg', e),
        (e) => [...pk('imy', e), ...pk('r7', e + 1), ...pk('i2_2', e + 2), 8, 'ADD', ...mraw, 'ADD', ...canon],
        (e) => pk('my', e),
        ex,
      ),
    },
    {
      n: (e) => pk('isStRdA', e),
      d: (ex) => enc5Ops(
        () => [3],
        (e) => pk('cVal', e),
        (e) => pk('epIn', e),
        (e) => [...pk('isG', e), ...pk('ia', e + 1), ...mraw, ...pk('r7', e + 1), ...pk('i2_2', e + 2), 8, 'ADD', ...mraw, 'ADD', ...canon],
        (e) => pk('aIn', e),
        ex,
      ),
    },
    {
      n: (e) => pk('isStRdA', e),
      d: (ex) => enc5Ops(
        () => [3],
        (e) => pk('cVal', e),
        (e) => pk('epIn', e),
        (e) => [...pk('isG', e), ...pk('ib', e + 1), ...mraw, ...pk('r7', e + 1), ...pk('i2_2', e + 2), '1ADD', ...mraw, 'ADD', ...canon],
        (e) => pk('bIn', e),
        ex,
      ),
    },
  ]);
  emitGroup(6, [
    {n: xorBlindN('acG', 'rb2'), d: xorColD('tagT7B', 27, 45, 50)},
    {
      n: (e) => pk('isStRdA', e),
      d: (ex) => enc5Ops(
        () => [3],
        (e) => pk('cVal', e),
        (e) => pk('epIn', e),
        (e) => [...pk('isG', e), ...pk('ic', e + 1), ...mraw, ...pk('r7', e + 1), ...pk('i2_2', e + 2), 9, 'ADD', ...mraw, 'ADD', ...canon],
        (e) => pk('cIn', e),
        ex,
      ),
    },
    {
      n: (e) => pk('isStRdA', e),
      d: (ex) => enc5Ops(
        () => [3],
        (e) => pk('cVal', e),
        (e) => pk('epIn', e),
        (e) => [...pk('isG', e), ...pk('id', e + 1), ...mraw, ...pk('r7', e + 1), ...pk('i2_2', e + 2), ...mraw, 'ADD', ...canon],
        (e) => pk('dIn', e),
        ex,
      ),
    },
    {
      n: (e) => pk('nSw0', e),
      d: (ex) => enc5Ops(
        () => [3],
        (e) => pk('cVal', e),
        (e) => pk('epOut', e),
        (e) => [...pk('isG', e), ...pk('ia', e + 1), ...mraw, ...pk('r7', e + 1), 4, 'LSHIFTNUM', 'ADD', ...canon],
        (e) => pk('a2', e),
        ex,
      ),
    },
  ]);
  emitGroup(7, [
    {n: xorBlindN('acG', 'm7Bl'), d: xorColD('tagT7B', 28, 46, 51)},
    {
      n: (e) => pk('nSw', e),
      d: (ex) => enc5Ops(() => [3], (e) => pk('cVal', e), (e) => pk('epOut', e), (e) => pk('ib', e), (e) => pk('r7z3', e), ex),
    },
    {
      n: (e) => pk('nSw', e),
      d: (ex) => enc5Ops(() => [3], (e) => pk('cVal', e), (e) => pk('epOut', e), (e) => pk('ic', e), (e) => pk('c2', e), ex),
    },
    {
      n: (e) => pk('nSw', e),
      d: (ex) => enc5Ops(() => [3], (e) => pk('cVal', e), (e) => pk('epOut', e), (e) => pk('id', e), (e) => pk('r8', e), ex),
    },
  ]);

  // Drop empty tTbl from altstack, pack leaf_v_24B, drop frame, return [air_v_24B, leaf_v_24B]
  ops.push('FROMALTSTACK', 'DROP', GID.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
  const np = Math.floor(frame.length / 2);
  for (let i = 0; i < np; i++) ops.push('2DROP');
  if (frame.length % 2 === 1) ops.push('DROP');
  ops.push('FROMALTSTACK', 'FROMALTSTACK', 'SWAP');

  def(AID.AIR_LEAF_MAIN, ...ops);
  const tail = asm(AID.AIR_LEAF_MAIN, 'INVOKE');
  return Uint8Array.from([...defs.flatMap((d) => [...d]), ...tail]);
}
