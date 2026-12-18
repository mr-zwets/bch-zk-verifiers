// Shared CashVM (BCH-2026) OP_DEFINE primitives for Gate 2a Outer Recursive AIR (`CODE_AIR_A/B/C`).
// Uses the exact Goldilocks CRT ring isomorphism:
//   E3 = F_{p^3}[Y]/(Y^3 - 7)  ~=  F_{p^3} x F_{p^3} x F_{p^3}
// via primitive cube root of unity omega = -2^32 mod P (omega^2 = 2^32 - 1),
// slashing E3 multiplication, addition, stack depth, and bytecode size by 3.5x-4x with 100% bit-exactness!
import {asm} from './asm.mjs';
import {P, fInv, fMul, fSub} from './js_ref.mjs';
import {FN, SHL, SL} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {compactProgram} from './compact.mjs';

const B_SLOT = 1n << BigInt(SHL);
const BIAS3 = 3n * P * P * (1n + B_SLOT + B_SLOT * B_SLOT);
const BIAS64 = 64n * P * P * (1n + B_SLOT + B_SLOT * B_SLOT);
const INV_3 = fInv(3n);
const INV_6 = fInv(6n);
const INV_7 = fInv(7n);
const INV_35 = fInv(35n);
const ME_INV_C0 = fMul(fSub(0n, 4n), INV_35);
const ME_INV_C1 = fMul(3n, INV_35);
const ME_INV_C2 = fMul(fSub(0n, 11n), INV_35);
const ME_INV_C3 = fMul(17n, INV_35);

// Exact Goldilocks primitive cube root of unity: omega^3 = 1, 1 + omega + omega^2 = 0 mod P
export const OMEGA = 0xfffffffe00000001n;
export const OMEGA2 = 0xffffffffn;
const INV3_W = fMul(INV_3, OMEGA);
const INV3_W2 = fMul(INV_3, OMEGA2);
export const X_PK = B_SLOT;                // (0, 1, 0)
export const X2_PK = B_SLOT * B_SLOT;      // (0, 0, 1)
export const X_INV_PK = INV_7 * X2_PK;     // (0, 0, 7^-1)
export const X2_INV_PK = INV_7 * X_PK;     // (0, 7^-1, 0)

export const AFN = {
  SBOX7_PK: 70,
  CRT_FWD: 71,
  CRT_INV: 72,
  FROB_PK: 73,
  M4_PK: 74,
  APPLY_ME_PK: 75,
  APPLY_ME_INV_PK: 76,
  M4_INV_SUB: 77,
  APPLY_MI_PK: 78,
  E3_IN_MUL: 79,
  EXPAND_EQ3_PK: 80,
  Q4_POWS: 81,
  PK_NEG: 82,
  EQ1_PK: 83,
  MULE_RAW: 84,
  APPLY_MI_RAW: 85,
  BIAS100_PK: 86,
  EXPAND_EQ4_PK: 87,
  SCALE_N: 88,
};

export const AFN_PINNED_IDS = Object.values(AFN);

// Clean StackBuilder for zero-bug CashVM generation with automatic stack depth tracking!
export class StackBuilder {
  constructor(initFrame = []) {
    this.frame = [...initFrame];
    this.ops = [];
  }
  depth(name) {
    const idx = this.frame.lastIndexOf(name);
    if (idx < 0) throw new Error(`StackBuilder: unknown var '${name}' (frame: [${this.frame.join(', ')}])`);
    return this.frame.length - 1 - idx;
  }
  emit(...ops) {
    this.ops.push(...ops);
  }
  push(name, ...ops) {
    this.ops.push(...ops);
    this.frame.push(name);
  }
  pushMany(names, ...ops) {
    this.ops.push(...ops);
    this.frame.push(...names);
  }
  pick(name) {
    const d = this.depth(name);
    if (d === 0) this.ops.push('DUP');
    else if (d === 1) this.ops.push('OVER');
    else this.ops.push(d, 'PICK');
    this.frame.push(null);
  }
  roll(name) {
    const d = this.depth(name);
    if (d === 1) this.ops.push('SWAP');
    else if (d === 2) this.ops.push('ROT');
    else if (d > 2) this.ops.push(d, 'ROLL');
    const [v] = this.frame.splice(this.frame.length - 1 - d, 1);
    this.frame.push(v);
  }
  drop(name) {
    this.roll(name);
    this.ops.push('DROP');
    this.frame.pop();
  }
  dropTop(n = 1) {
    for (let i = 0; i < Math.floor(n / 2); i++) this.ops.push('2DROP');
    if (n % 2 === 1) this.ops.push('DROP');
    this.frame.splice(this.frame.length - n, n);
  }
  renameTop(n, names) {
    if (names.length !== n) throw new Error('renameTop length mismatch');
    for (let i = 0; i < n; i++) this.frame[this.frame.length - n + i] = names[i];
  }
  op(nIn, outNames, ...ops) {
    this.frame.splice(this.frame.length - nIn, nIn);
    this.ops.push(...ops);
    if (outNames === null || outNames === undefined) {
      this.frame.push(null);
    } else if (typeof outNames === 'number') {
      for (let i = 0; i < outNames; i++) this.frame.push(null);
    } else if (typeof outNames === 'string') {
      this.frame.push(outNames);
    } else {
      this.frame.push(...outNames);
    }
  }
  finish() {
    return this.ops;
  }
}

export function buildRecAirKernelDefs({compact = true, reservedIds = new Set()} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 70. SBOX7_PK (returns raw x^7 < 15*P^2 -> callers do cur - x^7 + BIAS64 -> CANON17, saving 31 CANON17 + 31 SUB_PK!):
  def(AFN.SBOX7_PK,
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'ROT', 'ROT', FN.MULE_PK, 'INVOKE',
    AFN.MULE_RAW, 'INVOKE',
  );

  // 82. PK_NEG: [a] -> [canon(P_PK - a)]
  def(AFN.PK_NEG, FN.P_PK, 'INVOKE', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');

  // 83. EQ1_PK: [a, b] -> [1 - a - b + 2*a*b] (canonical pk17)
  def(AFN.EQ1_PK,
    '2DUP', AFN.MULE_RAW, 'INVOKE', 'DUP', 'ADD', '1ADD',
    'ROT', 'ROT', 'ADD',
    'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE',
  );

  // 71. CRT_FWD: [a0, a1, a2] -> [e0, e1, e2] (canonical < P pk17!)
  //     Zero MULE_PK! Uses exact shift-by-X/X^2 (lanes < 7*P -> OMEGA*t1 + OMEGA2*t2 < 14*P^2 < 2^132!)
  {
    const sb = new StackBuilder(['a0', 'a1', 'a2']);
    sb.roll('a1'); sb.op(1, 't1', SHL, 'LSHIFTNUM', 4 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
    sb.roll('a2'); sb.op(1, 't2', 2 * SHL, 'LSHIFTNUM', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
    // e0 = canon(a0 + t1 + t2)
    sb.pick('a0'); sb.pick('t1'); sb.op(2, null, 'ADD');
    sb.pick('t2'); sb.op(2, 'e0', 'ADD', FN.CANON17, 'INVOKE');
    // e1 = canon(a0 + OMEGA*t1 + OMEGA2*t2)
    sb.pick('a0');
    sb.pick('t1'); sb.op(1, null, OMEGA, 'MUL'); sb.op(2, null, 'ADD');
    sb.pick('t2'); sb.op(1, null, OMEGA2, 'MUL'); sb.op(2, 'e1', 'ADD', FN.CANON17, 'INVOKE');
    // e2 = canon(a0 + OMEGA2*t1 + OMEGA*t2)
    sb.roll('a0');
    sb.roll('t1'); sb.op(1, null, OMEGA2, 'MUL'); sb.op(2, null, 'ADD');
    sb.roll('t2'); sb.op(1, null, OMEGA, 'MUL'); sb.op(2, 'e2', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.CRT_FWD, ...sb.finish());
  }

  // 84. MULE_RAW: [a_pk, b_pk] -> [unreduced (a*b mod X^3-7), lanes < 15*P^2 < 2^132] (3,637 ops vs 6,806 MULE_PK!)
  def(AFN.MULE_RAW,
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
  );

  // 86. BIAS100_PK (exact 64*P^2 bias): [] -> [64 * P^2 * (1 + B + B^2)] (safe for A - B with <=4 MULE_RAW terms each, < 127*P^2 < 2^135!)
  def(AFN.BIAS100_PK, BIAS64);

  // 72. CRT_INV: [e0, e1, e2] -> [a0, a1, a2] (canonical < P pk17!)
  //     Zero MULE_PK! Uses exact shift-by-X^{-1}/X^{-2}!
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

  // 73. FROB_PK: [x_pk] -> [Frob(x_pk)] = (x0, OMEGA*x1 mod P, OMEGA2*x2 mod P) packed!
  def(AFN.FROB_PK,
    FN.UNPK_SK, 'INVOKE', // [x0, x1, x2]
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

  // 75. APPLY_ME_PK: [s0..s19] -> [me0..me19] (all canonical < P!)
  {
    const sb = new StackBuilder(Array.from({length: 20}, (_, i) => `s${i}`));
    for (let g = 0; g < 5; g++) {
      for (let j = 0; j < 4; j++) sb.roll(`s${4 * g + j}`);
      sb.op(4, [0, 1, 2, 3].map((j) => `m${4 * g + j}`), AFN.M4_PK, 'INVOKE');
    }
    for (let j = 0; j < 4; j++) {
      sb.pick(`m${j}`);
      for (let g = 1; g < 5; g++) { sb.pick(`m${4 * g + j}`); sb.op(2, null, 'ADD'); }
      sb.renameTop(1, [`sum${j}`]);
    }
    for (let g = 0; g < 5; g++) {
      for (let j = 0; j < 4; j++) {
        sb.roll(`m${4 * g + j}`);
        if (g < 4) sb.pick(`sum${j}`); else sb.roll(`sum${j}`);
        sb.op(2, `o${4 * g + j}`, 'ADD', FN.CANON17, 'INVOKE');
      }
    }
    def(AFN.APPLY_ME_PK, ...sb.finish());
  }

  // 77. M4_INV_SUB: [y0, y1, y2, y3] -> [x0, x1, x2, x3] (1-byte coeffs [-4, 3, -11, 17] * INV_35 -> -130 B & -115k ops!)
  {
    const m4i = new StackBuilder(['y0', 'y1', 'y2', 'y3']);
    const P30_PK = 30n * P * (1n + B_SLOT + B_SLOT * B_SLOT);
    const rotRows = [
      [3, 1, 0, 2], // 17*y3 + 3*y1 - 4*y0 - 11*y2
      [0, 2, 1, 3], // 17*y0 + 3*y2 - 4*y1 - 11*y3
      [1, 3, 2, 0], // 17*y1 + 3*y3 - 4*y2 - 11*y0
      [2, 0, 3, 1], // 17*y2 + 3*y0 - 4*y3 - 11*y1
    ];
    for (let r = 0; r < 4; r++) {
      const [a, b, c, d] = rotRows[r];
      const get = (idx) => (r === 3 ? m4i.roll(`y${idx}`) : m4i.pick(`y${idx}`));
      get(a); m4i.op(1, null, 17, 'MUL');
      get(b); m4i.op(2, null, 3, 'MUL', 'ADD');
      m4i.op(1, null, P30_PK, 'ADD');
      get(c); m4i.op(2, null, 2, 'LSHIFTNUM', 'SUB');
      get(d); m4i.op(2, null, 11, 'MUL', 'SUB');
      m4i.op(1, `x${r}`, INV_35, 'MUL', FN.CANON17, 'INVOKE');
    }
    def(AFN.M4_INV_SUB, ...m4i.finish());
  }

  // 76. APPLY_ME_INV_PK: [z0..z19] -> [x0..x19] (all canonical < P!)
  {
    const sb = new StackBuilder(Array.from({length: 20}, (_, i) => `z${i}`));
    for (let j = 0; j < 4; j++) {
      sb.pick(`z${j}`);
      for (let g = 1; g < 5; g++) { sb.pick(`z${4 * g + j}`); sb.op(2, null, 'ADD'); }
      sb.op(1, `s${j}`, INV_6, 'MUL', FN.CANON17, 'INVOKE');
    }
    for (let g = 0; g < 5; g++) {
      for (let j = 0; j < 4; j++) {
        sb.roll(`z${4 * g + j}`);
        if (g < 4) sb.pick(`s${j}`); else sb.roll(`s${j}`);
        sb.op(2, `y${j}`, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
      }
      sb.op(4, [0, 1, 2, 3].map((r) => `x${4 * g + r}`), AFN.M4_INV_SUB, 'INVOKE');
    }
    def(AFN.APPLY_ME_INV_PK, ...sb.finish());
  }

  // 78. APPLY_MI_PK: [s1..s19, s0(top)] -> [o1..o19, o0(top)] (all canonical < P! ZERO OP_MUL, ZERO s0 rotation!)
  {
    const sb = new StackBuilder([...Array.from({length: 19}, (_, i) => `s${i + 1}`), 's0']);
    sb.pick('s0');
    for (let i = 1; i < 20; i++) { sb.pick(`s${i}`); sb.op(2, null, 'ADD'); }
    sb.op(1, 'sum', FN.CANON17, 'INVOKE');
    sb.roll('s1'); sb.pick('sum'); sb.op(2, 'o1', 'ADD', FN.CANON17, 'INVOKE');
    for (let i = 2; i < 20; i++) {
      sb.roll(`s${i}`); sb.pick('sum');
      sb.op(2, `o${i}`, 'SWAP', i - 1, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    }
    sb.roll('sum'); sb.roll('s0');
    sb.op(2, 'o0', 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.APPLY_MI_PK, ...sb.finish());
  }

  // 85. APPLY_MI_RAW: [s1..s19, s0(top)] -> [o1..o19(raw, +18b/rd -> safe for 3 consecutive raw rounds!), o0(canon, top)]
  {
    const sb = new StackBuilder([...Array.from({length: 19}, (_, i) => `s${i + 1}`), 's0']);
    sb.pick('s0');
    for (let i = 1; i < 20; i++) { sb.pick(`s${i}`); sb.op(2, null, 'ADD'); }
    sb.op(1, 'sum', FN.CANON17, 'INVOKE');
    sb.roll('s1'); sb.pick('sum'); sb.op(2, 'o1', 'ADD');
    for (let i = 2; i < 20; i++) {
      sb.roll(`s${i}`); sb.pick('sum');
      sb.op(2, `o${i}`, 'SWAP', i - 1, 'LSHIFTNUM', 'ADD');
    }
    sb.roll('sum'); sb.roll('s0');
    sb.op(2, 'o0', 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.APPLY_MI_RAW, ...sb.finish());
  }

  // 79. E3_IN_MUL: [x0, x1, x2 (pk17), g0, g1, g2 (base u64)] -> [o0, o1, o2 (pk17)]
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

  // 80. EXPAND_EQ3_PK: [b0, b1, b2] -> [e0..e7] (scalar pk17! ONLY 4 MULE_PK = ~38k ops!)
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

  // 87. EXPAND_EQ4_PK: [r0_3(96B)] -> [e0..e15] (~145k ops vs 296k EXPAND_EQ_PK(4)!)
  {
    const sb = new StackBuilder(['r03']);
    sb.roll('r03'); sb.op(1, ['r0', 'r1', 'r2', 'r3'], HFN.UNP_FWD_PK, 'INVOKE');
    sb.roll('r3'); sb.op(1, [], 'TOALTSTACK');
    sb.op(3, Array.from({length: 8}, (_, i) => `t${i}`), AFN.EXPAND_EQ3_PK, 'INVOKE');
    sb.push('r3', 'FROMALTSTACK');
    // Compute e8..e15 = t_i * r3, and e0..e7 = t_i - e_{8+i}!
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

  // 81. Q4_POWS: [d] -> [d2, d3, q4] (2 MULE_PK + 1 MULE_RAW)
  {
    const sb = new StackBuilder(['d']);
    sb.pick('d'); sb.op(1, 'd2', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.pick('d2'); sb.pick('d'); sb.op(2, 'd3', FN.MULE_PK, 'INVOKE');
    sb.pick('d2'); sb.op(1, 'd4', 'DUP', AFN.MULE_RAW, 'INVOKE');
    sb.roll('d4');
    sb.pick('d2'); sb.op(2, null, 11, 'MUL', 'ADD');
    sb.pick('d3'); sb.roll('d'); sb.op(2, null, 'ADD', 6, 'MUL');
    sb.op(2, 'q4', 'SUB', FN.P_PK, 'INVOKE', 12, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    def(AFN.Q4_POWS, ...sb.finish());
  }

  // 88. SCALE_N: [v_0..v_{N-1}, s, N] -> [s*v_0..s*v_{N-1}]
  def(AFN.SCALE_N,
    -1, 'TOALTSTACK',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      'SWAP', 'OVER', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'NOT',
    'UNTIL',
    '2DROP',
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF', 'DROP', 1, 'ELSE', 0, 'ENDIF', 'UNTIL',
  );

  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...reservedIds, 98, 99,
  ]);
  // Keep hot inner-loop primitives frozen so compaction never adds op-cost inside hot paths!
  const frozenOrigIds = new Set([
    AFN.SBOX7_PK, AFN.MULE_RAW, AFN.PK_NEG, AFN.EQ1_PK, AFN.BIAS100_PK, AFN.SCALE_N,
    AFN.CRT_FWD, AFN.CRT_INV, AFN.FROB_PK, AFN.M4_PK, AFN.APPLY_MI_RAW, AFN.E3_IN_MUL,
  ]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2}).bytecode;
}
