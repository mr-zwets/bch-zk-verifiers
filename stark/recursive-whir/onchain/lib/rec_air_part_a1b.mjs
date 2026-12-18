// Ultra-Compact CashVM (BCH-2026) Outer Recursive AIR — Part A1b (`58` constraints):
//   acc_s0 boundary/final + Merkle + roots + af_eval + CRT foldT0/foldT1 + 48 next/cap/dmeZero flushes
//   - Uses pinned `FN.PAIRK` (4 unreduced levels, ZERO CANON17 inside butterflies -> -925k ops!)
//   - Single-copy rot blobs, shared `AFN.E3_IN_MUL`, raw SUB in dme/dcur/cap!
// Stack in:  [r_zc(312B), col(1536B), next(768B), innerChal(2808B), alphaAir(24B)]
// Stack out: [partA1b_24B]
// 100% bit-exact with `prover/src/outer_air.rs::eval_part_a1b` and `rec_air_ref.mjs`!
import {asm} from './asm.mjs';
import {fPow, fInv, twoAdicGen, bitrev, u64le} from './js_ref.mjs';
import {FN, INV_16, INV_32} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS, StackBuilder} from './rec_air_kernels.mjs';
import {
  T, DOMAIN_LEAF, T0_MERKLE_LOAD_OFFS, T1_MERKLE_LOAD_OFFS, K0_IN, K1_IN, FINAL_LEN_IN,
} from './rec_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

const INV_4 = fInv(4n);

function buildRotStageBlob(kTop, halfIdx, sStart, sEnd) {
  const chunks = [];
  for (let s = sStart; s < sEnd; s++) {
    const pairs = 1 << (3 - s);
    const wInv = fInv(twoAdicGen(kTop - s));
    for (let m = 0; m < pairs; m++) {
      const mGlob = halfIdx * pairs + m;
      chunks.push(u64le(fPow(wInv, bitrev(mGlob, kTop - 1 - s))));
    }
  }
  return Uint8Array.from(Buffer.concat(chunks));
}

const LOCAL_FOLD_S0   = 91; // [v0..v15, rot64B] -> [s0, d0, ..., s7, d7] (NO INV_2!)
const LOCAL_PAIRK_LVL = 92; // [v_0..v_{2p-1}, ay_pk, rotChunk] -> [out_0..out_{p-1}] (unreduced via FN.PAIRK!)
const LOCAL_FOLD8     = 93; // [v0..v7, y1..y3, a1..a3, rot56B] -> [canon(8 * fold8)]
const LOCAL_FT0_HALF  = 94; // [y1..y3, a1..a3, rot56B, s0, d0..s7, d7, R0, R1, R2] -> [canon(16 * foldHalf)]
const LOCAL_FT1_SLICE = 95; // [dc0..4, dm0..4, t1s0..2, neg_t1s3, y0..3, a0..3] -> [fT1_k]
const LOCAL_ROT_H0    = 96; // [] -> [rotT0H0_56B]
const LOCAL_ROT_H1    = 97; // [] -> [rotT0H1_56B]
const LOCAL_HORNER_N  = 100; // [v_{n-1}..v_0, A0, A1, A2, n] -> [canon(sum v_i*alpha^{n-1-i})]
const A1B_LOCAL_IDS   = [91, 92, 93, 94, 95, 96, 97, 100];

export function buildRecAirPartA1b({compact = true, reservedIds = new Set()} = {}) {
  const defs = [];
  const def = (id, body) => defs.push(asm(body, id, 'DEFINE'));

  // 91. LOCAL_FOLD_S0: [v0..v15, rot64B] -> [s0, d0, ..., s7, d7] (ZERO INV_2! s_m = v0+v1 < 2P!)
  def(LOCAL_FOLD_S0, asm(
    -1, 'TOALTSTACK',
    'BEGIN',
      'SIZE', 8, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      2, 'PICK', 2, 'PICK', 'ADD', 'TOALTSTACK',
      'ROT', 'ROT', 'SUB', FN.P_PK, 'INVOKE', 'ADD',
      'MUL', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF', 'DROP', 1, 'ELSE', 0, 'ENDIF', 'UNTIL',
  ));

  // 92. LOCAL_PAIRK_LVL: [v_0..v_{2p-1}, ay_pk, rotChunk] -> [out_0..out_{p-1}] (ZERO CANON17 via pinned FN.PAIRK!)
  def(LOCAL_PAIRK_LVL, asm(
    'SWAP', FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE', // [..., v0, v1, rotChunk(3), R0(2), R1(1), R2(0)]
    -1, 'TOALTSTACK',
    'BEGIN',
      3, 'ROLL', 'SIZE', 8, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK', // [..., v0, v1, R0(3), R1(2), R2(1), r8(0)] | alt: -1, ..., rotRem
      B0, 'CAT', 'BIN2NUM',                                        // [..., v0(5), v1(4), R0(3), R1(2), R2(1), xi(0)]
      5, 'ROLL', 5, 'ROLL',                                        // [..., R0(5), R1(4), R2(3), xi(2), v0(1), v1(0)]
      FN.PAIRK, 'INVOKE',                                          // [..., R0(3), R1(2), R2(1), out(0)]
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                        // [..., R0(3), R1(2), R2(1), rotRem(0)] | alt: -1, ..., out
      'DUP', 'SIZE', 'NIP', 'NOT',
      'TOALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL', 'FROMALTSTACK', // [..., rotRem(3), R0(2), R1(1), R2(0)] + isDone
    'UNTIL',
    '2DROP', '2DROP',
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF', 'DROP', 1, 'ELSE', 0, 'ENDIF', 'UNTIL',
  ));

  // 93. LOCAL_FOLD8: [v0..v7, ay1, ay2, ay3, rot56B] -> [canon(8 * fold8)] (inlined 1-pair final stage!)
  {
    const fb = new StackBuilder(['v0', 'v1', 'v2', 'v3', 'v4', 'v5', 'v6', 'v7', 'ay0', 'ay1', 'ay2', 'rot']);
    for (let s = 0; s < 2; s++) {
      const pairs = 4 >> s;
      fb.roll('rot');
      fb.op(1, ['rc', 'rot'], pairs * 8, 'SPLIT');
      for (let i = 0; i < 2 * pairs; i++) fb.roll(`v${i}`);
      fb.roll(`ay${s}`); fb.roll('rc');
      fb.op(2 * pairs + 2, Array.from({length: pairs}, (_, m) => `v${m}`), LOCAL_PAIRK_LVL, 'INVOKE');
    }
    // s = 2 (1 single pair: inline directly without loop overhead!)
    fb.roll('ay2'); fb.op(1, ['R0', 'R1', 'R2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
    fb.roll('rot'); fb.op(1, 'xi', B0, 'CAT', 'BIN2NUM');
    fb.roll('v0'); fb.roll('v1');
    fb.op(6, ['R0', 'R1', 'R2', 'res'], FN.PAIRK, 'INVOKE');
    fb.op(4, 'res', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK');
    def(LOCAL_FOLD8, asm(...fb.finish()));
  }

  // 94. LOCAL_FT0_HALF: [s0, d0, ..., s7, d7, R0, R1, R2, ay1, ay2, ay3, rot56B] -> [canon(16 * foldHalf)]
  //     Zero deep ROLLs (stashes [ay1..3, rot56B] on altstack underneath -1)!
  def(LOCAL_FT0_HALF, asm(
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',   // alt (top->bot): [ay1, ay2, ay3, rot56B]
    -1, 'TOALTSTACK',
    8,
    'BEGIN',
      '1SUB', 'TOALTSTACK', // [..., s_m(4), d_m(3), R0(2), R1(1), R2(0)] | alt: cnt', ..., -1, ay1..3, rot56B
      2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      4, 'ROLL', 'ADD',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF', 'DROP', 1, 'ELSE', 0, 'ENDIF', 'UNTIL',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [v0..v7, ay1, ay2, ay3, rot56B]
    LOCAL_FOLD8, 'INVOKE',
  ));

  // 95. LOCAL_FT1_SLICE: [dc0..4, dm0..4, t1s0, t1s1, t1s2, neg_t1s3, y0..y3, a0..a3] -> [fT1_k]
  //     Factors t1s0/t1s1/t1s2 out of s=0 PAIRK (10 MULE_PKs instead of 16 per slice -> -18 MULE_PKs!)
  {
    const t1b = new StackBuilder([
      'dc0', 'dc1', 'dc2', 'dc3', 'dc4',
      'dm0', 'dm1', 'dm2', 'dm3', 'dm4',
      't1s0', 't1s1', 't1s2', 'nt1s3',
      'y0', 'y1', 'y2', 'y3', 'a0', 'a1', 'a2', 'a3',
    ]);
    t1b.roll('dc4'); t1b.pick('t1s0'); t1b.op(2, 'v4', FN.MULE_PK, 'INVOKE');
    t1b.pick('dm0'); t1b.pick('t1s1'); t1b.op(2, 'v5', FN.MULE_PK, 'INVOKE');
    t1b.pick('dm4'); t1b.pick('t1s2'); t1b.op(2, 'v14', FN.MULE_PK, 'INVOKE');
    t1b.pick('dm0'); t1b.roll('nt1s3'); t1b.op(2, 'v15', FN.MULE_PK, 'INVOKE');
    t1b.roll('a0'); t1b.roll('y0'); t1b.op(2, 'ay0', FN.MULE_PK, 'INVOKE');
    // Feed 16 items into s=0 LOCAL_PAIRK_LVL:
    t1b.roll('dc0'); t1b.roll('dc1'); t1b.roll('dc2'); t1b.roll('dc3');
    t1b.roll('v4'); t1b.roll('v5');
    t1b.pick('dm1'); t1b.pick('dm2'); t1b.pick('dm3'); t1b.roll('dm4');
    t1b.roll('dm0'); t1b.roll('dm1'); t1b.roll('dm2'); t1b.roll('dm3');
    t1b.roll('v14'); t1b.roll('v15');
    t1b.roll('ay0');
    t1b.push(null, buildRotStageBlob(K1_IN, 0, 0, 1));
    t1b.op(18, Array.from({length: 8}, (_, m) => `w${m}`), LOCAL_PAIRK_LVL, 'INVOKE');
    // Scale unscaled pairs: (w0, w1) *= t1s0, (w3, w4) *= t1s1, (w5, w6) *= t1s2!
    const scalePair = (a, b, sName) => {
      t1b.roll(a); t1b.op(1, a, FN.CANON17, 'INVOKE');
      t1b.roll(b); t1b.op(1, b, FN.CANON17, 'INVOKE');
      t1b.roll(sName); t1b.push(null, 2);
      t1b.op(4, [a, b], AFN.SCALE_N, 'INVOKE');
    };
    scalePair('w0', 'w1', 't1s0');
    scalePair('w3', 'w4', 't1s1');
    scalePair('w5', 'w6', 't1s2');
    for (let i = 0; i < 8; i++) t1b.roll(`w${i}`);
    for (let s = 1; s < 4; s++) { t1b.roll(`a${s}`); t1b.roll(`y${s}`); t1b.op(2, `ay${s}`, FN.MULE_PK, 'INVOKE'); }
    t1b.push(null, buildRotStageBlob(K1_IN, 0, 1, 4));
    t1b.op(12, 'f16', LOCAL_FOLD8, 'INVOKE');
    t1b.op(1, 'res', INV_16, 'MUL', FN.CANON17, 'INVOKE');
    if (t1b.frame.length !== 1) throw new Error(`LOCAL_FT1_SLICE leak: ${t1b.frame}`);
    def(LOCAL_FT1_SLICE, asm(...t1b.finish()));
  }

  def(LOCAL_ROT_H0, asm(buildRotStageBlob(K0_IN, 0, 1, 4)));
  def(LOCAL_ROT_H1, asm(buildRotStageBlob(K0_IN, 1, 1, 4)));
  def(LOCAL_HORNER_N, asm(
    0, 'SWAP',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      4, 'ROLL', 'ADD',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
  ));

  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'ichal', 'al']);
  const mul = (out = null) => sb.op(2, out, FN.MULE_PK, 'INVOKE');
  const mulR = (out = null) => sb.op(2, out, AFN.MULE_RAW, 'INVOKE');
  const add = (out = null) => sb.op(2, out, HFN.ADD_PK, 'INVOKE');
  const sub = (out = null) => sb.op(2, out, HFN.SUB_PK, 'INVOKE');
  const subR = (out = null) => sb.op(2, out, 'SUB', FN.P_PK, 'INVOKE', 'ADD');

  // ========================================================================= 1. Selectors
  sb.roll('rzc'); sb.op(1, ['r03', 'rzcRest'], 96, 'SPLIT');
  sb.roll('rzcRest'); sb.op(1, ['r47', 'r812'], 96, 'SPLIT');
  sb.roll('r812');
  sb.op(1, ['r8', 'r9', 'r10', 'r11', 'r12'], HFN.UNP_FWD_PK, 'INVOKE');

  sb.roll('r10'); sb.op(1, 'om10', HFN.ONE_M_PK, 'INVOKE');
  sb.roll('r11'); sb.op(1, 'om11', HFN.ONE_M_PK, 'INVOKE');
  sb.roll('om10'); sb.roll('om11'); mul('om1011');

  sb.pick('r8'); sb.op(1, 'om8', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r9'); sb.op(1, 'om9', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('om8'); sb.pick('om9'); mul('q2_0');
  sb.pick('r8'); sb.roll('om9'); mul('q2_1');
  sb.roll('om8'); sb.pick('r9'); mul('q2_2');
  sb.roll('r8'); sb.roll('r9'); mul('q2_3');

  for (let i = 0; i < 4; i++) { sb.roll(`q2_${i}`); sb.pick('om1011'); mul(`q4_${i}`); }
  sb.drop('om1011');

  sb.pick('r12'); sb.op(1, 'om12', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('q4_0'); sb.pick('om12'); mul('eq5_0');
  for (let i = 0; i < 4; i++) { sb.roll(`q4_${i}`); sb.pick('r12'); mul(`eq5_${16 + i}`); }
  sb.drop('r12');

  sb.roll('om12'); sb.roll('eq5_16'); add('b_t01');
  sb.roll('eq5_17'); sb.roll('eq5_18'); sb.op(2, null, 'ADD');
  sb.pick('eq5_19'); sb.op(2, 'b_t00', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('b_t01'); sb.pick('b_t00'); add('b_t01_00');

  sb.roll('r03'); sb.op(1, Array.from({length: 16}, (_, i) => `el_${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');
  sb.roll('r47'); sb.op(1, Array.from({length: 16}, (_, i) => `eh_${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');

  // Unified cT0_h = b_t01_00 * eh_h + b_t00 * eh_{h+8} (h=0..7) -> halves T0 Merkle & sel work (-140k ops & -180 B!)
  for (let h = 0; h < 8; h++) {
    sb.pick('b_t01_00'); sb.pick(`eh_${h}`); mulR();
    sb.pick('b_t00'); sb.pick(`eh_${h + 8}`); mulR();
    sb.op(2, `cT0_${h}`, 'ADD', FN.CANON17, 'INVOKE');
  }
  const eq8One = (o, out = null) => { sb.pick(`eh_${o >> 4}`); sb.pick(`el_${o & 15}`); mul(out); };
  const sumBilinear = (offs, hPfx, outName) => {
    const byH = new Map();
    for (const o of offs) {
      const h = o >> 4, l = o & 15;
      if (!byH.has(h)) byH.set(h, []);
      byH.get(h).push(l);
    }
    let rawCount = 0, hasAcc = false;
    for (const [h, ls] of byH.entries()) {
      sb.pick(`el_${ls[0]}`);
      for (let i = 1; i < ls.length; i++) { sb.pick(`el_${ls[i]}`); sb.op(2, null, 'ADD'); }
      if (ls.length > 1) sb.op(1, null, FN.CANON17, 'INVOKE');
      sb.pick(`${hPfx}${h}`); mulR();
      if (hasAcc) sb.op(2, null, 'ADD');
      hasAcc = true;
      rawCount++;
      if (rawCount === 8) { sb.op(1, null, FN.CANON17, 'INVOKE'); rawCount = 1; }
    }
    sb.op(1, outName, FN.CANON17, 'INVOKE');
  };

  sumBilinear(T0_MERKLE_LOAD_OFFS, 'cT0_', 'mk0');
  sumBilinear(T1_MERKLE_LOAD_OFFS, 'eh_', 'mk1');
  sb.roll('mk1'); sb.pick('b_t01'); mulR();
  sb.roll('mk0'); sb.op(2, 's_mk', 'ADD', FN.CANON17, 'INVOKE');

  eq8One(0, 'q8_0');
  eq8One(249, 'q8_249');
  sb.pick('cT0_0'); sb.pick('el_0'); mul('s_t0_0');
  sb.pick('cT0_0'); sb.pick('el_1'); mul('t0_s0');
  sb.pick('cT0_0'); sb.pick('el_11'); mul('t0_s1');
  sb.pick('cT0_1'); sb.pick('el_5'); mul('t0_s2');
  sb.pick('cT0_7'); sb.pick('el_9'); mul('s_rt0');
  for (let h = 7; h >= 0; h--) sb.drop(`cT0_${h}`);

  const mkSelT1 = (o, name) => { eq8One(o); sb.pick('b_t01'); mul(name); };
  mkSelT1(122, 's_t1_0');
  mkSelT1(123, 's_t1_1');
  mkSelT1(124, 't1_s0');
  mkSelT1(134, 't1_s1');
  mkSelT1(144, 't1_s2');
  mkSelT1(154, 't1_s3');
  mkSelT1(254, 's_rt1');

  sb.roll('q8_0'); sb.roll('eq5_0'); mul('s_row0');
  sb.roll('q8_249'); sb.pick('eq5_19'); mul('s_t0_done');

  eq8One(255); sb.roll('b_t01'); sb.roll('eq5_19'); sub(); mulR();
  sb.pick('eh_7'); sb.pick('eh_15'); add();
  sb.pick('el_10'); for (let l = 11; l <= 15; l++) { sb.pick(`el_${l}`); sb.op(2, null, 'ADD'); }
  sb.op(1, null, FN.CANON17, 'INVOKE');
  mul();
  sb.roll('b_t00'); mulR();
  sb.op(2, 's_pad', 'ADD', FN.CANON17, 'INVOKE');

  sb.drop('b_t01_00');
  for (let i = 15; i >= 0; i--) sb.drop(`eh_${i}`);
  for (let i = 15; i >= 0; i--) sb.drop(`el_${i}`);

  // ========================================================================= 2. Unpack col[0..52], nxt[0..32], me[0..20], raw[0..20], dme[0..15], dcur[0..15]
  sb.roll('col');
  sb.op(1, Array.from({length: 52}, (_, i) => `cur_${i}`), 52 * 24, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('nxt');
  sb.op(1, Array.from({length: 32}, (_, i) => `nxt_${i}`), HFN.UNP_FWD_PK, 'INVOKE');

  for (let i = 0; i < T; i++) sb.roll(`cur_${32 + i}`);
  sb.op(T, Array.from({length: T}, (_, i) => `me_${i}`), AFN.APPLY_ME_PK, 'INVOKE');
  for (let i = 0; i < T; i++) sb.pick(`nxt_${i}`);
  sb.op(T, Array.from({length: T}, (_, i) => `raw_${i}`), AFN.APPLY_ME_INV_PK, 'INVOKE');
  // Raw dme/dcur (< 2*P -> safe for CRT_FWD, MULE_PK, and MULE_RAW -> saves 30 CANON17 = -100k ops!)
  for (let i = 0; i < 15; i++) {
    sb.pick(`raw_${i}`); sb.pick(`me_${i}`); subR(`dme_${i}`);
    sb.pick(`raw_${i}`); sb.pick(`cur_${i}`); subR(`dcur_${i}`);
  }

  sb.pick('cur_0');
  for (let k = 1; k < 9; k++) { sb.pick(`cur_${k}`); sb.op(2, null, 2 * k, 'LSHIFTNUM', 'ADD'); }
  sb.op(1, 'idxRecomp', FN.CANON17, 'INVOKE');

  sb.roll('al');
  sb.op(1, 'al_pk', HFN.UNPF_FAST, 'INVOKE', 272, 'LSHIFTNUM', 'SWAP', 136, 'LSHIFTNUM', 'ADD', 'ADD');
  sb.pick('al_pk'); sb.op(1, ['A0', 'A1', 'A2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.pick('al_pk'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a2'); sb.op(1, 'a4', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a4'); sb.op(1, 'a8', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a8'); sb.roll('a2'); mul('a10');
  sb.roll('a8'); sb.roll('a4'); mul(); sb.roll('al_pk'); mul('a13');
  sb.push('acc', 0);

  const hornerPush = () => {
    sb.roll('acc');
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
    sb.op(4, 'acc', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE');
    sb.op(2, 'acc', 'ADD');
  };

  // ========================================================================= 3. acc_s0 + Merkle + roots (10 pushes)
  {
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

    sb.pick('ichal'); sb.op(1, null, 848, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP');
    sb.op(1, ['ss0_0', 'ss0_1', 'ss0_2'], 8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    for (let c = 0; c < 3; c++) {
      sb.pick('s_row0'); sb.pick(`cur_${25 + c}`); mulR();
      sb.pick('s_t0_done'); sb.roll(`amg2_${c}`); sb.roll(`ss0_${c}`); subR(); mulR();
      sb.op(2, null, 'ADD'); hornerPush();
    }
    sb.drop('s_t0_done'); sb.drop('s_row0');

    sb.pick('cur_29'); sb.pick('cur_29'); sb.op(1, null, 1, HFN.SUB_PK, 'INVOKE'); mul(); sb.pick('s_mk'); mulR(); hornerPush();
    sb.pick('cur_30'); sb.pick('cur_30'); sb.op(1, null, 1, HFN.SUB_PK, 'INVOKE'); mul(); sb.pick('s_mk'); mulR(); hornerPush();

    sb.pick('cur_29'); sb.pick('cur_30'); mul('m11');
    sb.pick('cur_29'); sb.pick('m11'); sub('m10');
    sb.pick('cur_30'); sb.pick('m11'); sub('m01');
    sb.pick('cur_29'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.pick('m01'); sub('m00');
    sb.pick('s_rt0'); sb.pick('s_rt1'); sb.op(2, null, 'ADD');
    sb.pick('s_mk'); sb.op(2, 'sRtAll', 'ADD', FN.CANON17, 'INVOKE');

    sb.pick('ichal'); sb.op(1, null, 80, 'SPLIT', 'DROP');
    sb.op(1, [...Array.from({length: 5}, (_, i) => `rt0_${i}`), ...Array.from({length: 5}, (_, i) => `rt1_${i}`)],
      'BEGIN', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    );
    for (let i = 0; i < 5; i++) {
      sb.pick('m00'); sb.pick(`raw_${i}`); mulR();
      sb.pick('m10'); sb.pick(`raw_${5 + i}`); mulR(); sb.op(2, null, 'ADD');
      sb.pick('m01'); sb.pick(`raw_${10 + i}`); mulR(); sb.op(2, null, 'ADD');
      sb.pick('m11'); sb.pick(`raw_${15 + i}`); mulR(); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
      sb.pick('s_mk'); mulR('mkCh');

      sb.pick('me_' + i); sb.pick('cur_' + (20 + i)); sb.op(2, null, 'ADD');
      sb.pick('sRtAll'); mulR();
      sb.pick('s_rt0'); sb.roll(`rt0_${i}`); sb.op(2, null, 'MUL');
      sb.pick('s_rt1'); sb.roll(`rt1_${i}`); sb.op(3, null, 'MUL', 'ADD');
      sb.roll('mkCh'); sb.op(2, null, 'ADD');
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('sRtAll'); sb.drop('m00'); sb.drop('m01'); sb.drop('m10'); sb.drop('m11');
  }

  // ========================================================================= 4. afEval (compact 15-iter loop!)
  {
    sb.pick('ichal'); sb.op(1, 'afBlob', 80, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
    sb.roll('afBlob'); sb.op(1, ['af0_24', 'afBlob'], 24, 'SPLIT');
    for (let m = FINAL_LEN_IN - 1; m >= 2; m--) sb.pick(`cur_${m}`);
    sb.pick('cur_0');
    sb.roll('af0_24');
    sb.op(1, ['af_0', 'af_1', 'af_2'], 8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    sb.roll('afBlob');
    sb.op(FINAL_LEN_IN - 1 + 4, ['af_0', 'af_1', 'af_2'],
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK',
        8, 'SPLIT', 8, 'SPLIT',
        B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM',
        4, 'PICK', 'MUL', 3, 'ROLL', 'ADD',
        'ROT', 3, 'PICK', 'FROMALTSTACK', 'MUL', 'ADD',
        'ROT', 3, 'ROLL', 'FROMALTSTACK', 'MUL', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      FN.CANON17, 'INVOKE', 'TOALTSTACK',
      FN.CANON17, 'INVOKE', 'TOALTSTACK',
      FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
    );
  }

  // ========================================================================= 5. CRT foldT0 (FN.PAIRK!) + foldT1 (FN.PAIRK!)
  for (let i = 0; i < 15; i++) sb.pick(`dcur_${i}`);
  sb.pick('t0_s0'); sb.push(null, 15);
  sb.op(17, Array.from({length: 15}, (_, i) => `t0v0_${i}`), AFN.SCALE_N, 'INVOKE');
  sb.pick('t0_s1'); sb.pick('dme_0'); mul('t0v0_15');
  sb.push(null, buildRotStageBlob(K0_IN, 0, 0, 1));
  sb.op(17, Array.from({length: 16}, (_, i) => (i & 1 ? `h0d_${i >> 1}` : `h0s_${i >> 1}`)), LOCAL_FOLD_S0, 'INVOKE');

  for (let i = 0; i < 14; i++) sb.pick(`dme_${1 + i}`);
  sb.pick('t0_s1'); sb.push(null, 14);
  sb.op(16, Array.from({length: 14}, (_, i) => `t0v1_${i}`), AFN.SCALE_N, 'INVOKE');
  sb.pick('t0_s2'); sb.pick('dme_0'); mul('t0v1_14');
  sb.pick('t0_s2'); sb.pick('dme_1'); mul('t0v1_15');
  sb.push(null, buildRotStageBlob(K0_IN, 1, 0, 1));
  sb.op(17, Array.from({length: 16}, (_, i) => (i & 1 ? `h1d_${i >> 1}` : `h1s_${i >> 1}`)), LOCAL_FOLD_S0, 'INVOKE');

  for (let m = 0; m < 5; m++) {
    for (let c = 0; c < 3; c++) sb.roll(`dcur_${3 * m + c}`);
    sb.op(3, [`dc${m}_0`, `dc${m}_1`, `dc${m}_2`], AFN.CRT_FWD, 'INVOKE');
  }
  for (let m = 0; m < 5; m++) {
    for (let c = 0; c < 3; c++) sb.pick(`dme_${3 * m + c}`);
    sb.op(3, [`dm${m}_0`, `dm${m}_1`, `dm${m}_2`], AFN.CRT_FWD, 'INVOKE');
  }

  sb.roll('ichal'); sb.op(1, null, 464, 'SPLIT', 'NIP', 216, 'SPLIT', 'DROP');
  sb.op(1, [
    ...Array.from({length: 5}, (_, i) => `a0_${i}_0`),
    ...Array.from({length: 4}, (_, i) => `a1_${i}_0`),
  ], HFN.UNP_FWD_PK, 'INVOKE');
  for (let i = 0; i < 5; i++) {
    sb.pick(`a0_${i}_0`); sb.op(1, `a0_${i}_1`, AFN.FROB_PK, 'INVOKE');
    sb.pick(`a0_${i}_1`); sb.op(1, `a0_${i}_2`, AFN.FROB_PK, 'INVOKE');
  }
  for (let i = 0; i < 4; i++) {
    sb.pick(`a1_${i}_0`); sb.op(1, `a1_${i}_1`, AFN.FROB_PK, 'INVOKE');
    sb.pick(`a1_${i}_1`); sb.op(1, `a1_${i}_2`, AFN.FROB_PK, 'INVOKE');
  }

  sb.pick('t1_s3'); sb.op(1, 'neg_t1s3', AFN.PK_NEG, 'INVOKE');

  for (let k = 0; k < 3; k++) {
    const last = k === 2;
    const use = (name) => (last ? sb.roll(name) : sb.pick(name));

    sb.roll(`a0_4_${k}`); sb.pick('cur_24'); mul('ay4');
    sb.pick('ay4'); sb.op(1, 'c4_0', '1ADD', INV_32, 'MUL', FN.CANON17, 'INVOKE');
    sb.roll('ay4'); sb.op(1, 'c4_1', HFN.ONE_M_PK, 'INVOKE', INV_32, 'MUL', FN.CANON17, 'INVOKE');

    // Precompute ay1, ay2, ay3 ONCE per slice k across BOTH h0 & h1 (-9 MULE_PK = -60k ops!)
    sb.roll(`a0_0_${k}`); sb.pick('cur_20'); mul();
    sb.op(1, ['ayR0', 'ayR1', 'ayR2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
    for (let s = 1; s < 4; s++) { sb.roll(`a0_${s}_${k}`); sb.pick(`cur_${20 + s}`); mul(`ay_${s}`); }

    for (let m = 0; m < 8; m++) { use(`h0s_${m}`); use(`h0d_${m}`); }
    sb.pick('ayR0'); sb.pick('ayR1'); sb.pick('ayR2');
    sb.pick('ay_1'); sb.pick('ay_2'); sb.pick('ay_3');
    sb.push(null, LOCAL_ROT_H0, 'INVOKE');
    sb.op(23, null, LOCAL_FT0_HALF, 'INVOKE');
    sb.roll('c4_0'); mulR('h0');

    for (let m = 0; m < 8; m++) { use(`h1s_${m}`); use(`h1d_${m}`); }
    sb.roll('ayR0'); sb.roll('ayR1'); sb.roll('ayR2');
    sb.roll('ay_1'); sb.roll('ay_2'); sb.roll('ay_3');
    sb.push(null, LOCAL_ROT_H1, 'INVOKE');
    sb.op(23, null, LOCAL_FT0_HALF, 'INVOKE');
    sb.roll('c4_1'); mulR();
    sb.roll('h0'); sb.op(2, `fT0_${k}`, 'ADD', FN.CANON17, 'INVOKE');

    for (let m = 0; m < 5; m++) sb.roll(`dc${m}_${k}`);
    for (let m = 0; m < 5; m++) sb.roll(`dm${m}_${k}`);
    sb.pick('t1_s0'); sb.pick('t1_s1'); sb.pick('t1_s2'); sb.pick('neg_t1s3');
    for (let s = 0; s < 4; s++) sb.pick(`cur_${20 + s}`);
    for (let s = 0; s < 4; s++) sb.roll(`a1_${s}_${k}`);
    sb.op(22, `fT1_${k}`, LOCAL_FT1_SLICE, 'INVOKE');
  }
  sb.drop('neg_t1s3');

  sb.roll('fT0_0'); sb.roll('fT0_1'); sb.roll('fT0_2');
  sb.op(3, ['fT0_c0', 'fT0_c1', 'fT0_c2'], AFN.CRT_INV, 'INVOKE');
  sb.roll('fT1_0'); sb.roll('fT1_1'); sb.roll('fT1_2');
  sb.op(3, ['fT1_c0', 'fT1_c1', 'fT1_c2'], AFN.CRT_INV, 'INVOKE');

  // ========================================================================= 6. Flush final 48 pushes
  {
    const sumRaw = (names, outName) => {
      sb.pick(names[0]);
      for (let i = 1; i < names.length; i++) { sb.pick(names[i]); sb.op(2, null, 'ADD'); }
      sb.op(1, outName, FN.CANON17, 'INVOKE');
    };
    sumRaw(['s_t0_0', 's_t1_1'], 'nSelBase');
    sumRaw(['nSelBase', 's_t1_0'], 'nSel01');
    sumRaw(['t0_s0', 't0_s1'], 's01_t0');
    sumRaw(['s01_t0', 't0_s2'], 's012_t0');
    sumRaw(['t1_s0', 't1_s1', 't1_s2'], 's012_t1');
    sumRaw(['s012_t1', 't1_s3'], 's0123_t1');
    sb.pick('s012_t1'); sb.pick('t1_s3'); sub('curW_t1');
    sumRaw(['s_rt0', 's_pad', 's_rt1', 's_mk'], 'sAccPres');

    sb.pick('nSel01'); sb.roll('nxt_0'); mulR();
    sb.pick('s_t1_0'); sb.pick('cur_16'); mulR();
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

    sb.roll('nSel01'); sb.roll('nxt_1'); mulR();
    sb.pick('s_t1_0'); sb.pick('cur_24'); mulR();
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

    // Pushes 2..14: factor nSelBase OUTSIDE 13-iter Horner (-50k ops!)
    for (let i = 14; i >= 2; i--) sb.roll(`nxt_${i}`);
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 13);
    sb.op(13 + 4, 'sNxt', LOCAL_HORNER_N, 'INVOKE');
    sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('a13'); mulR();
    sb.roll('sNxt'); sb.pick('nSelBase'); mulR();
    sb.op(2, 'acc', 'ADD');

    sb.pick('nSelBase'); sb.roll('nxt_15'); mulR();
    sb.pick('nSelBase'); sb.op(1, null, DOMAIN_LEAF, 'MUL');
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

    sb.pick('nSelBase'); sb.roll('nxt_16'); mulR();
    sb.pick('s_t0_0'); sb.op(1, null, 34, 'MUL');
    sb.pick('s_t1_1'); sb.op(2, null, 50, 'MUL', 'ADD');
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

    for (let i = 17; i < T; i++) { sb.pick('nSelBase'); sb.roll(`nxt_${i}`); mulR(); hornerPush(); }
    sb.drop('nSelBase');

    sumRaw(['s_t0_0', 's_t1_1', 's012_t0', 's0123_t1', 's_mk'], 'nSel20_23');
    sumRaw(['s01_t0', 's012_t1'], 'c20_23');
    for (let i = 20; i < 24; i++) {
      sb.pick('nSel20_23'); sb.roll(`nxt_${i}`); mulR();
      sb.pick('c20_23'); sb.pick(`cur_${i}`); mulR();
      sb.pick('s_t0_0'); sb.pick(`cur_${i - 4}`); mulR(); sb.op(2, null, 'ADD');
      sb.pick('s_t1_1'); sb.pick(i === 20 ? 'cur_1' : `cur_${i - 5}`); mulR(); sb.op(2, null, 'ADD');
      sb.pick('s_mk'); sb.pick(`raw_${i - 20}`); mulR(); sb.op(2, null, 'ADD');
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('c20_23'); sb.drop('nSel20_23');

    sumRaw(['s_t0_0', 's012_t0', 't1_s3', 's_mk'], 'nSel24');
    sb.roll('nSel24'); sb.roll('nxt_24'); mulR();
    sb.pick('s01_t0'); sb.pick('cur_24'); mulR();
    sb.pick('s_t0_0'); sb.pick('cur_20'); mulR(); sb.op(2, null, 'ADD');
    sb.pick('s_mk'); sb.pick('raw_4'); mulR(); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
    hornerPush();

    sumRaw(['s_t1_0', 's_t1_1', 's012_t0', 's0123_t1', 'sAccPres'], 'c25_27');
    sumRaw(['c25_27', 's_t0_0'], 'nSel25_27');
    for (let c = 0; c < 3; c++) {
      sb.pick('nSel25_27'); sb.roll(`nxt_${25 + c}`); mulR();
      sb.pick('c25_27'); sb.pick(`cur_${25 + c}`); mulR();
      sb.pick('s_t0_0'); sb.roll(`amg_${c}`); mulR(); sb.op(2, null, 'ADD');
      sb.roll(`fT0_c${c}`); sb.op(2, null, 'ADD');
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('nSel25_27'); sb.drop('c25_27');

    sumRaw(['s_t0_0', 's_t1_0'], 'sSt01');
    sumRaw(['s_t1_1', 's012_t0', 's0123_t1'], 'c28');
    sumRaw(['c28', 'sSt01', 's_mk'], 'nSel28');
    sb.roll('nSel28'); sb.roll('nxt_28'); mulR();
    sb.roll('c28'); sb.pick('cur_28'); mulR();
    sb.roll('sSt01'); sb.roll('idxRecomp'); mulR(); sb.op(2, null, 'ADD');
    sb.pick('cur_28'); sb.pick('cur_29'); sub();
    sb.pick('cur_30'); sb.op(1, null, 1, 'LSHIFTNUM', FN.CANON17, 'INVOKE'); sub();
    sb.op(1, null, INV_4, 'MUL', FN.CANON17, 'INVOKE');
    sb.pick('s_mk'); mulR(); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
    hornerPush();

    sumRaw(['s_t1_1', 's012_t1'], 'nSel29_31');
    for (let c = 0; c < 3; c++) {
      sb.pick('nSel29_31'); sb.roll(`nxt_${29 + c}`); mulR();
      sb.pick('s_t1_1'); sb.roll(`af_${c}`); mulR(); sb.op(2, null, 'ADD');
      sb.pick('curW_t1'); sb.pick(`cur_${29 + c}`); mulR();
      sb.roll(`fT1_c${c}`); sb.op(2, null, 'ADD');
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('nSel29_31');

    // cap loop (raw SUB -> saves 10 CANON17!)
    sumRaw(['t0_s0', 't1_s0'], 'capCur');
    sumRaw(['t0_s1', 't0_s2', 't1_s1', 't1_s2', 't1_s3'], 'capMe');
    for (let i = 19; i >= 15; i--) { sb.roll(`raw_${i}`); sb.roll(`cur_${i}`); sb.roll(`me_${i}`); }
    sb.roll('acc'); sb.roll('capCur'); sb.roll('capMe'); sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 5);
    sb.op(15 + 7, ['acc'],
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        8, 'PICK', 8, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 5, 'PICK', AFN.MULE_RAW, 'INVOKE', 'TOALTSTACK',
        7, 'ROLL', 7, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 4, 'PICK', AFN.MULE_RAW, 'INVOKE',
        'FROMALTSTACK', 'ADD', 'TOALTSTACK',
        5, 'ROLL', 3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL',
      'DROP', '2DROP', '2DROP', 'DROP',
    );

    sb.pick('t0_s2'); sb.roll('dme_4'); mulR(); hornerPush();
    sumRaw(['t0_s2', 't1_s3'], 'dmeZ5_14');
    // Pushes 48..57: factor dmeZ5_14 OUTSIDE 10-iter Horner (-35k ops!)
    for (let i = 14; i >= 5; i--) sb.roll(`dme_${i}`);
    sb.roll('A0'); sb.roll('A1'); sb.roll('A2'); sb.push(null, 10);
    sb.op(10 + 4, 'sDmeZ', LOCAL_HORNER_N, 'INVOKE');
    sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('a10'); mulR();
    sb.roll('sDmeZ'); sb.roll('dmeZ5_14'); mulR();
    sb.op(2, 'acc', 'ADD');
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
    throw new Error(`Part A1b stack leak: [${sb.frame.join(', ')}]`);
  }

  const raw = asm(...sb.finish());
  const fullDefs = Buffer.concat([...defs, asm(raw, 98, 'DEFINE')]);
  if (!compact) return fullDefs;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...A1B_LOCAL_IDS, ...reservedIds, 98, 99]);
  const frozen = new Set([LOCAL_FOLD_S0, LOCAL_PAIRK_LVL, LOCAL_FOLD8, LOCAL_HORNER_N]);
  return compactProgram(fullDefs, {minSave: 2, maxOutlines: 180, pinnedIds: pinned, frozenOrigIds: frozen}).bytecode;
}
