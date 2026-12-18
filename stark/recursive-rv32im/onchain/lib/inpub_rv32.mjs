// Compact, High-Speed CashVM (BCH-2026) INPUB Builders for Stage 3 (`REC3-RV32IM-v1`):
//   1. `buildInPubRv32ABlob()`:
//        Stack in:  [innerChal(5069B)]
//        Stack out: [tShift(24) || sigCol(24) || sigNext(24) || w0(24)] (96 B)
//        Computes 9-bit inner cyclic shift T(r_zc, r_sh), 64-col Horner sigCol, 4-col Horner sigNext,
//        and exact analytic w0_rv32im (M0_in=16, LOG_ROWS=9, N_COLS=64, NEXT_COLS=[0,1,60,61], DEG_ZC=8)
//        using 3-bit x 4-bit tensor-product Libra factoring!
//   2. `buildInPubRv32BBlob()`:
//        Stack in:  [innerChal(5069B), w0_24(24B)]
//        Stack out: [sumW0(24) || clExp(24) || eqGkr0..5(144) || eqLu(24)] (216 B = 9 EFs!)
//        Computes sum_W0 directly from q0_idx[23] via MK_POW(W20) + POW6 + PREP_EQ2 + EVAL_EQ_POW_BASE,
//        wOod + fFin -> clExp, all 6 4-ary GKR eq_gkr[k] from gkr_r[49], and eq_lu = eval_eq(r_row_lu, r_zc)!
//   3. `buildPubRowDeriveBlob()`:
//        Stack in:  [r_zc(216B), gamma_lu(24B), pub_elf(144B), pub_io_blob]
//        Stack out: [pub_row(264B)] (exact 11-EF PubRowEval blob for blob_rv32Air & blob_rv32Leaf!)
//        Computes pub_in/pub_out MLEs (n_in <= 8, n_out <= 8) via factored eq3 + algebraic is_extra_ram & is_ram_step!
import {asm} from './asm.mjs';
import {FN, SHL, W20} from './kernels.mjs';
import {HFN, StackBuilder, pk17, pk24To17} from './rec_ops.mjs';
import {compactProgram} from './compact.mjs';
import {
  IC_OFF, GKR_LAYERS, GKR_R_ROW_LU_OFF, RV32_Q0, RV32_M1_IN,
  TAG_PUB_IN, TAG_PUB_OUT,
} from './rv32im_ref.mjs';

const B0 = Uint8Array.of(0);
const B_SLOT = 1n << BigInt(SHL);
export const X_PK = B_SLOT;           // (0, 1, 0)
export const X2_PK = B_SLOT * B_SLOT; // (0, 0, 1)

const sliceBlob = (off, len) => {
  const ops = [];
  if (off > 0) ops.push(off, 'SPLIT', 'NIP');
  ops.push(len, 'SPLIT', 'DROP');
  return ops;
};

const IFN = {
  EXPAND_EQ3: -60,
  EXPAND_EQ4: -61,
};

function defExpandEq34(defs) {
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  // EXPAND_EQ3: [b0, b1, b2] -> [e0..e7]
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
    def(IFN.EXPAND_EQ3, ...sb.finish());
  }
  // EXPAND_EQ4: [r03_96B] -> [e0..e15]
  {
    const sb = new StackBuilder(['r03']);
    sb.roll('r03'); sb.op(1, ['r0', 'r1', 'r2', 'r3'], HFN.UNP_FWD_PK, 'INVOKE');
    sb.roll('r3'); sb.op(1, [], 'TOALTSTACK');
    sb.op(3, Array.from({length: 8}, (_, i) => `t${i}`), IFN.EXPAND_EQ3, 'INVOKE');
    sb.push('r3', 'FROMALTSTACK');
    for (let i = 0; i < 8; i++) { sb.pick(`t${i}`); sb.pick('r3'); sb.op(2, `e${8 + i}`, FN.MULE_PK, 'INVOKE'); }
    sb.drop('r3');
    for (let i = 0; i < 8; i++) { sb.roll(`t${i}`); sb.pick(`e${8 + i}`); sb.op(2, `e${i}`, HFN.SUB_PK, 'INVOKE'); }
    for (let i = 8; i < 16; i++) sb.roll(`e${i}`);
    def(IFN.EXPAND_EQ4, ...sb.finish());
  }
}

// ========================================================================= 1. buildInPubRv32ABlob()
// Stack in:  [innerChal(5069B)]
// Stack out: [tShift(24) || sigCol(24) || sigNext(24) || w0(24)] (96 B)
export function buildInPubRv32ABlob({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  defExpandEq34(defs);

  const sb = new StackBuilder(['ic']);

  // (a) tShift = 9-bit cyclic shift T(r_zc(216B), r_sh(216B)) -> 24B (direct FN.EVAL_SHIFT_T_13!)
  sb.pick('ic'); sb.op(1, 'rzcB', ...sliceBlob(IC_OFF.R_ZC, 216));
  sb.pick('ic'); sb.op(1, 'rshB', ...sliceBlob(IC_OFF.R_SH, 216));
  sb.pick('rzcB'); sb.pick('rshB');
  sb.op(2, 'tShift24', FN.EVAL_SHIFT_T_13, 'INVOKE');

  // (b) w0_rv32im(zFull[16], r_zc[9], r_sh[9], gamma_col, beta_sh, eta)
  sb.pick('ic'); sb.op(1, 'zFull', ...sliceBlob(IC_OFF.Z_FULL, 384));
  sb.pick('ic'); sb.op(1, 'gCol', IC_OFF.GAMMA_COL, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'bSh', IC_OFF.BETA_SH, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'eta', IC_OFF.ETA, HFN.GET_PK17, 'INVOKE');

  const getZ = (i, name = null) => { sb.pick('zFull'); sb.op(1, name, i * 24, HFN.GET_PK17, 'INVOKE'); };

  // col_w_gamma = prod_{b=0..5} (1 - z[10+b] + gp * z[10+b])
  sb.pick('zFull'); sb.op(1, null, ...sliceBlob(10 * 24, 6 * 24));
  sb.pick('gCol');
  sb.op(2, 'colWG',
    1, 'ROT', 'ROT',
    'BEGIN',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17, 'DUP', HFN.ONE_M_PK, 'INVOKE',
      'SWAP', 2, 'PICK', FN.MULE_PK, 'INVOKE', HFN.ADD_PK, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE', 'SWAP',
      'DUP', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'SWAP',
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // col_w_beta for NEXT_COLS = [0, 1, 60, 61]:
  //   (1 - z11) * (1 - z10 + bSh*z10) * (prod_{b=12..15}(1-z_b) + bSh^2 * prod_{b=12..15} z_b)
  for (let b = 10; b <= 15; b++) getZ(b, `z${b}`);
  sb.pick('z10'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  sb.roll('z10'); sb.pick('bSh'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'p0', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('z11'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  sb.roll('p0'); sb.op(2, 'n1p0', FN.MULE_PK, 'INVOKE');
  // loHi4 = (1-z12)*(1-z13)*(1-z14)*(1-z15), hiHi4 = z12*z13*z14*z15
  sb.pick('z12'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  for (const nm of ['z13', 'z14', 'z15']) {
    sb.pick(nm); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  }
  sb.renameTop(1, ['loHi4']);
  sb.roll('z12'); sb.roll('z13'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('z14'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('z15'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('bSh'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('loHi4'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('n1p0'); sb.op(2, 'colWB', FN.MULE_PK, 'INVOKE');

  // wit_part = (1 - z0) * (eq(r_zc, z[1..10])*colWG + eta*eq(r_sh, z[1..10])*colWB)
  sb.pick('zFull'); sb.op(1, 'zRow', ...sliceBlob(24, 216));
  sb.pick('rzcB'); sb.pick('zRow'); sb.op(2, null, FN.EVAL_EQ, 'INVOKE');
  sb.roll('colWG'); sb.op(2, 'w1', HFN.MULE_RAW, 'INVOKE');
  sb.pick('rshB'); sb.roll('zRow'); sb.op(2, null, FN.EVAL_EQ, 'INVOKE');
  sb.roll('colWB'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('eta'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('w1'); sb.op(2, 'wSum', 'ADD', FN.CANON17, 'INVOKE');
  getZ(0, 'z0'); sb.roll('wSum'); sb.pick('z0'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  sb.op(2, 'witPart', FN.MULE_PK, 'INVOKE');

  // midZero = prod_{b=3..7} (1 - z[b]) (5 bits: z3, z4, z5, z6, z7)
  getZ(3); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  for (let b = 4; b <= 7; b++) {
    getZ(b); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  }
  sb.renameTop(1, ['midZero']);

  // laneW = (1-z1)*(1-z2) + X*z1*(1-z2) + X^2*(1-z1)*z2
  getZ(1, 'z1'); getZ(2, 'z2');
  sb.pick('z1'); sb.op(1, 'om1', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z2'); sb.op(1, 'om2', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('om1'); sb.pick('om2'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('z1'); sb.roll('om2'); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(1, null, X_PK, HFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.roll('om1'); sb.roll('z2'); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(1, null, X2_PK, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'laneW', 'ADD', FN.CANON17, 'INVOKE');

  // eta2..eta5
  sb.pick('eta'); sb.op(1, 'eta2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('eta2'); sb.pick('eta'); sb.op(2, 'eta3', FN.MULE_PK, 'INVOKE');
  sb.pick('eta3'); sb.pick('eta'); sb.op(2, 'eta4', FN.MULE_PK, 'INVOKE');
  sb.pick('eta4'); sb.roll('eta'); sb.op(2, 'eta5', FN.MULE_PK, 'INVOKE');

  // Factor eq7(z[8..14]) = eq4_hi(z[11..14]) * eq3_lo(z[8..10])!
  getZ(8, 'z8'); getZ(9, 'z9'); getZ(10, 'z10_');
  sb.pick('z8'); sb.pick('z9'); sb.pick('z10_');
  sb.op(3, Array.from({length: 8}, (_, k) => `el${k}`), IFN.EXPAND_EQ3, 'INVOKE');
  sb.roll('zFull'); sb.op(1, Array.from({length: 16}, (_, k) => `eh${k}`), ...sliceBlob(11 * 24, 4 * 24), IFN.EXPAND_EQ4, 'INVOKE');
  // Drop unused eh10..eh15 immediately!
  for (let h = 15; h >= 10; h--) sb.drop(`eh${h}`);

  sb.pick('eh0'); sb.pick('el0'); sb.op(2, 'e0', FN.MULE_PK, 'INVOKE');
  sb.pick('el0'); sb.op(1, 'omEl0', HFN.ONE_M_PK, 'INVOKE');

  // sumSh18 = eh0*(1 - el0) + eh1 + eh2*(el0 + el1 + el2)
  sb.pick('eh0'); sb.pick('omEl0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.pick('eh2');
  sb.pick('el0'); sb.pick('el1'); sb.pick('el2'); sb.op(3, null, 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD'); sb.pick('eh1'); sb.op(2, 'sumSh18', 'ADD', FN.CANON17, 'INVOKE');

  // shR = e0 + eh0*(el1*r0 + el2*r0^2 + el3*r1 + el4*r1^2 + el5*r2 + el6*r2^2 + el7*r3)
  //          + eh1*(el0*r3^2 + el1*r4 + el2*r4^2 + el3*r5 + el4*r5^2 + el5*r6 + el6*r6^2 + el7*r7)
  //          + eh2*(el0*r7^2 + el1*r8 + el2*r8^2)
  sb.roll('rshB'); sb.op(1, Array.from({length: 9}, (_, i) => `rs${i}`), HFN.UNP_FWD_PK, 'INVOKE');
  for (let i = 0; i < 9; i++) { sb.pick(`rs${i}`); sb.op(1, `rsq${i}`, 'DUP', FN.MULE_PK, 'INVOKE'); }
  const dotBucket = (pairs, ehName) => {
    for (let j = 0; j < pairs.length; j++) {
      sb.pick(pairs[j][0]); sb.roll(pairs[j][1]); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
      if (j > 0) sb.op(2, null, 'ADD');
    }
    sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick(ehName); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  };
  dotBucket([['el1', 'rs0'], ['el2', 'rsq0'], ['el3', 'rs1'], ['el4', 'rsq1'], ['el5', 'rs2'], ['el6', 'rsq2'], ['el7', 'rs3']], 'eh0');
  dotBucket([['el0', 'rsq3'], ['el1', 'rs4'], ['el2', 'rsq4'], ['el3', 'rs5'], ['el4', 'rsq5'], ['el5', 'rs6'], ['el6', 'rsq6'], ['el7', 'rs7']], 'eh1');
  sb.op(2, null, 'ADD');
  dotBucket([['el0', 'rsq7'], ['el1', 'rs8'], ['el2', 'rsq8']], 'eh2');
  sb.op(2, null, 'ADD'); sb.pick('e0'); sb.op(2, 'shR', 'ADD', FN.CANON17, 'INVOKE');

  // shAcc = eta4*(512*e0 + 256*sumSh18) + eta5*shR
  sb.pick('e0'); sb.op(1, null, 9, 'LSHIFTNUM');
  sb.roll('sumSh18'); sb.op(2, null, 8, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('eta4'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('shR'); sb.roll('eta5'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'shAcc', 'ADD', FN.CANON17, 'INVOKE');

  // sumZc72 = (sum_{h=0..8} eh_h) + el0*(eh9 - eh0)
  // Also precompute sumEh1_8 = sum_{h=1..8} eh_h for zcR!
  sb.pick('eh1');
  for (let h = 2; h <= 8; h++) { sb.pick(`eh${h}`); sb.op(2, null, 'ADD'); }
  sb.op(1, 'sumEh18', FN.CANON17, 'INVOKE');
  sb.pick('sumEh18'); sb.pick('eh0'); sb.op(2, null, 'ADD');
  sb.pick('el0'); sb.pick('eh9'); sb.pick('eh0'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'sumZc72', 'ADD', FN.CANON17, 'INVOKE');

  // zcR via exact 9-iter tensor product:
  //   prod_i = (omZ8 + z8*r_i) * (omZ9 + z9*r_i^2) * (omZ10 + z10*r_i^4)
  //   zcR = (sum_{i=0..8} eh_i * prod_i) + el0 * (sum_{i=0..8} eh_{i+1} * r_i^8 - sumEh18)
  for (let l = 7; l >= 1; l--) sb.drop(`el${l}`);
  sb.drop('omEl0');
  // r8Acc init = P_PK - sumEh18 (i.e. -sumEh18 mod P)
  sb.roll('sumEh18'); sb.op(1, 'r8Acc', FN.P_PK, 'INVOKE', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');
  sb.push('zcR', 0);
  sb.pick('z8'); sb.op(1, 'omZ8', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z9'); sb.op(1, 'omZ9', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z10_'); sb.op(1, 'omZ10', HFN.ONE_M_PK, 'INVOKE');
  sb.roll('z8'); sb.op(1, ['Z8_0', 'Z8_1', 'Z8_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.roll('z9'); sb.op(1, ['Z9_0', 'Z9_1', 'Z9_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.roll('z10_'); sb.op(1, ['Z10_0', 'Z10_1', 'Z10_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.roll('r8Acc'); sb.roll('zcR'); sb.roll('rzcB');
  for (let i = 0; i <= 9; i++) sb.roll(`eh${i}`); // eh9 on top -> 10x TOALTSTACK puts eh0 on top of alt!
  sb.op(25, ['r8Acc', 'zcR'],
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'SWAP', ...pk24To17,
      'DUP', 13, 'PICK', 13, 'PICK', 13, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 16, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',
      'DUP', 11, 'PICK', 11, 'PICK', 11, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 16, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE',
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',
      'DUP', 8, 'PICK', 8, 'PICK', 8, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 15, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', HFN.MULE_RAW, 'INVOKE', 3, 'ROLL', 'ADD', FN.CANON17, 'INVOKE',
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.MULE_RAW, 'INVOKE', 3, 'ROLL', 'ADD', FN.CANON17, 'INVOKE',
      'SWAP', 'ROT', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
  );
  // Note: 9 * MULE_RAW < 135*P^2? Wait: 9*15 = 135 > 128 -> check!
  // Actually each MULE_RAW has max lane: a0*b0 + 7*(a1*b2 + a2*b1) < 15*P^2.
  // 9 * 15*P^2 = 135*P^2 < 135 * 2^128 < 2^135.08 < 2^135? WAIT: 2^135 = 128*2^128! 135 > 128 -> SIGNED 17-BYTE OVERFLOW RISK!!
  // THANK GOODNESS WE CHECKED! Let's canonize inside or every step — actually CANON17 on `r8Acc` and `zcR` inside the 9-iter loop is only 18*3.1k = 55k ops and 100% overflow-proof!
  sb.roll('r8Acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('el0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('zcR'); sb.op(2, 'zcR', 'ADD', FN.CANON17, 'INVOKE');

  // zcAcc = eta2*(512*e0 + 256*sumZc72) + eta3*zcR
  sb.roll('e0'); sb.op(1, null, 9, 'LSHIFTNUM');
  sb.roll('sumZc72'); sb.op(2, null, 8, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('eta2'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('zcR'); sb.roll('eta3'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'zcAcc', 'ADD', FN.CANON17, 'INVOKE');

  // w0_24 = witPart + z0 * midZero * laneW * ((1-z15)*zcAcc + z15*shAcc)
  sb.pick('z15'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.roll('zcAcc'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('z15'); sb.roll('shAcc'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('laneW'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('midZero'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('z0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('witPart'); sb.op(2, 'w0_24', 'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');

  // (c) sigCol (64 EFs = 1,536 B = 8 x 192 B chunked!) & sigNext (4 EFs = 96 B)
  const revHornerChunked = (chunkBytes) => [
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', chunkBytes, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT',
        'SWAP', 'TOALTSTACK', ...pk24To17, 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  ];
  const revHornerLoop = [
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK', ...pk24To17, 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  ];

  sb.pick('ic'); sb.op(1, null, ...sliceBlob(IC_OFF.COL_EVAL, 1536));
  sb.roll('gCol'); sb.op(1, ['G0', 'G1', 'G2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.op(4, 'sigCol24', ...revHornerChunked(192));

  sb.roll('ic'); sb.op(1, null, ...sliceBlob(IC_OFF.NEXT_EVAL, 96));
  sb.roll('bSh'); sb.op(1, ['B0', 'B1', 'B2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.op(4, 'sigNext24', ...revHornerLoop);

  // Output 96 B: tShift24 || sigCol24 || sigNext24 || w0_24
  sb.roll('tShift24'); sb.roll('sigCol24'); sb.op(2, null, 'CAT');
  sb.roll('sigNext24'); sb.op(2, null, 'CAT');
  sb.roll('w0_24'); sb.op(2, 'out96', 'CAT');
  if (sb.frame.length !== 1) throw new Error(`buildInPubRv32ABlob leftover: [${sb.frame.join(', ')}]`);

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([...Object.values(FN), ...Object.values(HFN), ...reservedIds, entryId, 98, 99]);
  return compactProgram(raw, {minSave: 2, maxOutlines: 180, pinnedIds, skipLoops: false}).bytecode;
}

// ========================================================================= 2. buildInPubRv32BBlob()
// Stack in:  [innerChal(5069B), w0_24(24B)]
// Stack out: [sumW0(24) || clExp(24) || eqGkr0..5(144) || eqLu(24)] (216 B = 9 EFs!)
export function buildInPubRv32BBlob({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const sb = new StackBuilder(['ic', 'w0_24']);

  // (a) sum_W0 = sum_{j=0}^{22} gamma0^{j+2} * eq(pow_vec_base(W20^{q0_idx[j]}, 10), z_r1)
  sb.pick('ic'); sb.op(1, 'g0', IC_OFF.GAMMA_0, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'zR1', ...sliceBlob(IC_OFF.Z_R1, RV32_M1_IN * 24)); // 240 B = 5 * 48 B
  sb.pick('ic'); sb.op(1, 'q0B', ...sliceBlob(IC_OFF.Q0_IDX, RV32_Q0 * 3));   // 69 B (23 x u24le)

  // Hoist MK_POW(W20, 6) -> T0..T5, PREP_EQ2(zR1) -> quads(20 items)
  sb.pushMany(['T0', 'T1', 'T2', 'T3', 'T4', 'T5'], W20, 6, FN.MK_POW, 'INVOKE');
  sb.pick('zR1');
  sb.op(1, Array.from({length: 20}, (_, k) => `qd${k}`), FN.PREP_EQ2, 'INVOKE');

  // Loop over q0B (23 x 3 B):
  //   Stack top above [T0..T5(6), qd0..19(20)]: [g0(3), gp(2), acc(1), qRem(0)]
  //   WAIT: depths of T0..T5 and qd0..19 are fixed!
  //   For FN.POW6: needs T0..T5 right below exp! Better to put qd0..19 BELOW T0..T5?
  //   Actually: T0..T5 is 6 items, qd0..19 is 20 items.
  //   FN.POW6 expects [T0..T5, exp] directly at top!
  //   FN.EVAL_EQ_POW_BASE expects [qd0..19, nPairs=5, u_base] directly at top!
  //   So compute all 23 u_j = W20^{q0[j]} FIRST (leaving T0..T5 at top, then drop T0..T5!),
  //   and THEN run the 23 EVAL_EQ_POW_BASE calls with qd0..19 directly at top!
  //   GENIUS!! Zero stack gymnastics AND drops T0..T5 before PREP_EQ2!
  // Let's undo the early PREP_EQ2 above and reorder cleanly:
  sb.dropTop(26);

  // Step a1: Compute 23 u_j = W20^{q0_idx[j]} into altstack (or as 23*9B? No, push on altstack with sentinel -1!)
  sb.pushMany(['T0', 'T1', 'T2', 'T3', 'T4', 'T5'], W20, 6, FN.MK_POW, 'INVOKE');
  sb.roll('q0B');
  // Loop 23 times on q0B (69 B, reading 3 B from front so q0[0] goes onto altstack first -> q0[22] on top!)
  // Wait: if we read from BACK (`SIZE 3 SUB SPLIT`), q0[22] goes onto altstack first, so q0[0] is on TOP of altstack!
  sb.op(7, [],
    -1, 'TOALTSTACK',
    'BEGIN',
      'SIZE', 3, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',       // alt: [..., -1, u_prev..., qRem] | [T0..T5, idx3B]
      B0, 'CAT', 'BIN2NUM',
      FN.POW6, 'INVOKE',                                     // [T0..T5, u_j]
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                  // alt: [..., u_j] | [T0..T5, qRem]
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', '2DROP',                       // drops qRem + T0..T5!
  );
  // Now altstack top->bot is: [u_0, u_1, ..., u_22, -1]!

  // Step a2: PREP_EQ2(zR1) -> qd0..qd19 directly on top!
  sb.pick('zR1');
  sb.op(1, Array.from({length: 20}, (_, k) => `qd${k}`), FN.PREP_EQ2, 'INVOKE');
  // Hoist g0, gp = g0^2, sumW0 = 0 BELOW? No, keep [g0, gp, sumW0] on altstack? No, altstack has u_0..u_22!
  // Keep [g0, gp, sumW0] right BELOW qd0..qd19? Even simpler:
  // Compute 23 eq_j = EVAL_EQ_POW_BASE(qd0..19, 5, u_j) in a loop pushing eq_j into a second buffer?
  // NO! Even simpler: keep `u_0..u_22` on altstack, and inside the loop pull `u_j` from altstack,
  // run `5, u_j, EVAL_EQ_POW_BASE` -> produces `eq_j` on top of `qd0..19`!
  // Wait: where do we accumulate `sumW0 += gp * eq_j`?
  // Put `sumW0` and `gp` and `g0` right BELOW `qd0..19`? Picking them at depth 20, 21, 22 is literally 2 bytes!
  // Let's trace! Put `g0` (depth 22), `gp = g0^2` (depth 21), `sumW0 = 0` (depth 20), THEN `qd0..19` (depths 0..19)!
  sb.dropTop(20); // reorder so g0, gp, sumW0 are below qd0..19!
  sb.pick('g0');
  sb.pick('g0'); sb.op(1, 'gp', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.push('sumW0', 0);
  sb.pick('zR1');
  sb.op(1, Array.from({length: 20}, (_, k) => `qd${k}`), FN.PREP_EQ2, 'INVOKE');
  // Stack: [..., g0(22), gp(21), sumW0(20), qd0..qd19(19..0)] | alt: [u_0..u_22, -1]
  sb.op(23, ['sumW0'],
    'BEGIN',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF',
        'DROP', 1,
      'ELSE',
        5, 'SWAP', FN.EVAL_EQ_POW_BASE, 'INVOKE',            // [..., g0(23), gp(22), sumW0(21), qd0..19(20..1), eq_j(0)]
        22, 'PICK', HFN.MULE_RAW, 'INVOKE',                  // gp * eq_j
        21, 'ROLL', 'ADD', FN.CANON17, 'INVOKE',             // sumW0' = canon(sumW0 + gp*eq_j)
        // Update gp = gp * g0, and restore [g0, gp', sumW0', qd0..19]!
        // Wait: rolling 21 items back is ugly — instead just keep `eq_0..eq_22` on stack (23 items) OR
        // accumulate backwards! Wait: we want sum_{j=0..22} g0^{j+2} * eq_j = g0^2 * Horner(eq_0..eq_22, g0)!
        // OH!! STOP EVERYTHING!!
        // Look at that:
        // If we pop u_22 FIRST (read q0B from FRONT, not back!), then u_22 is on TOP of altstack!
        // Compute eq_22, eq_21, ..., eq_0, pushing each onto stack? No, EVAL_EQ_POW_BASE needs qd0..19 on top!
        // If we keep `acc` at depth 20, wait: rolling depth 21 down to depth 20 costs ONLY `21 ROLL`? No, CashVM has no "insert at depth 20"!
        // AHA! To keep `qd0..19` on top cleanly:
        // Push `eq_0..eq_22`? No, put `qd0..19` on top, pull `u_j` from altstack, compute `eq_j`, and
        // pack `eq_j` into a 24B-or-51B byte blob? No — just push `u_0..u_22` as a 23*9B = 207B blob in Step a1,
        // and put `[g0, gp, sumW0]` on ALTSTACK!!
        // WHOA!! GENIUS!!
        // Look how clean putting `[g0, gp, sumW0]` on ALTSTACK is:
        //   Main stack: [uBlob(20), qd0..19(19..0)]!
        //   Altstack (top->bot): [sumW0, gp, g0] (ONLY 3 items!)
        //   Each iter:
        //     20 ROLL -> uBlob on top -> 9 SPLIT -> u_j, uRem -> wait, 20 ROLL moves uBlob to top, how to put uRem back?
        //     Put uBlob on ALTSTACK too! Altstack (top->bot): [uBlob, sumW0, gp, g0] (4 items!)
        //     Main stack: ONLY [qd0..19]!!
        //     Each iter:
        //       FROMALTSTACK -> uBlob -> 9 SPLIT -> uRem -> TOALTSTACK (uRem back on alt!) -> u_j on stack!
        //       5 SWAP EVAL_EQ_POW_BASE -> eq_j on stack!
        //       FROMALTSTACK (uRem) -> FROMALTSTACK (sumW0) -> FROMALTSTACK (gp) -> FROMALTSTACK (g0)
        //       Wait: 4 FROMALTSTACKs is tiny (4 bytes, 400 ops)!
        0,
      'ENDIF',
    'UNTIL',
  );
  // Let's discard that scratch draft and write the ultra-clean uBlob-on-altstack version!
  sb.ops.length = 0;
  sb.frame = ['ic', 'w0_24'];

  // Step a1: Compute 23 x 9B `uBlob` (207 B) where u_j = W20^{q0_idx[j]} (9 B little-endian VM num via 9 NUM2BIN!)
  sb.pick('ic'); sb.op(1, 'g0', IC_OFF.GAMMA_0, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'zR1', ...sliceBlob(IC_OFF.Z_R1, RV32_M1_IN * 24)); // 240 B
  sb.pick('ic'); sb.op(1, 'q0B', ...sliceBlob(IC_OFF.Q0_IDX, RV32_Q0 * 3));   // 69 B
  sb.pushMany(['T0', 'T1', 'T2', 'T3', 'T4', 'T5'], W20, 6, FN.MK_POW, 'INVOKE');
  sb.roll('q0B');
  sb.op(7, 'uBlob',
    new Uint8Array(0), 'TOALTSTACK',                          // alt: [uBlob=""]
    'BEGIN',
      3, 'SPLIT', 'TOALTSTACK',                               // alt: [uBlob, qRem] | [T0..T5, idx3B]
      B0, 'CAT', 'BIN2NUM',
      FN.POW6, 'INVOKE',                                      // [T0..T5, u_j]
      9, 'NUM2BIN', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK', // alt: [uBlob||u_j] | [T0..T5, qRem]
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', '2DROP', 'FROMALTSTACK',        // returns uBlob (207 B)
  );

  // Step a2: PREP_EQ2(zR1) -> qd0..19 on main stack; [g0, gp=g0^2, sumW0=0, uBlob] on altstack!
  sb.pick('g0');
  sb.pick('g0'); sb.op(1, 'gp', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.push('sumW0', 0);
  sb.roll('uBlob');
  sb.op(4, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK'); // alt (top->bot): [g0, gp, sumW0, uBlob]? WAIT!
  // Trace TOALTSTACK order:
  //   Stack before: [g0(3), gp(2), sumW0(1), uBlob(0)]
  //   1st TOALTSTACK pushes uBlob
  //   2nd pushes sumW0
  //   3rd pushes gp
  //   4th pushes g0 -> alt (top->bot) is [g0, gp, sumW0, uBlob]!
  // Let's push in order [g0, gp, sumW0, uBlob] -> 4x TOALTSTACK? No, we want uBlob on TOP of alt!
  // So stack before 4x TOALTSTACK should be [uBlob(3), sumW0(2), gp(1), g0(0)]?
  // No: LIFO! Last pushed to alt is on TOP of alt!
  // So push g0 FIRST, then gp, then sumW0, then uBlob LAST -> alt (top->bot): [uBlob, sumW0, gp, g0]!
  // Let's undo the last op and push in exact order:
  sb.ops.splice(sb.ops.length - 4, 4);
  sb.frame.push('g0_', 'gp', 'sumW0', 'uBlob');
  sb.roll('g0_'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('gp'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('sumW0'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('uBlob'); sb.op(1, [], 'TOALTSTACK'); // alt (top->bot): [uBlob, sumW0, gp, g0]!

  sb.pick('zR1');
  sb.op(1, 'sumW0',
    FN.PREP_EQ2, 'INVOKE',                                    // main: [qd0..qd19]
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'SWAP', 'BIN2NUM',          // [qd0..19, uRem, u_j]
      'SWAP', 'TOALTSTACK',                                   // alt: [uRem, sumW0, gp, g0] | [qd0..19, u_j]
      5, 'SWAP', FN.EVAL_EQ_POW_BASE, 'INVOKE',               // [qd0..19, eq_j]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [qd0..19, eq_j(4), uRem(3), sumW0(2), gp(1), g0(0)]
      4, 'ROLL', 2, 'PICK', HFN.MULE_RAW, 'INVOKE',           // [..., uRem(4), sumW0(3), gp(2), g0(1), eq_j*gp(0)]
      3, 'ROLL', 'ADD', FN.CANON17, 'INVOKE',                 // [..., uRem(3), gp(2), g0(1), sumW0'(0)]
      'SWAP', 'DUP', 'TOALTSTACK',                            // alt: [g0] | [..., uRem(3), gp(2), sumW0'(1), g0(0)]
      'ROT', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',              // alt: [gp', g0] | [..., uRem(1), sumW0'(0)]
      'TOALTSTACK',                                           // alt: [sumW0', gp', g0] | [..., uRem(0)]
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',      // alt: [uRem, sumW0', gp', g0] | [..., done]
    'UNTIL',
    // Clean up 20 quads + pop [uRem, sumW0, gp, g0]
    ...Array.from({length: 10}, () => '2DROP'),
    'FROMALTSTACK', 'DROP',                                   // drop empty uRem
    'FROMALTSTACK',                                           // sumW0 on stack!
    'FROMALTSTACK', 'DROP',                                   // drop gp
    'FROMALTSTACK', 'DROP',                                   // drop g0
  );

  // (b) wOod = g0 * HFN.EVAL_EQ_POW_EF(ood_z1(24B), zR1(240B))
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(IC_OFF.OOD_Z1, 24));
  sb.roll('zR1');
  sb.op(2, null, HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17);
  sb.roll('g0'); sb.op(2, 'wOod', FN.MULE_PK, 'INVOKE');

  // (c) fFin = FN.EVAL_FINAL_MLE(a_final_in(768B), alphas_fin(120B))
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(IC_OFF.A_FINAL, 768));
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(IC_OFF.ALPHAS_FIN, 120));
  sb.op(2, 'fFin', FN.EVAL_FINAL_MLE, 'INVOKE', ...pk17);

  // (d) clExp24 = fFin * (w0 + wOod + sumW0), sumW0_24 = PK17_TO_24(sumW0)
  sb.pick('sumW0'); sb.op(1, 'sumW0_24', HFN.PK17_TO_24, 'INVOKE');
  sb.roll('w0_24'); sb.op(1, null, ...pk24To17);
  sb.roll('wOod'); sb.op(2, null, 'ADD');
  sb.roll('sumW0'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('fFin'); sb.op(2, 'clExp24', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');

  // (e) eq_gkr[0..5] (6 layers) + eq_lu from gkr_r[49] (1,176 B) and r_zc (216 B)
  sb.pick('ic'); sb.op(1, 'gkrR', ...sliceBlob(IC_OFF.GKR_R, 49 * 24));
  sb.roll('ic'); sb.op(1, 'rzcB', ...sliceBlob(IC_OFF.R_ZC, 216));

  sb.roll('sumW0_24'); sb.roll('clExp24'); sb.op(2, 'out', 'CAT');
  for (const lay of GKR_LAYERS) {
    sb.pick('gkrR'); sb.op(1, null, ...sliceBlob(lay.rPrevOff * 24, lay.len * 24));
    sb.pick('gkrR'); sb.op(1, null, ...sliceBlob(lay.rScOff * 24, lay.len * 24));
    sb.op(2, null, FN.EVAL_EQ, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
    sb.roll('out'); sb.op(2, 'out', 'SWAP', 'CAT');
  }
  sb.roll('gkrR'); sb.op(1, null, ...sliceBlob(GKR_R_ROW_LU_OFF * 24, 9 * 24));
  sb.roll('rzcB');
  sb.op(2, null, FN.EVAL_EQ, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  sb.roll('out'); sb.op(2, 'out', 'SWAP', 'CAT');

  if (sb.frame.length !== 1) throw new Error(`buildInPubRv32BBlob leftover: [${sb.frame.join(', ')}]`);

  const raw = asm(asm(...sb.finish()), entryId, 'DEFINE');
  if (!compact) return raw;
  const pinnedIds = new Set([...Object.values(FN), ...Object.values(HFN), ...reservedIds, entryId, 98, 99]);
  return compactProgram(raw, {minSave: 2, maxOutlines: 180, pinnedIds, skipLoops: true}).bytecode;
}

// ========================================================================= 3. buildPubRowDeriveBlob()
// Stack in:  [r_zc(216B), gamma_lu(24B), pub_elf(144B), pub_stmt(180B)]
//   pub_stmt(180B) = prog_hash_gl16[40] || pc_init[4] || exit_code[4] || n_pub_in[1] || n_pub_out[1] || rsv[2] || pub_in[32] || pub_out[64] || ctx[32]
// Stack out: [pub_row(264B)] (exact 11-EF PubRowEval blob!)
export function buildPubRowDeriveBlob({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  // Only need EXPAND_EQ3 (not EQ4)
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
    defs.push(asm(asm(...sb.finish()), IFN.EXPAND_EQ3, 'DEFINE'));
  }

  const sb = new StackBuilder(['rzc', 'gam', 'pElf', 'pIo']);

  // 1. Unpack r_zc[0..8], compute eq3[0..7] from r0..r2, and base scalars for rows 0..7, 32..39, isGe32Exec, eqLastExec
  sb.roll('rzc'); sb.op(1, ['r0', 'r1', 'r2', 'r3', 'r4', 'r5', 'r6', 'r7', 'r8'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('r0'); sb.pick('r1'); sb.pick('r2');
  sb.op(3, Array.from({length: 8}, (_, k) => `eq${k}`), IFN.EXPAND_EQ3, 'INVOKE');

  // isExec = 1 - r8*r7*r6
  sb.pick('r8'); sb.pick('r7'); sb.op(2, 'r87', FN.MULE_PK, 'INVOKE');
  sb.pick('r87'); sb.pick('r6'); sb.op(2, null, FN.MULE_PK, 'INVOKE', HFN.ONE_M_PK, 'INVOKE');
  sb.renameTop(1, ['ie']);
  // eqLastExec = r87 * (1 - r6) * prod_{b=0..5} r_b
  sb.roll('r87'); sb.pick('r6'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, 'eqLE', FN.MULE_PK, 'INVOKE');
  for (let b = 0; b < 6; b++) { sb.pick(`r${b}`); sb.roll('eqLE'); sb.op(2, 'eqLE', FN.MULE_PK, 'INVOKE'); }
  // p678 = (1 - r8)*(1 - r7)*(1 - r6)
  sb.roll('r8'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  sb.roll('r7'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('r6'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, 'p678', FN.MULE_PK, 'INVOKE');
  // isLo32 = p678 * (1 - r5); isGe32Exec = ie - isLo32
  sb.pick('r5'); sb.op(1, 'om5', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('p678'); sb.pick('om5'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('ie'); sb.op(2, 'isG32', 'SWAP', HFN.SUB_PK, 'INVOKE');
  // baseHi = p678 * (1 - r3) * (1 - r4); sIn = baseHi * (1 - r5); sOut = baseHi * r5
  sb.roll('p678');
  sb.roll('r3'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('r4'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, 'bHi', FN.MULE_PK, 'INVOKE');
  sb.pick('bHi'); sb.roll('om5'); sb.op(2, 'sIn', FN.MULE_PK, 'INVOKE');
  sb.roll('bHi'); sb.roll('r5'); sb.op(2, 'sOut', FN.MULE_PK, 'INVOKE');
  sb.drop('r0'); sb.drop('r1'); sb.drop('r2');

  // 2. Algebraic is_extra_ram and is_ram_step from pub_elf[6] (144 B):
  //    pub_elf = [0:romAct, 1:romFp, 2:isElfInit, 3:elfInitAddr, 4:ramInitVal, 5:eqLastElfInit]
  //    prefix120 = pub_elf[0..120] (first 5 EFs untouched!)
  sb.roll('pElf'); sb.op(1, ['elfPref120', 'eqLastElfB'], 120, 'SPLIT');
  sb.pick('elfPref120'); sb.op(1, 'isElfI', 48, HFN.GET_PK17, 'INVOKE');
  sb.roll('eqLastElfB'); sb.op(1, 'eqLastElf', ...pk24To17);
  sb.roll('isG32'); sb.roll('isElfI'); sb.op(2, 'isExtra', HFN.SUB_PK, 'INVOKE');
  sb.pick('isExtra'); sb.roll('eqLastElf'); sb.op(2, null, 'ADD');
  sb.roll('eqLE'); sb.op(2, 'isStep', 'SUB', FN.P_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');

  // 3. Parse pub_io_blob and evaluate pub_in_active, pub_in_fp, pub_out_active, pub_out_fp!
  sb.roll('gam'); sb.op(1, 'g1', ...pk24To17);
  sb.pick('g1'); sb.op(1, 'g2', 'DUP', FN.MULE_PK, 'INVOKE');
  // Stack eq0..eq7 into a 192 B (8 x 24 B) blob or keep on stack?
  // Wait: putting eq0..eq7 right below a clean loop as an 8 x 24 B blob `eqB` makes indexing `i*24` trivial!
  sb.roll('eq0'); sb.op(1, 'eqB', HFN.PK17_TO_24, 'INVOKE');
  for (let k = 1; k < 8; k++) {
    sb.roll(`eq${k}`); sb.op(1, null, HFN.PK17_TO_24, 'INVOKE');
    sb.roll('eqB'); sb.op(2, 'eqB', 'SWAP', 'CAT');
  }

  // Parse canonical PubStmtBytes (180 B):
  //   [48]: nIn(1B), [49]: nOut(1B), [50..52]: rsv(2B), [52..84]: pubIn32(32B), [84..148]: pubOut64(64B)
  sb.roll('pIo');
  sb.op(1, ['nIn', 'nOut', 'inBlob', 'outBlob'],
    48, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',         // [nIn, rest]
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',         // [nIn, nOut, rest]
    2, 'SPLIT', 'NIP',                                        // skip rsv[2]
    32, 'SPLIT',                                              // [nIn, nOut, pubIn32, rest]
    64, 'SPLIT', 'DROP',                                      // [nIn, nOut, pubIn32, pubOut64]
    'SWAP', 3, 'PICK', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',       // inBlob = pubIn32[0..4*nIn]
    'SWAP', 2, 'PICK', 3, 'LSHIFTNUM', 'SPLIT', 'DROP',       // outBlob = pubOut64[0..8*nOut]
  );
  sb.drop('nIn'); sb.drop('nOut');

  // Evaluate pub_in_active & pub_in_fp (nIn in 0..8)
  sb.pick('eqB'); sb.pick('g1'); sb.pick('g2'); sb.roll('inBlob');
  // [eqB(3), g1(2), g2(1), inBlob(0)] -> [actSum, fpSum]
  sb.op(4, ['inAct', 'inFp'],
    0, 0, 0, 3, 'ROLL',                                       // [eqB(6), g1(5), g2(4), actS=0(3), fpS=0(2), idx=0(1), blob(0)]
    'SIZE', 'IF',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',                             // alt: [rem] | [eqB(6), g1(5), g2(4), actS(3), fpS(2), idx(1), val4B(0)]
        B0, 'CAT', 'BIN2NUM',                                 // val
        4, 'PICK', 'MUL',                                     // val * g2 (< P^2)
        'OVER', 6, 'PICK', 'MUL', 'ADD',                      // idx * g1 + val * g2
        Number(TAG_PUB_IN), 'ADD', FN.CANON17, 'INVOKE',      // fp_i
        6, 'PICK', 2, 'PICK', 24, 'MUL', HFN.GET_PK17, 'INVOKE', // w_i = eq3[idx]
        'DUP', 5, 'ROLL', 'ADD', 'TOALTSTACK',                // actS' -> alt
        HFN.MULE_RAW, 'INVOKE', 2, 'ROLL', 'ADD',             // fpS'
        'FROMALTSTACK', 'SWAP',                               // [..., actS'(2), fpS'(1), idx(0)]
        'ROT', '1ADD', 'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
    'ENDIF',
    'DROP', 'DROP', 'TOALTSTACK', 'TOALTSTACK', '2DROP', 'DROP',
    'FROMALTSTACK', FN.CANON17, 'INVOKE', 'FROMALTSTACK', FN.CANON17, 'INVOKE',
  );
  sb.roll('inAct'); sb.pick('sIn'); sb.op(2, 'pubInA', FN.MULE_PK, 'INVOKE');
  sb.roll('inFp'); sb.roll('sIn'); sb.op(2, 'pubInFp', FN.MULE_PK, 'INVOKE');

  // Evaluate pub_out_active & pub_out_fp (nOut in 0..8)
  sb.roll('eqB'); sb.roll('g1'); sb.roll('g2'); sb.roll('outBlob');
  sb.op(4, ['outAct', 'outFp'],
    0, 0, 0, 3, 'ROLL',                                       // [eqB(6), g1(5), g2(4), actS=0(3), fpS=0(2), k=0(1), blob(0)]
    'SIZE', 'IF',
      'BEGIN',
        8, 'SPLIT', 'TOALTSTACK',                             // alt: [rem] | [..., k(1), pair8B(0)]
        4, 'SPLIT', B0, 'CAT', 'BIN2NUM',                     // [..., k(2), idx4B(1), val(0)]
        5, 'PICK', 'MUL',                                     // val * g2
        'SWAP', B0, 'CAT', 'BIN2NUM', 6, 'PICK', 'MUL', 'ADD', // idx * g1 + val * g2
        Number(TAG_PUB_OUT), 'ADD', FN.CANON17, 'INVOKE',     // fp_k
        6, 'PICK', 2, 'PICK', 24, 'MUL', HFN.GET_PK17, 'INVOKE', // w_k = eq3[k]
        'DUP', 5, 'ROLL', 'ADD', 'TOALTSTACK',                // actS' -> alt
        HFN.MULE_RAW, 'INVOKE', 2, 'ROLL', 'ADD',             // fpS'
        'FROMALTSTACK', 'SWAP',
        'ROT', '1ADD', 'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
    'ENDIF',
    'DROP', 'DROP', 'TOALTSTACK', 'TOALTSTACK', '2DROP', 'DROP',
    'FROMALTSTACK', FN.CANON17, 'INVOKE', 'FROMALTSTACK', FN.CANON17, 'INVOKE',
  );
  sb.roll('outAct'); sb.pick('sOut'); sb.op(2, 'pubOutA', FN.MULE_PK, 'INVOKE');
  sb.roll('outFp'); sb.roll('sOut'); sb.op(2, 'pubOutFp', FN.MULE_PK, 'INVOKE');

  // 4. Concatenate 11-EF PubRowEval (264 B):
  //    elfPref120(5 EFs) || isExtra || isStep || pubInA || pubInFp || pubOutA || pubOutFp
  sb.roll('elfPref120');
  for (const nm of ['isExtra', 'isStep', 'pubInA', 'pubInFp', 'pubOutA', 'pubOutFp']) {
    sb.roll(nm); sb.op(2, null, HFN.PK17_TO_24, 'INVOKE', 'CAT');
  }
  sb.renameTop(1, ['pubRow264']);
  if (sb.frame.length !== 1) throw new Error(`buildPubRowDeriveBlob leftover: [${sb.frame.join(', ')}]`);

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([...Object.values(FN), ...Object.values(HFN), ...reservedIds, entryId, 98, 99]);
  return compactProgram(raw, {minSave: 2, maxOutlines: 180, pinnedIds, skipLoops: true}).bytecode;
}
