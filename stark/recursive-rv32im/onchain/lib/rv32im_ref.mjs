// Exact Pure-JS Reference Mirror of `rv32im/prover/src/rv32im_air.rs` + `inner_whir.rs` + `REC3-RV32IM-v1` INPUB.
// 100% bit-exact parity with Rust `eval_row_coords`, `eval_rv32im_air` (146 constraints),
// `eval_row_groups_ef` (16 groups of 4 = 64 LogUp fractions), `eval_rv32im_leaf_combined`,
// and `eval_w0_rv32im` (M0_in=16, LOG_ROWS=9, N_COLS=64, NEXT_COLS=[0,1,60,61], DEG_ZC=8).
import {
  P, INV_2, fAdd, fSub, fMul, fPow, twoAdicGen,
  efZero, efOne, efFromBase, efAdd, efSub, efNeg, efScale, efMul, efSq,
  evalEqJS, buildEqTableJS, evalShiftTJS, hornerEF, powVecEF, powVecBase, evalFinalMleJS,
  readEF, readU24le, readU32le,
} from './js_ref.mjs';

export const RV32_LOG_ROWS = 9;
export const RV32_N_ROWS = 1 << RV32_LOG_ROWS; // 512
export const RV32_N_BLIND = RV32_N_ROWS / 8;   // 64
export const RV32_N_EXEC = RV32_N_ROWS - RV32_N_BLIND; // 448
export const RV32_LOG_COLS = 6;
export const RV32_N_COLS = 64;
export const RV32_N_NEXT = 4;
export const RV32_NEXT_COLS = [0, 1, 60, 61];
export const RV32_LOG_GROUPS = 4;
export const RV32_N_GROUPS = 16;
export const RV32_DEG_ZC = 8;

// Inner 2-round 3-ary DM-GL16 WHIR params (REC3-RV32IM-v1 SPEC)
export const RV32_M0_IN = 16; // 1 + 9 + 6
export const RV32_LB_IN = 10;
export const RV32_K0_IN = 6;
export const RV32_K1_IN = 5;
export const RV32_M1_IN = RV32_M0_IN - RV32_K0_IN; // 10
export const RV32_M_FIN_IN = RV32_M1_IN - RV32_K1_IN; // 5 (32 EFs = 768 B)
export const RV32_TREE0_H = 20;
export const RV32_TREE1_H = 20;
export const RV32_Q0 = 23;
export const RV32_Q1 = 16;
export const W20_IN = twoAdicGen(RV32_TREE0_H);

export const INV_4 = 0xBFFF_FFFF_4000_0001n;
export const INV_16 = 0xEFFF_FFFF_1000_0001n;
export const POW2_32 = 1n << 32n;
export const POW2_31 = 1n << 31n;

// GKR-LogUp Bus Tags
export const TAG_ROM = 1n;
export const TAG_REG = 2n;
export const TAG_RAM = 3n;
export const TAG_PUB_IN = 4n;
export const TAG_PUB_OUT = 5n;
export const TAG_U8 = 6n;
export const TAG_XOR4 = 7n;
export const TAG_SHAMT = 8n;
export const TAG_BLIND = 9n;

// Column indices (0..63)
export const C_PC = 0;
export const C_HALTED = 1;
export const C_F_ARITH = 2;
export const C_F_CTRL = 3;
export const C_F_BIT = 4;
export const C_F_SHIFT = 5;
export const C_F_MUL = 6;
export const C_F_DIV = 7;
export const C_F_MEM = 8;
export const C_S0 = 9;
export const C_S1 = 10;
export const C_S2 = 11;
export const C_USE_IMM = 12;
export const C_RD = 13;
export const C_RS1 = 14;
export const C_RS2 = 15;
export const C_IMM = 16;
export const C_RS1_VAL = 17;
export const C_RD_NZ = 18;
export const C_OLD_RD = 19;
export const C_NEW_RD = 20;
export const C_TS1 = 21;
export const C_TS2 = 22;
export const C_TSD = 23;
export const C_DT1_HI = 24;
export const C_DT2_HI = 25;
export const C_DTD_HI = 26;
export const C_A0 = 27;
export const C_B0 = 31;
export const C_R0 = 35;
export const C_X0 = 39;
export const C_U0 = 43;
export const C_V0 = 47;
export const C_W0 = 51;
export const C_RAM_STEP_HI = 55;
export const C_M_U8 = 56;
export const C_M_XOR4 = 57;
export const C_M_SHAMT = 58;
export const C_M_ROM = 59;
export const C_RAM_ACTIVE = 60;
export const C_RAM_ADDR = 61;
export const C_FIN_VAL = 62;
export const C_FIN_TS = 63;

// Canonical byte offsets inside INNER_CHAL_RV32 (5,069 B, per SPEC.md Section 2)
export const IC_OFF = {
  RT0_IN: 0,           // 40 B (5 F)
  RT1_IN: 40,          // 40 B (5 F)
  A_FINAL: 80,         // 768 B (32 EF)
  Z_FULL: 848,         // 384 B (16 EF: alphas0[6] || alphas1[5] || alphas_fin[5])
  ALPHAS0: 848,        // 144 B (6 EF)
  Z_R1: 992,           // 240 B (10 EF: alphas1[5] || alphas_fin[5])
  ALPHAS1: 992,        // 120 B (5 EF)
  ALPHAS_FIN: 1112,    // 120 B (5 EF)
  OOD_Z1: 1232,        // 24 B
  OOD_Y1: 1256,        // 24 B
  GAMMA_0: 1280,       // 24 B
  SUM_S0: 1304,        // 24 B
  GKR_R: 1328,         // 1,176 B (49 EF)
  GAMMA_LU: 2504,      // 24 B
  BETA_LU: 2528,       // 24 B
  ALPHA_AIR: 2552,     // 24 B
  LAMBDA_LU: 2576,     // 24 B
  KAPPA: 2600,         // 24 B
  RHO_ZC: 2624,        // 24 B
  BETA_SH: 2648,       // 24 B
  RHO_SH: 2672,        // 24 B
  GAMMA_COL: 2696,     // 24 B
  ETA: 2720,           // 24 B
  R_ZC: 2744,          // 216 B (9 EF)
  R_SH: 2960,          // 216 B (9 EF)
  COL_EVAL: 3176,      // 1,536 B (64 EF)
  NEXT_EVAL: 4712,     // 96 B (4 EF)
  PUB_ELF: 4808,       // 144 B (6 EF: rom_act, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init)
  Q0_IDX: 4952,        // 69 B (23 x u24le)
  Q1_IDX: 5021,        // 48 B (16 x u24le)
};

// 4-ary GKR challenge layout inside gkr_r[49] (EXACT mirror of gkr4_logup.rs):
//   Concatenation r_0[1] || r_1[3] || r_2[5] || r_3[7] || r_4[9] || r_5[11] || r_6[13]:
//     - Layer k (k = 0..6) occupies gkr_r[k*k .. (k+1)*(k+1)] (len 2k + 1).
//     - For k = 1..6: r_prev = gkr_r[(k-1)^2 .. k^2], r_sc_k = gkr_r[k^2 + 2 .. (k+1)^2],
//       eq_gkr[k-1] = eval_eq(r_prev, r_sc_k).
//     - At Layer 6: r_leaf = gkr_r[36..49]: r_group = gkr_r[36..40] (4 EFs), r_row_lu = gkr_r[40..49] (9 EFs).
export const GKR_LAYERS = [
  {k: 1, rPrevOff: 0,  rScOff: 3,  len: 1},
  {k: 2, rPrevOff: 1,  rScOff: 6,  len: 3},
  {k: 3, rPrevOff: 4,  rScOff: 11, len: 5},
  {k: 4, rPrevOff: 9,  rScOff: 18, len: 7},
  {k: 5, rPrevOff: 16, rScOff: 27, len: 9},
  {k: 6, rPrevOff: 25, rScOff: 38, len: 11},
];
export const GKR_R_GROUP_OFF = 36;  // 4 EFs = 96 B inside gkr_r
export const GKR_R_ROW_LU_OFF = 40; // 9 EFs = 216 B inside gkr_r

// ========================================================================= Row Coordinates

export function evalRowCoordsJS(x) {
  const l = x.length;
  if (l < 9) throw new Error('evalRowCoordsJS requires l >= 9');
  const one = efOne();

  let rowVal = efZero();
  for (let b = 0; b < l; b++) rowVal = efAdd(rowVal, efScale(x[b], 1n << BigInt(b)));

  let eqZero = one;
  for (let b = 0; b < l; b++) eqZero = efMul(eqZero, efSub(one, x[b]));

  const isBlind = efMul(efMul(x[l - 1], x[l - 2]), x[l - 3]);
  const isExec = efSub(one, isBlind);
  const isBlindGkr = efMul(isBlind, efSub(one, x[l - 4]));

  let eqLastExec = efMul(efMul(x[l - 1], x[l - 2]), efSub(one, x[l - 3]));
  for (let b = 0; b < l - 3; b++) eqLastExec = efMul(eqLastExec, x[b]);
  const isExecTrans = efSub(isExec, eqLastExec);

  let isLo32 = one;
  for (let b = 5; b < l; b++) isLo32 = efMul(isLo32, efSub(one, x[b]));
  const isGe32Exec = efSub(isExec, isLo32);

  let isLo256 = one;
  for (let b = 8; b < l; b++) isLo256 = efMul(isLo256, efSub(one, x[b]));

  let b4Val = efZero();
  let a4Val = efZero();
  let xor4Val = efZero();
  for (let b = 0; b < 4; b++) {
    const w = 1n << BigInt(b);
    const xb = x[b];
    const xa = x[b + 4];
    b4Val = efAdd(b4Val, efScale(xb, w));
    a4Val = efAdd(a4Val, efScale(xa, w));
    const xab = efSub(efAdd(xa, xb), efScale(efMul(xa, xb), 2n));
    xor4Val = efAdd(xor4Val, efScale(xab, w));
  }

  let pow2ShVal = one;
  for (let b = 0; b < 5; b++) {
    const mult = 1n << (1n << BigInt(b));
    const factor = efAdd(efSub(one, x[b]), efScale(x[b], mult));
    pow2ShVal = efMul(pow2ShVal, factor);
  }

  return {
    logRows: l,
    x0: x[0],
    rowVal,
    eqZero,
    eqLastExec,
    isExec,
    isExecTrans,
    isLo32,
    isGe32Exec,
    isLo256,
    isBlindGkr,
    a4Val,
    b4Val,
    xor4Val,
    pow2ShVal,
  };
}

// ========================================================================= Fingerprint Helpers

export const fp2 = (tag, a, g) => efAdd(efFromBase(tag), efMul(g, a));
export const fp3 = (tag, a, b, g, g2) => efAdd(efAdd(efFromBase(tag), efMul(g, a)), efMul(g2, b));
export const fp4 = (tag, a, b, c, g, g2, g3) =>
  efAdd(efAdd(efAdd(efFromBase(tag), efMul(g, a)), efMul(g2, b)), efMul(g3, c));
export const fp7 = (tag, a, b, c, d, e, f, gp) =>
  efAdd(
    efAdd(
      efAdd(
        efAdd(
          efAdd(
            efAdd(efFromBase(tag), efMul(gp[1], a)),
            efMul(gp[2], b),
          ),
          efMul(gp[3], c),
        ),
        efMul(gp[4], d),
      ),
      efMul(gp[5], e),
    ),
    efMul(gp[6], f),
  );

// ========================================================================= PubRow Derivation

/**
 * Derive full 11-field `PubRowEval` from `pubElf[6]` + public I/O (`pubInputs`, `pubOutputs`) + `rZc`, `gammaLu`.
 * Exact algebraic derivation:
 *   is_extra_ram = rc.isGe32Exec - pubElf.is_elf_init
 *   is_ram_step  = is_extra_ram + pubElf.eq_last_elf_init - rc.eqLastExec
 */
export function derivePubRowJS(rc, rZc, pubElf, pubInputs, pubOutputs, gammaLu) {
  const eq = buildEqTableJS(rZc);
  const g1 = gammaLu;
  const g2 = efSq(gammaLu);

  let pubInActive = efZero();
  let pubInFp = efZero();
  for (let i = 0; i < pubInputs.length; i++) {
    const w = eq[i];
    pubInActive = efAdd(pubInActive, w);
    const fp = fp3(TAG_PUB_IN, efFromBase(BigInt(i)), efFromBase(BigInt(pubInputs[i] >>> 0)), g1, g2);
    pubInFp = efAdd(pubInFp, efMul(w, fp));
  }

  let pubOutActive = efZero();
  let pubOutFp = efZero();
  for (let k = 0; k < pubOutputs.length; k++) {
    const [idx, val] = pubOutputs[k];
    const w = eq[32 + k];
    pubOutActive = efAdd(pubOutActive, w);
    const fp = fp3(TAG_PUB_OUT, efFromBase(BigInt(idx >>> 0)), efFromBase(BigInt(val >>> 0)), g1, g2);
    pubOutFp = efAdd(pubOutFp, efMul(w, fp));
  }

  const isExtraRam = efSub(rc.isGe32Exec, pubElf.isElfInit);
  const isRamStep = efSub(efAdd(isExtraRam, pubElf.eqLastElfInit), rc.eqLastExec);

  return {
    romActive: pubElf.romActive,
    romFp: pubElf.romFp,
    isElfInit: pubElf.isElfInit,
    elfInitAddr: pubElf.elfInitAddr,
    ramInitVal: pubElf.ramInitVal,
    isExtraRam,
    isRamStep,
    pubInActive,
    pubInFp,
    pubOutActive,
    pubOutFp,
  };
}

// ========================================================================= 146-Constraint RV32IM AIR Evaluator

function recon4(col, off) {
  return efAdd(
    efAdd(
      efAdd(col[off], efScale(col[off + 1], 256n)),
      efScale(col[off + 2], 65536n),
    ),
    efScale(col[off + 3], 16777216n),
  );
}

const boolChk = (v) => efMul(v, efSub(v, efOne()));

/**
 * Evaluate ALL 146 RV32IM AIR constraints batched via Horner with `alphaAir`:
 *   acc = c[0] + alpha*c[1] + ... + alpha^145 * c[145]
 * Exact mirror of `rv32im_air.rs::eval_rv32im_air` (lines 793–1241).
 */
export function evalRv32imAirJS(rc, col, next, pr, pcInit, exitCode, alphaAir, {returnVec = false} = {}) {
  const one = efOne();
  const two = efFromBase(2n);
  const four = efFromBase(4n);
  const pow2_32 = efFromBase(POW2_32);
  const pow2_31 = efFromBase(POW2_31);

  const pc = col[C_PC];
  const halted = col[C_HALTED];
  const fArith = col[C_F_ARITH];
  const fCtrl = col[C_F_CTRL];
  const fBit = col[C_F_BIT];
  const fShift = col[C_F_SHIFT];
  const fMul_ = col[C_F_MUL];
  const fDiv = col[C_F_DIV];
  const fMem = col[C_F_MEM];
  const sumF7 = efAdd(efAdd(efAdd(efAdd(efAdd(efAdd(fArith, fCtrl), fBit), fShift), fMul_), fDiv), fMem);
  const fSys = efSub(efSub(one, halted), sumF7);

  const s0 = col[C_S0];
  const s1 = col[C_S1];
  const s2 = col[C_S2];
  const ns0 = efSub(one, s0);
  const ns1 = efSub(one, s1);
  const ns2 = efSub(one, s2);

  const sub00 = efMul(ns0, ns1);
  const sub01 = efMul(s0, ns1);
  const sub10 = efMul(ns0, s1);
  const sub11 = efMul(s0, s1);

  const useImm = col[C_USE_IMM];
  const rs1Val = col[C_RS1_VAL];
  const rdNz = col[C_RD_NZ];
  const oldRd = col[C_OLD_RD];
  const newRd = col[C_NEW_RD];

  const aWord = recon4(col, C_A0);
  const bWord = recon4(col, C_B0);
  const rWord = recon4(col, C_R0);
  const xWord = recon4(col, C_X0);
  const uWord = recon4(col, C_U0);

  const u0 = col[C_U0], u1 = col[C_U0 + 1], u2 = col[C_U0 + 2], u3 = col[C_U0 + 3];
  const v0 = col[C_V0], v1 = col[C_V0 + 1], v2 = col[C_V0 + 2], v3 = col[C_V0 + 3];
  const w0 = col[C_W0], w1 = col[C_W0 + 1], w2 = col[C_W0 + 2], w3 = col[C_W0 + 3];

  const imm = col[C_IMM];
  const nextPc = next[0];
  const nextHalted = next[1];
  const nextRamActive = next[2];

  const ie = rc.isExec;
  const iet = rc.isExecTrans;
  const act = efMul(ie, efSub(one, halted));

  const c = [];

  // ==================== 1. Boundaries, Booleanity, HALT Freeze (26 constraints: 0..25) ====================
  c.push(efMul(rc.eqZero, efSub(pc, efFromBase(BigInt(pcInit >>> 0)))));
  c.push(efMul(rc.eqZero, halted));
  c.push(efMul(rc.eqLastExec, efSub(one, halted)));

  c.push(efMul(ie, boolChk(halted)));
  c.push(efMul(ie, boolChk(fArith)));
  c.push(efMul(ie, boolChk(fCtrl)));
  c.push(efMul(ie, boolChk(fBit)));
  c.push(efMul(ie, boolChk(fShift)));
  c.push(efMul(ie, boolChk(fMul_)));
  c.push(efMul(ie, boolChk(fDiv)));
  c.push(efMul(ie, boolChk(fMem)));
  c.push(efMul(ie, boolChk(fSys)));
  c.push(efMul(ie, boolChk(s0)));
  c.push(efMul(ie, boolChk(s1)));
  c.push(efMul(ie, boolChk(s2)));
  c.push(efMul(ie, boolChk(useImm)));
  c.push(efMul(ie, boolChk(rdNz)));

  c.push(efMul(efMul(ie, halted), sumF7));
  c.push(efMul(efMul(iet, halted), efSub(one, nextHalted)));
  c.push(efMul(efMul(iet, halted), efSub(nextPc, pc)));

  c.push(efMul(efMul(act, efSub(one, fMem)), efSub(aWord, rs1Val)));
  c.push(efMul(efMul(act, useImm), efSub(bWord, imm)));
  c.push(efMul(efMul(efMul(act, efSub(one, fSys)), efSub(one, rdNz)), newRd));

  const isEcall = efMul(fSys, ns0);
  const isHaltEcall = efMul(efMul(isEcall, efSub(one, u0)), efSub(one, u1));
  const isNormalSeq = efSub(efSub(efSub(one, halted), fCtrl), isHaltEcall);
  c.push(efMul(efMul(iet, efSub(one, halted)), efSub(nextHalted, isHaltEcall)));
  c.push(efMul(efMul(iet, isNormalSeq), efSub(nextPc, efAdd(pc, four))));
  c.push(efMul(efMul(iet, isHaltEcall), efSub(nextPc, pc)));

  // ==================== 2. Class 0: f_arith (10 constraints: 26..35) ====================
  const fa = efMul(ie, fArith);
  c.push(efMul(fa, boolChk(v0)));
  c.push(efMul(fa, boolChk(w0)));
  c.push(efMul(fa, boolChk(w1)));
  const faAdd = efMul(efMul(fa, ns2), sub00);
  c.push(efMul(faAdd, efSub(efAdd(rWord, efMul(v0, pow2_32)), efAdd(aWord, bWord))));
  const faSub = efMul(efMul(fa, ns2), sub01);
  c.push(efMul(faSub, efSub(efAdd(rWord, bWord), efAdd(aWord, efMul(v0, pow2_32)))));
  const aSignedShift = efAdd(aWord, efMul(efSub(one, efScale(w0, 2n)), pow2_31));
  const bSignedShift = efAdd(bWord, efMul(efSub(one, efScale(w1, 2n)), pow2_31));
  const faSlt = efMul(efMul(fa, ns2), sub10);
  c.push(efMul(faSlt, efSub(efAdd(rWord, bSignedShift), efAdd(aSignedShift, efMul(v0, pow2_32)))));
  const faSltu = efMul(efMul(fa, ns2), sub11);
  c.push(efMul(faSltu, efSub(efAdd(rWord, bWord), efAdd(aWord, efMul(v0, pow2_32)))));
  const faLui = efMul(efMul(fa, s2), sub00);
  c.push(efMul(faLui, efSub(rWord, imm)));
  const faAuipc = efMul(efMul(fa, s2), sub01);
  c.push(efMul(faAuipc, efSub(efAdd(rWord, efMul(v0, pow2_32)), efAdd(pc, imm))));
  const faIsCmp = efMul(ns2, s1);
  const faRes = efAdd(efMul(efSub(one, faIsCmp), rWord), efMul(faIsCmp, v0));
  c.push(efMul(efMul(fa, rdNz), efSub(newRd, faRes)));

  // ==================== 3. Class 1: f_ctrl (21 constraints: 36..56) ====================
  const fc = efMul(ie, fCtrl);
  c.push(efMul(fc, boolChk(v0)));
  c.push(efMul(fc, boolChk(v2)));
  c.push(efMul(fc, boolChk(v3)));
  c.push(efMul(fc, boolChk(w0)));
  c.push(efMul(fc, boolChk(w1)));
  c.push(efMul(fc, boolChk(w2)));

  const fcJalr = efMul(efMul(fc, ns2), sub01);
  const fcBeq = efMul(efMul(fc, ns2), sub10);
  const fcBne = efMul(efMul(fc, ns2), sub11);
  const fcBlt = efMul(efMul(fc, s2), sub00);
  const fcBge = efMul(efMul(fc, s2), sub01);
  const fcBltu = efMul(efMul(fc, s2), sub10);
  const fcBgeu = efMul(efMul(fc, s2), sub11);

  c.push(efMul(fcJalr, efSub(efAdd(efAdd(xWord, w2), efMul(v3, pow2_32)), efAdd(rs1Val, imm))));
  const fcNotJalr = efSub(one, efMul(ns2, sub01));
  c.push(efMul(efMul(fc, fcNotJalr), efSub(efAdd(xWord, efMul(v3, pow2_32)), efAdd(pc, imm))));

  const fcIsJump = efMul(ns2, ns1);
  c.push(efMul(efMul(fc, fcIsJump), efSub(one, v2)));
  c.push(efMul(efMul(efMul(fc, fcIsJump), rdNz), efSub(newRd, efAdd(pc, four))));

  const fcEqGrp = efMul(efMul(fc, ns2), s1);
  const abDiff = efSub(aWord, bWord);
  c.push(efMul(efMul(fcEqGrp, v0), abDiff));
  c.push(efMul(fcEqGrp, efSub(efMul(abDiff, v1), efSub(one, v0))));
  c.push(efMul(fcBeq, efSub(v2, v0)));
  c.push(efMul(fcBne, efSub(v2, efSub(one, v0))));

  const fcSGrp = efMul(efMul(fc, s2), ns1);
  c.push(efMul(fcSGrp, efSub(efAdd(rWord, bSignedShift), efAdd(aSignedShift, efMul(v0, pow2_32)))));
  c.push(efMul(fcBlt, efSub(v2, v0)));
  c.push(efMul(fcBge, efSub(v2, efSub(one, v0))));

  const fcUGrp = efMul(efMul(fc, s2), s1);
  c.push(efMul(fcUGrp, efSub(efAdd(rWord, bWord), efAdd(aWord, efMul(v0, pow2_32)))));
  c.push(efMul(fcBltu, efSub(v2, v0)));
  c.push(efMul(fcBgeu, efSub(v2, efSub(one, v0))));

  const ctrlNextPc = efAdd(efMul(v2, xWord), efMul(efSub(one, v2), efAdd(pc, four)));
  c.push(efMul(efMul(iet, fCtrl), efSub(nextPc, ctrlNextPc)));

  // ==================== 4. Class 2: f_bit (4 constraints: 57..60) ====================
  const fb = efMul(ie, fBit);
  const andRes = efScale(efSub(efAdd(aWord, bWord), xWord), INV_2);
  const orRes = efScale(efAdd(efAdd(aWord, bWord), xWord), INV_2);
  c.push(efMul(efMul(fb, sub00), efSub(rWord, xWord)));
  c.push(efMul(efMul(fb, sub01), efSub(rWord, andRes)));
  c.push(efMul(efMul(fb, sub10), efSub(rWord, orRes)));
  c.push(efMul(efMul(fb, rdNz), efSub(newRd, rWord)));

  // ==================== 5. Class 3: f_shift (8 constraints: 61..68) ====================
  const fsh = efMul(ie, fShift);
  c.push(efMul(fsh, boolChk(w0)));
  const fshSll = efMul(fsh, sub00);
  c.push(efMul(fshSll, efSub(efMul(aWord, v0), efAdd(rWord, efMul(xWord, pow2_32)))));
  c.push(efMul(fshSll, efSub(u3, efScale(col[C_X0 + 3], 2n))));
  const fshSrl = efMul(fsh, sub01);
  c.push(efMul(fshSrl, efSub(efAdd(efMul(rWord, v0), xWord), aWord)));
  c.push(efMul(fshSrl, efSub(efAdd(xWord, uWord), efSub(v0, one))));
  const fshSra = efMul(fsh, sub10);
  const sraFill = efMul(efMul(w0, pow2_32), efSub(v0, one));
  c.push(efMul(fshSra, efSub(efAdd(efMul(rWord, v0), xWord), efAdd(aWord, sraFill))));
  c.push(efMul(fshSra, efSub(efAdd(xWord, uWord), efSub(v0, one))));
  c.push(efMul(efMul(fsh, rdNz), efSub(newRd, rWord)));

  // ==================== 6. Class 4: f_mul (9 constraints: 69..77) ====================
  const fm = efMul(ie, fMul_);
  c.push(efMul(fm, boolChk(w0)));
  c.push(efMul(fm, boolChk(w1)));
  c.push(efMul(fm, efMul(efMul(v1, efSub(v1, one)), efSub(v1, two))));
  c.push(efMul(fm, efSub(efAdd(rWord, efMul(xWord, pow2_32)), efMul(aWord, bWord))));
  c.push(efMul(fm, efSub(efMul(efSub(xWord, efFromBase(0xFFFF_FFFFn)), v0), one)));
  const fmMulh = efMul(fm, sub01);
  const fmMulhsu = efMul(fm, sub10);
  const fmMulhu = efMul(fm, sub11);
  c.push(efMul(fmMulh, efSub(efAdd(efAdd(uWord, efMul(w0, bWord)), efMul(w1, aWord)), efAdd(xWord, efMul(v1, pow2_32)))));
  c.push(efMul(fmMulhsu, efSub(efAdd(uWord, efMul(w0, bWord)), efAdd(xWord, efMul(v1, pow2_32)))));
  c.push(efMul(fmMulhu, efSub(uWord, xWord)));
  const mulOut = efAdd(efMul(sub00, rWord), efMul(efSub(one, sub00), uWord));
  c.push(efMul(efMul(fm, rdNz), efSub(newRd, mulOut)));

  // ==================== 7. Class 5: f_div (22 constraints: 78..99) ====================
  const fd = efMul(ie, fDiv);
  c.push(efMul(fd, boolChk(v0)));
  c.push(efMul(fd, boolChk(w0)));
  c.push(efMul(fd, boolChk(w1)));
  c.push(efMul(fd, boolChk(w2)));
  c.push(efMul(efMul(fd, v0), bWord));
  c.push(efMul(fd, efSub(efMul(bWord, v1), efSub(one, v0))));

  const fdU = efMul(fd, s0);
  const fdUNz = efMul(fdU, efSub(one, v0));
  c.push(efMul(fdUNz, efSub(efAdd(efMul(rWord, bWord), xWord), aWord)));
  c.push(efMul(fdUNz, efSub(efAdd(efAdd(xWord, one), uWord), bWord)));
  const divuOut = efAdd(efMul(v0, efFromBase(0xFFFF_FFFFn)), efMul(efSub(one, v0), rWord));
  const remuOut = efAdd(efMul(v0, aWord), efMul(efSub(one, v0), xWord));
  c.push(efMul(efMul(efMul(fd, sub01), rdNz), efSub(newRd, divuOut)));
  c.push(efMul(efMul(efMul(fd, sub11), rdNz), efSub(newRd, remuOut)));

  const fdS = efMul(fd, ns0);
  const fdSNz = efMul(fdS, efSub(one, v0));
  const absA = efAdd(aWord, efMul(w0, efSub(pow2_32, efScale(aWord, 2n))));
  const absB = efAdd(bWord, efMul(w1, efSub(pow2_32, efScale(bWord, 2n))));
  c.push(efMul(fdS, efSub(v3, efSub(efAdd(w0, w1), efScale(efMul(w0, w1), 2n)))));
  c.push(efMul(fdSNz, efSub(efAdd(efMul(rWord, absB), xWord), absA)));
  c.push(efMul(fdSNz, efSub(efAdd(efAdd(xWord, one), uWord), absB)));
  const fdDivNz = efMul(efMul(fd, sub00), efSub(one, v0));
  const fdRemNz = efMul(efMul(fd, sub10), efSub(one, v0));
  c.push(efMul(efMul(fdDivNz, w2), rWord));
  c.push(efMul(fdDivNz, efSub(efMul(rWord, w3), efSub(one, w2))));
  c.push(efMul(efMul(fdRemNz, w2), xWord));
  c.push(efMul(fdRemNz, efSub(efMul(xWord, w3), efSub(one, w2))));
  const divSignEq = efAdd(efSub(v2, rWord), efMul(v3, efSub(efScale(rWord, 2n), efMul(efSub(one, w2), pow2_32))));
  const remSignEq = efAdd(efSub(v2, xWord), efMul(w0, efSub(efScale(xWord, 2n), efMul(efSub(one, w2), pow2_32))));
  c.push(efMul(fdDivNz, divSignEq));
  c.push(efMul(efMul(efMul(fd, sub00), v0), efSub(v2, efFromBase(0xFFFF_FFFFn))));
  c.push(efMul(fdRemNz, remSignEq));
  c.push(efMul(efMul(efMul(fd, sub10), v0), efSub(v2, aWord)));
  c.push(efMul(efMul(fdS, rdNz), efSub(newRd, v2)));

  // ==================== 8. Class 6: f_mem (30 constraints: 100..129) ====================
  const fmem = efMul(ie, fMem);
  c.push(efMul(fmem, boolChk(v3)));
  c.push(efMul(fmem, boolChk(w0)));
  c.push(efMul(fmem, boolChk(w1)));
  c.push(efMul(fmem, boolChk(w2)));
  c.push(efMul(fmem, efSub(efAdd(xWord, efMul(v3, pow2_32)), efAdd(rs1Val, imm))));
  const byteOff = efAdd(w0, efScale(w1, 2n));
  c.push(efMul(fmem, efSub(u1, efScale(u0, 4n))));
  c.push(efMul(fmem, efSub(col[C_X0], efAdd(byteOff, u1))));
  c.push(efMul(fmem, efSub(efAdd(v0, byteOff), xWord)));
  c.push(efMul(fmem, efSub(u2, efScale(efSub(u3, efScale(w2, 128n)), 2n))));

  const isStore = efSub(one, useImm);
  const fmLb = efMul(efMul(fmem, ns2), sub00);
  const fmLh = efMul(efMul(fmem, ns2), sub01);
  const fmLw = efMul(efMul(fmem, ns2), sub10);
  const fmLbu = efMul(efMul(fmem, ns2), sub11);
  const fmLhu = efMul(efMul(fmem, useImm), s2);
  const fmSb = efMul(efMul(fmem, isStore), ns1);
  const fmSh = efMul(efMul(fmem, isStore), ns0);
  const fmSw = efMul(efMul(fmem, isStore), sub11);

  c.push(efMul(efAdd(fmLw, fmSw), w0));
  c.push(efMul(efAdd(fmLw, fmSw), w1));
  c.push(efMul(efAdd(efAdd(fmLh, fmLhu), fmSh), w0));
  c.push(efMul(efMul(fmem, useImm), efSub(rWord, aWord)));

  const nw0 = efSub(one, w0);
  const nw1 = efSub(one, w1);
  const selB0 = efMul(nw0, nw1);
  const selB1 = efMul(w0, nw1);
  const selB2 = efMul(nw0, w1);
  const selB3 = efMul(w0, w1);
  const m0 = col[C_A0], m1 = col[C_A0 + 1], m2 = col[C_A0 + 2], m3 = col[C_A0 + 3];
  const byteSel = efAdd(efAdd(efAdd(efMul(selB0, m0), efMul(selB1, m1)), efMul(selB2, m2)), efMul(selB3, m3));
  const halfLo = efAdd(m0, efScale(m1, 256n));
  const halfHi = efAdd(m2, efScale(m3, 256n));
  const halfSel = efAdd(efMul(nw1, halfLo), efMul(w1, halfHi));
  const halfMsb = efAdd(efMul(nw1, m1), efMul(w1, m3));

  c.push(efMul(fmem, efSub(w3, byteSel)));
  c.push(efMul(fmLb, efSub(u3, w3)));
  c.push(efMul(efMul(fmLb, rdNz), efSub(newRd, efAdd(w3, efScale(w2, 0xFFFF_FF00n)))));
  c.push(efMul(efMul(fmLbu, rdNz), efSub(newRd, w3)));
  c.push(efMul(fmLh, efSub(u3, halfMsb)));
  c.push(efMul(efMul(fmLh, rdNz), efSub(newRd, efAdd(efAdd(w3, efScale(u3, 256n)), efScale(w2, 0xFFFF_0000n)))));
  c.push(efMul(efMul(fmLhu, rdNz), efSub(newRd, halfSel)));
  c.push(efMul(efMul(fmLw, rdNz), efSub(newRd, aWord)));

  const sb0 = col[C_B0], sb1 = col[C_B0 + 1];
  c.push(efMul(fmSw, efSub(rWord, bWord)));
  c.push(efMul(fmSb, efSub(col[C_R0 + 0], efAdd(m0, efMul(selB0, efSub(sb0, m0))))));
  c.push(efMul(fmSb, efSub(col[C_R0 + 1], efAdd(m1, efMul(selB1, efSub(sb0, m1))))));
  c.push(efMul(fmSb, efSub(col[C_R0 + 2], efAdd(m2, efMul(selB2, efSub(sb0, m2))))));
  c.push(efMul(fmSb, efSub(col[C_R0 + 3], efAdd(m3, efMul(selB3, efSub(sb0, m3))))));
  c.push(efMul(fmSh, efSub(col[C_R0 + 0], efAdd(m0, efMul(nw1, efSub(sb0, m0))))));
  c.push(efMul(fmSh, efSub(col[C_R0 + 1], efAdd(m1, efMul(nw1, efSub(sb1, m1))))));
  c.push(efMul(fmSh, efSub(col[C_R0 + 2], efAdd(m2, efMul(w1, efSub(sb0, m2))))));
  c.push(efMul(fmSh, efSub(col[C_R0 + 3], efAdd(m3, efMul(w1, efSub(sb1, m3))))));

  // ==================== 9. Class 7: f_sys (12 constraints: 130..141) ====================
  const fsys = efMul(ie, fSys);
  const fec = efMul(fsys, ns0);
  const ffence = efMul(fsys, s0);
  c.push(efMul(fsys, boolChk(u0)));
  c.push(efMul(fsys, boolChk(u1)));
  c.push(efMul(fsys, efSub(u2, efMul(efMul(ns0, u0), efSub(one, u1)))));
  c.push(efMul(fsys, efSub(u3, efMul(efMul(ns0, u0), u1))));
  c.push(efMul(ffence, u0));
  c.push(efMul(ffence, u1));
  c.push(efMul(ffence, newRd));
  c.push(efMul(fec, efSub(rs1Val, efAdd(u0, efScale(u1, 2n)))));
  const ecHalt = efMul(efMul(fec, efSub(one, u0)), efSub(one, u1));
  c.push(efMul(ecHalt, efSub(oldRd, efFromBase(BigInt(exitCode >>> 0)))));
  c.push(efMul(ecHalt, efSub(newRd, oldRd)));
  c.push(efMul(efMul(fec, u3), efSub(newRd, oldRd)));
  const ecWit = efMul(efMul(fec, efSub(one, u0)), u1);
  c.push(efMul(ecWit, efSub(newRd, rWord)));

  // ==================== 10. RAM Init/Final Slot Constraints (4 constraints: 142..145) ====================
  const ramActive = col[C_RAM_ACTIVE];
  const ramAddr = col[C_RAM_ADDR];
  c.push(efMul(pr.isElfInit, efSub(one, ramActive)));
  c.push(efMul(pr.isElfInit, efSub(ramAddr, pr.elfInitAddr)));
  c.push(efMul(pr.isExtraRam, boolChk(ramActive)));
  c.push(efMul(efMul(pr.isRamStep, nextRamActive), efSub(one, ramActive)));

  if (c.length !== 146) throw new Error(`Expected 146 constraints, got ${c.length}`);
  if (returnVec) return c;
  return hornerEF(c, alphaAir);
}

// ========================================================================= 16-Group GKR-LogUp Leaf Evaluator

export function combine4JS(n, d) {
  const d01 = efMul(d[0], d[1]);
  const d23 = efMul(d[2], d[3]);
  const p01 = efAdd(efMul(n[0], d[1]), efMul(n[1], d[0]));
  const p23 = efAdd(efMul(n[2], d[3]), efMul(n[3], d[2]));
  return [efAdd(efMul(p01, d23), efMul(p23, d01)), efMul(d01, d23)];
}

/**
 * Evaluate all 16 GKR-LogUp leaf groups `(P[0..16], Q[0..16])` at `(rc, col, next, pr, gamma, beta)`.
 * Exact mirror of `rv32im_air.rs::eval_row_groups_ef` (lines 1257–1517).
 */
export function evalRowGroupsJS(rc, col, next, pr, gamma, beta) {
  const one = efOne();
  const gp = [one];
  for (let i = 1; i < 7; i++) gp.push(efMul(gp[i - 1], gamma));

  const ie = rc.isExec;
  const halted = col[C_HALTED];
  const act = efMul(ie, efSub(one, halted));
  const negAct = efNeg(act);

  const fArith = col[C_F_ARITH];
  const fCtrl = col[C_F_CTRL];
  const fBit = col[C_F_BIT];
  const fShift = col[C_F_SHIFT];
  const fMul_ = col[C_F_MUL];
  const fDiv = col[C_F_DIV];
  const fMem = col[C_F_MEM];
  const sumF7 = efAdd(efAdd(efAdd(efAdd(efAdd(efAdd(fArith, fCtrl), fBit), fShift), fMul_), fDiv), fMem);
  const fSys = efSub(efSub(one, halted), sumF7);

  const ctl = efAdd(
    efAdd(
      efAdd(
        efAdd(
          efAdd(
            efAdd(
              efAdd(
                efAdd(
                  efAdd(
                    efAdd(
                      efAdd(
                        efAdd(fArith, efScale(fCtrl, 2n)),
                        efScale(fBit, 4n),
                      ),
                      efScale(fShift, 8n),
                    ),
                    efScale(fMul_, 16n),
                  ),
                  efScale(fDiv, 32n),
                ),
                efScale(fMem, 64n),
              ),
              efScale(fSys, 128n),
            ),
            efScale(col[C_S0], 256n),
          ),
          efScale(col[C_S1], 512n),
        ),
        efScale(col[C_S2], 1024n),
      ),
      efScale(col[C_USE_IMM], 2048n),
    ),
    efScale(col[C_RD_NZ], 4096n),
  );

  const clk = efAdd(rc.rowVal, one);
  const tsBase = efScale(clk, 4n);
  const ts0 = tsBase;
  const ts1 = efAdd(tsBase, one);
  const ts2 = efAdd(tsBase, efFromBase(2n));
  const ts3 = efAdd(tsBase, efFromBase(3n));

  const aWord = recon4(col, C_A0);
  const bWord = recon4(col, C_B0);
  const rWord = recon4(col, C_R0);
  const rs2ValEff = efMul(efSub(one, col[C_USE_IMM]), bWord);

  const dt1Lo = efSub(efSub(efSub(ts0, col[C_TS1]), one), efScale(col[C_DT1_HI], 256n));
  const dt2Lo = efSub(efSub(efSub(ts1, col[C_TS2]), one), efScale(col[C_DT2_HI], 256n));
  const dtdLo = efSub(efSub(efSub(ts2, col[C_TSD]), one), efScale(col[C_DTD_HI], 256n));
  const dtmLo = efSub(efSub(efSub(ts3, col[C_V0 + 1]), one), efScale(col[C_V0 + 2], 256n));

  const ramStepLo = efSub(
    efSub(efScale(efSub(next[3], col[C_RAM_ADDR]), INV_4), one),
    efScale(col[C_RAM_STEP_HI], 256n),
  );
  const ramStepNum = efNeg(efMul(pr.isRamStep, next[2]));

  const actMem = efMul(ie, fMem);
  const actBit = efMul(ie, fBit);
  const actShift = efMul(ie, fShift);
  const actU = efNeg(efMul(ie, efAdd(efAdd(efAdd(fShift, fMul_), fDiv), fMem)));
  const actAMsb = efNeg(efMul(ie, efAdd(efAdd(efAdd(efAdd(fArith, fCtrl), fShift), fMul_), fDiv)));
  const actBMsb = efNeg(efMul(ie, efAdd(efAdd(efAdd(fArith, fCtrl), fMul_), fDiv)));

  const dU8 = (v) => efSub(beta, fp2(TAG_U8, v, gp[1]));
  const ps = new Array(16);
  const qs = new Array(16);

  // G0
  [ps[0], qs[0]] = combine4JS(
    [negAct, efMul(pr.romActive, col[C_M_ROM]), negAct, act],
    [
      efSub(beta, fp7(TAG_ROM, col[C_PC], ctl, col[C_RD], col[C_RS1], col[C_RS2], col[C_IMM], gp)),
      efSub(beta, pr.romFp),
      efSub(beta, fp4(TAG_REG, col[C_RS1], col[C_RS1_VAL], col[C_TS1], gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_REG, col[C_RS1], col[C_RS1_VAL], ts0, gp[1], gp[2], gp[3])),
    ],
  );

  // G1
  [ps[1], qs[1]] = combine4JS(
    [negAct, negAct, act, efNeg(actMem)],
    [
      efSub(beta, fp4(TAG_REG, col[C_RS2], rs2ValEff, col[C_TS2], gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_REG, col[C_RD], col[C_OLD_RD], col[C_TSD], gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_REG, col[C_RD], col[C_NEW_RD], ts2, gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_RAM, col[C_V0], aWord, col[C_V0 + 1], gp[1], gp[2], gp[3])),
    ],
  );

  // G2
  [ps[2], qs[2]] = combine4JS(
    [act, actMem, rc.isLo32, efNeg(rc.isLo32)],
    [
      efSub(beta, fp4(TAG_REG, col[C_RS2], rs2ValEff, ts1, gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_RAM, col[C_V0], rWord, ts3, gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_REG, rc.rowVal, efZero(), efZero(), gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_REG, rc.rowVal, col[C_FIN_VAL], col[C_FIN_TS], gp[1], gp[2], gp[3])),
    ],
  );

  // G3
  const ramSlotNum = efMul(rc.isGe32Exec, col[C_RAM_ACTIVE]);
  const blindNum = efMul(rc.isBlindGkr, efSub(one, efScale(rc.x0, 2n)));
  [ps[3], qs[3]] = combine4JS(
    [ramSlotNum, efNeg(ramSlotNum), blindNum, efNeg(actShift)],
    [
      efSub(beta, fp4(TAG_RAM, col[C_RAM_ADDR], pr.ramInitVal, efZero(), gp[1], gp[2], gp[3])),
      efSub(beta, fp4(TAG_RAM, col[C_RAM_ADDR], col[C_FIN_VAL], col[C_FIN_TS], gp[1], gp[2], gp[3])),
      efSub(beta, fp3(TAG_BLIND, col[C_A0], col[C_A0 + 1], gp[1], gp[2])),
      efSub(beta, fp3(TAG_SHAMT, col[C_B0], col[C_V0], gp[1], gp[2])),
    ],
  );

  // G4
  const ecReadPub = efMul(efMul(ie, fSys), col[C_U0 + 2]);
  const ecWriteOut = efMul(efMul(ie, fSys), col[C_U0 + 3]);
  [ps[4], qs[4]] = combine4JS(
    [efNeg(ecReadPub), efMul(pr.pubInActive, col[C_RAM_ACTIVE]), ecWriteOut, efNeg(pr.pubOutActive)],
    [
      efSub(beta, fp3(TAG_PUB_IN, col[C_OLD_RD], col[C_NEW_RD], gp[1], gp[2])),
      efSub(beta, pr.pubInFp),
      efSub(beta, fp3(TAG_PUB_OUT, col[C_OLD_RD], bWord, gp[1], gp[2])),
      efSub(beta, pr.pubOutFp),
    ],
  );

  // G5
  [ps[5], qs[5]] = combine4JS(
    [efMul(rc.isLo256, col[C_M_U8]), efMul(rc.isLo256, col[C_M_XOR4]), efMul(rc.isLo256, col[C_M_SHAMT]), negAct],
    [
      efSub(beta, fp2(TAG_U8, rc.rowVal, gp[1])),
      efSub(beta, fp4(TAG_XOR4, rc.a4Val, rc.b4Val, rc.xor4Val, gp[1], gp[2], gp[3])),
      efSub(beta, fp3(TAG_SHAMT, rc.rowVal, rc.pow2ShVal, gp[1], gp[2])),
      dU8(dt1Lo),
    ],
  );

  // G6
  [ps[6], qs[6]] = combine4JS(
    [negAct, negAct, negAct, negAct],
    [dU8(col[C_DT1_HI]), dU8(dt2Lo), dU8(col[C_DT2_HI]), dU8(dtdLo)],
  );

  // G7
  [ps[7], qs[7]] = combine4JS(
    [negAct, efNeg(actMem), efNeg(actMem), ramStepNum],
    [dU8(col[C_DTD_HI]), dU8(dtmLo), dU8(col[C_V0 + 2]), dU8(ramStepLo)],
  );

  // G8..G11
  [ps[8], qs[8]] = combine4JS([negAct, negAct, negAct, negAct], [0, 1, 2, 3].map((k) => dU8(col[C_A0 + k])));
  [ps[9], qs[9]] = combine4JS([negAct, negAct, negAct, negAct], [0, 1, 2, 3].map((k) => dU8(col[C_B0 + k])));
  [ps[10], qs[10]] = combine4JS([negAct, negAct, negAct, negAct], [0, 1, 2, 3].map((k) => dU8(col[C_R0 + k])));
  [ps[11], qs[11]] = combine4JS([negAct, negAct, negAct, negAct], [0, 1, 2, 3].map((k) => dU8(col[C_X0 + k])));

  // G12: T_XOR4 low nibbles
  const nb = efNeg(actBit);
  [ps[12], qs[12]] = combine4JS(
    [nb, nb, nb, nb],
    [0, 1, 2, 3].map((k) => efSub(beta, fp4(TAG_XOR4, col[C_U0 + k], col[C_V0 + k], col[C_W0 + k], gp[1], gp[2], gp[3]))),
  );

  // G13: T_XOR4 high nibbles
  [ps[13], qs[13]] = combine4JS(
    [nb, nb, nb, nb],
    [0, 1, 2, 3].map((k) =>
      efSub(
        beta,
        fp4(
          TAG_XOR4,
          efScale(efSub(col[C_A0 + k], col[C_U0 + k]), INV_16),
          efScale(efSub(col[C_B0 + k], col[C_V0 + k]), INV_16),
          efScale(efSub(col[C_X0 + k], col[C_W0 + k]), INV_16),
          gp[1], gp[2], gp[3],
        ),
      ),
    ),
  );

  // G14: u0..u3 in T_U8
  [ps[14], qs[14]] = combine4JS([actU, actU, actU, actU], [0, 1, 2, 3].map((k) => dU8(col[C_U0 + k])));

  // G15: ram_step_hi + a_msb_lo7 + b_msb_lo7 + dummy 0/1
  const aLo7x2 = efScale(efSub(col[C_A0 + 3], efScale(col[C_W0], 128n)), 2n);
  const bLo7x2 = efScale(efSub(col[C_B0 + 3], efScale(col[C_W0 + 1], 128n)), 2n);
  [ps[15], qs[15]] = combine4JS(
    [ramStepNum, actAMsb, actBMsb, efZero()],
    [dU8(col[C_RAM_STEP_HI]), dU8(aLo7x2), dU8(bLo7x2), one],
  );

  return {ps, qs};
}

export function evalRv32imLeafCombinedJS(rc, col, next, pr, gamma, beta, rGroup, lambdaLu) {
  const {ps, qs} = evalRowGroupsJS(rc, col, next, pr, gamma, beta);
  const eqG = buildEqTableJS(rGroup);
  let acc = efZero();
  for (let g = 0; g < RV32_N_GROUPS; g++) {
    acc = efAdd(acc, efMul(eqG[g], efAdd(ps[g], efMul(lambdaLu, qs[g]))));
  }
  return acc;
}

// ========================================================================= Inner WHIR Weight & INPUB Reference

export function evalW0Rv32imJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const l = RV32_LOG_ROWS; // 9
  const m0 = RV32_M0_IN;   // 16
  const nRows = BigInt(RV32_N_ROWS); // 512n
  const halfRows = nRows / 2n;       // 256n
  if (z.length !== m0) throw new Error(`evalW0Rv32imJS: z.length=${z.length} != ${m0}`);

  const one = efOne();
  const om = (v) => efSub(one, v);
  const zRow = z.slice(1, 1 + l);
  const zCol = z.slice(1 + l, m0);

  let colWGamma = one, gp = gammaCol;
  for (let b = 0; b < 6; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(zCol[b]), efMul(gp, zCol[b])));
    gp = efSq(gp);
  }

  // NEXT_COLS = [0, 1, 60, 61]
  const p0 = efAdd(om(zCol[0]), efMul(betaSh, zCol[0]));
  const n1 = om(zCol[1]);
  const loHi4 = efMul(efMul(efMul(om(zCol[2]), om(zCol[3])), om(zCol[4])), om(zCol[5]));
  const hiHi4 = efMul(efMul(efMul(zCol[2], zCol[3]), zCol[4]), zCol[5]);
  const colWBeta = efMul(efMul(n1, p0), efAdd(loHi4, efMul(efSq(betaSh), hiHi4)));

  const eqRZ = evalEqJS(rZc, zRow);
  const eqRpZ = evalEqJS(rSh, zRow);
  const witPart = efMul(om(z[0]), efAdd(efMul(eqRZ, colWGamma), efMul(eta, efMul(eqRpZ, colWBeta))));

  // Mask part on z[0] = 1
  let midZero = one;
  for (let b = 3; b < m0 - 8; b++) midZero = efMul(midZero, om(z[b]));
  const efU = [0n, 1n, 0n];
  const efU2 = [0n, 0n, 1n];
  const laneW = efAdd(
    efAdd(efMul(om(z[1]), om(z[2])), efMul(efMul(efU, z[1]), om(z[2]))),
    efMul(efMul(efU2, om(z[1])), z[2]),
  );
  const eq7 = buildEqTableJS(z.slice(m0 - 8, m0 - 1));

  const eta2 = efSq(eta);
  const eta3 = efMul(eta2, eta);
  const eta4 = efMul(eta3, eta);
  const eta5 = efMul(eta4, eta);

  let zcAcc = efMul(eq7[0], efAdd(efScale(eta2, nRows), eta3));
  let k = 1;
  for (let i = 0; i < l; i++) {
    let rp = rZc[i];
    for (let d = 1; d <= RV32_DEG_ZC; d++) {
      const coeff = efAdd(efScale(eta2, halfRows), efMul(eta3, rp));
      zcAcc = efAdd(zcAcc, efMul(eq7[k], coeff));
      rp = efMul(rp, rZc[i]);
      k++;
    }
  }

  let shAcc = efMul(eq7[0], efAdd(efScale(eta4, nRows), eta5));
  let ks = 1;
  for (let i = 0; i < l; i++) {
    const r1 = rSh[i];
    const r2 = efSq(r1);
    shAcc = efAdd(shAcc, efMul(eq7[ks], efAdd(efScale(eta4, halfRows), efMul(eta5, r1))));
    shAcc = efAdd(shAcc, efMul(eq7[ks + 1], efAdd(efScale(eta4, halfRows), efMul(eta5, r2))));
    ks += 2;
  }

  const maskPart = efMul(
    efMul(efMul(z[0], midZero), laneW),
    efAdd(efMul(om(z[m0 - 1]), zcAcc), efMul(z[m0 - 1], shAcc)),
  );
  return efAdd(witPart, maskPart);
}

/**
 * Compute all REC3-RV32IM-v1 INPUB scalars directly from `innerChalBytes` (5,069 B) + public I/O.
 */
export function computeInPubRv32JS(innerChalBytes, pubInputs = [], pubOutputs = []) {
  const ic = innerChalBytes;
  const zFull = Array.from({length: 16}, (_, i) => readEF(ic, IC_OFF.Z_FULL + 24 * i));
  const zR1 = zFull.slice(6, 16);
  const alphasFin = zFull.slice(11, 16);
  const aFinalBytes = ic.subarray(IC_OFF.A_FINAL, IC_OFF.A_FINAL + 32 * 24);
  const oodZ1 = readEF(ic, IC_OFF.OOD_Z1);
  const gamma0 = readEF(ic, IC_OFF.GAMMA_0);
  const gkrR = Array.from({length: 49}, (_, i) => readEF(ic, IC_OFF.GKR_R + 24 * i));

  const gammaLu = readEF(ic, IC_OFF.GAMMA_LU);
  const betaSh = readEF(ic, IC_OFF.BETA_SH);
  const gammaCol = readEF(ic, IC_OFF.GAMMA_COL);
  const eta = readEF(ic, IC_OFF.ETA);
  const rZc = Array.from({length: 9}, (_, i) => readEF(ic, IC_OFF.R_ZC + 24 * i));
  const rSh = Array.from({length: 9}, (_, i) => readEF(ic, IC_OFF.R_SH + 24 * i));
  const colEval = Array.from({length: 64}, (_, i) => readEF(ic, IC_OFF.COL_EVAL + 24 * i));
  const nextEval = Array.from({length: 4}, (_, i) => readEF(ic, IC_OFF.NEXT_EVAL + 24 * i));
  const pubElf = {
    romActive: readEF(ic, IC_OFF.PUB_ELF + 0),
    romFp: readEF(ic, IC_OFF.PUB_ELF + 24),
    isElfInit: readEF(ic, IC_OFF.PUB_ELF + 48),
    elfInitAddr: readEF(ic, IC_OFF.PUB_ELF + 72),
    ramInitVal: readEF(ic, IC_OFF.PUB_ELF + 96),
    eqLastElfInit: readEF(ic, IC_OFF.PUB_ELF + 120),
  };
  const q0Idx = Array.from({length: RV32_Q0}, (_, j) => readU24le(ic, IC_OFF.Q0_IDX + 3 * j));

  // 1. tShift, sigCol, sigNext, w0_rv32im
  const tShift = evalShiftTJS(rZc, rSh);
  const sigCol = hornerEF(colEval, gammaCol);
  const sigNext = hornerEF(nextEval, betaSh);
  const w0 = evalW0Rv32imJS(zFull, rZc, rSh, gammaCol, betaSh, eta);

  // 2. sum_W0 = sum_{j=0}^{22} gamma0^{j+2} * eq(pow_vec_base(W20^{q0Idx[j]}, 10), zR1)
  let sumW0 = efZero();
  let g0p = efSq(gamma0);
  for (let j = 0; j < RV32_Q0; j++) {
    const u = fPow(W20_IN, q0Idx[j]);
    sumW0 = efAdd(sumW0, efMul(g0p, evalEqJS(powVecBase(u, RV32_M1_IN), zR1)));
    g0p = efMul(g0p, gamma0);
  }
  const wOod = efMul(gamma0, evalEqJS(powVecEF(oodZ1, RV32_M1_IN), zR1));
  const fFin = evalFinalMleJS(aFinalBytes, alphasFin);
  const clExp = efMul(fFin, efAdd(efAdd(w0, wOod), sumW0));

  // 3. eq_gkr[6] and r_leaf = [r_group[4], r_row_lu[9]] and eq_lu (EXACT gkr4_logup.rs layout!)
  const eqGkr = GKR_LAYERS.map((lay) => {
    const rPrev = gkrR.slice(lay.rPrevOff, lay.rPrevOff + lay.len);
    const rSc = gkrR.slice(lay.rScOff, lay.rScOff + lay.len);
    return evalEqJS(rPrev, rSc);
  });
  const rGroup = gkrR.slice(GKR_R_GROUP_OFF, GKR_R_GROUP_OFF + 4);
  const rRowLu = gkrR.slice(GKR_R_ROW_LU_OFF, GKR_R_ROW_LU_OFF + 9);
  const eqLu = evalEqJS(rRowLu, rZc);

  // 4. pub_in / pub_out MLEs & algebraic is_extra_ram / is_ram_step
  const rc = evalRowCoordsJS(rZc);
  const pubRow = derivePubRowJS(rc, rZc, pubElf, pubInputs, pubOutputs, gammaLu);

  return {
    tShift, sigCol, sigNext, w0, sumW0, wOod, fFin, clExp,
    eqGkr, rGroup, rRowLu, eqLu,
    rc, pubRow,
  };
}
