// Exact JS Reference + Superoptimized Compacted CashVM (BCH-2026) Evaluator for:
//   - On-Chain `L1_PLONK` (`32,768 x 32w + 8p`, `M_w = 20`, `M_pre = 18`, `N_NEXT_W = 16`, `DEG_ZC = 9`)
//     160-constraint Algebraic AIR + 4-frac GKR-LogUp Leaf (100% bit-exact with `prover/src/l1_plonk.rs`)
//   - `FOLD_T0_BASE_K3` (`Tree_pre`, `k_pre = 3`, `8` base elems = `64 B` leaf)
//   - `EVAL_W0_PLONK` (Column-LSB `z_col = z[0..5]`, `z_row = z[5..20]`)
//   - `PACK_FP_128` & `FINAL_EVAL_128` (`m_fin = 7`, `128` EFs = `3,072 B`, `u^127`)
//   - Exact binary parser + independent JS verifier `parseOuterPlonkProof` (matching `outer_whir_plonk.rs` bit-for-bit!)
import {asm} from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import {
  P, W, INV_2, fMod, fAdd, fSub, fMul, fInv, fPow, twoAdicGen, bitrev,
  efZero, efOne, efAdd, efSub, efNeg, efScale, efMul, efSq, efAddBase, efEq,
  sha256, u64le, u32le, readU64le, readU32le, readEF, encodeEF,
  evalEqJS, evalShiftTJS, evalFinalMleJS, evalPolyEF, powVecBase, powVecEF,
} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  FN as BASE_FN, SL, SHL, P_PACKED, ROTS, INV_32, INV_16,
} from '../../../recursive-rv32im/onchain/lib/kernels.mjs';
import {HFN as BASE_HFN, StackBuilder, pk17, pk24To17} from '../../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  MULE_PK as IR_MULE_PK, CANON17 as IR_CANON17,
} from '../../../cashir/kernels/whir_kernels.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL, compactProgramV2,
} from './compact_v2.mjs';
import {verifyGkr4JS, gkr4Geometry} from './gkr4_cashvm.mjs';

const DOMAIN_NODE_3 = 0x524543334e4f4433n; // "REC3NOD3"
const _DM_RC = (() => {
  const T = 16, R_P = 26, total = 4 * T + R_P + 4 * T;
  const rcs = [];
  const prefix = Buffer.from('rec3-dm-gl16-rc-v1', 'ascii');
  let idx = 0;
  while (rcs.length < total) {
    const v = readU64le(sha256(prefix, u32le(idx++)), 0);
    if (v < P) rcs.push(v);
  }
  return {
    rcInit: Array.from({length: 4}, (_, r) => rcs.slice(r * T, (r + 1) * T)),
    rcInt: rcs.slice(4 * T, 4 * T + R_P),
    rcFinal: Array.from({length: 4}, (_, r) => rcs.slice(4 * T + R_P + r * T, 4 * T + R_P + (r + 1) * T)),
  };
})();
const RC_INIT = _DM_RC.rcInit;
const RC_INT = _DM_RC.rcInt;
const RC_FINAL = _DM_RC.rcFinal;

const B0 = Uint8Array.of(0);

// =========================================================================
// Exact Locked `L1_PLONK` (`32w + 8p`) Parameters
// =========================================================================

export const L1P_LOG_ROWS = 15;
export const L1P_N_ROWS = 1 << L1P_LOG_ROWS;       // 32,768
export const L1P_LOG_COLS_W = 5;
export const L1P_N_COLS_W = 1 << L1P_LOG_COLS_W;   // 32
export const L1P_LOG_COLS_P = 3;
export const L1P_N_COLS_P = 1 << L1P_LOG_COLS_P;   // 8
export const L1P_LOG_NEXT_W = 4;
export const L1P_N_NEXT_W = 1 << L1P_LOG_NEXT_W;   // 16
export const L1P_M_W = L1P_LOG_ROWS + L1P_LOG_COLS_W;   // 20
export const L1P_M_PRE = L1P_LOG_ROWS + L1P_LOG_COLS_P; // 18
export const L1P_DEG_ZC = 9;
export const L1P_N_CONSTRAINTS = 160;
export const L1P_TAG_PUB = 3n;

export const PLONK_LB0 = 10;
export const PLONK_LOG_N_W = L1P_M_W + PLONK_LB0;       // 30
export const PLONK_LOG_N_PRE = L1P_M_PRE + PLONK_LB0;   // 28
export const PLONK_K_W = 5;
export const PLONK_K_PRE = 3;
export const PLONK_K1 = 4;
export const PLONK_K2 = 4;
export const PLONK_DS0 = 2;
export const PLONK_DS1 = 1;

export const PLONK_M1 = L1P_M_W - PLONK_K_W;            // 15
export const PLONK_M2 = PLONK_M1 - PLONK_K1;            // 11
export const PLONK_M_FINAL = PLONK_M2 - PLONK_K2;       // 7
export const PLONK_FINAL_LEN = 1 << PLONK_M_FINAL;      // 128 EFs
export const PLONK_FINAL_POLY_BYTES = PLONK_FINAL_LEN * 24; // 3,072 B

export const PLONK_LOG_N1 = PLONK_LOG_N_W - PLONK_DS0;  // 28
export const PLONK_LOG_N2 = PLONK_LOG_N1 - PLONK_DS1;   // 27
export const PLONK_TREE0_H = PLONK_LOG_N_W - PLONK_K_W; // 25 (== PLONK_LOG_N_PRE - PLONK_K_PRE!)
export const PLONK_TREE1_H = PLONK_LOG_N1 - PLONK_K1;   // 24
export const PLONK_TREE2_H = PLONK_LOG_N2 - PLONK_K2;   // 23

export const PLONK_LEAF_W_ELEMS = 1 << PLONK_K_W;       // 32 base F
export const PLONK_LEAF_PRE_ELEMS = 1 << PLONK_K_PRE;   // 8 base F
export const PLONK_LEAF1_ELEMS = 1 << PLONK_K1;         // 16 EF
export const PLONK_LEAF2_ELEMS = 1 << PLONK_K2;         // 16 EF
export const PLONK_LEAF_W_BYTES = PLONK_LEAF_W_ELEMS * 8;      // 256 B
export const PLONK_LEAF_PRE_BYTES = PLONK_LEAF_PRE_ELEMS * 8;  // 64 B
export const PLONK_LEAF1_BYTES = PLONK_LEAF1_ELEMS * 24;       // 384 B
export const PLONK_LEAF2_BYTES = PLONK_LEAF2_ELEMS * 24;       // 384 B

export const PLONK_Q0 = 21;
export const PLONK_Q1 = 16;
export const PLONK_Q2 = 13;
export const PLONK_OUT_EVALS_BYTES = (L1P_N_COLS_W + L1P_N_COLS_P + L1P_N_NEXT_W) * 24; // 1,344 B
export const PLONK_PUB_STMT_BYTES = 128;

export const INV_8 = fInv(8n);
export const W30_INV = fInv(twoAdicGen(PLONK_LOG_N_W));
export const W28_INV = fInv(twoAdicGen(PLONK_LOG_N_PRE));
export const W27_INV = fInv(twoAdicGen(PLONK_LOG_N2));
export const W25 = twoAdicGen(PLONK_TREE0_H);
export const W24 = twoAdicGen(PLONK_TREE1_H);
export const W23 = twoAdicGen(PLONK_TREE2_H);

export const PLONK_PROD_CFG = Object.freeze({foldPow: [28, 28, 28], queryPow: [28, 28, 28]});
export const PLONK_DEV8_CFG = Object.freeze({foldPow: [8, 8, 8], queryPow: [8, 8, 8]});

// `L1_PLONK_64K` (`65,536 x 32w + 8p`) Parameters
export const L1P64_LOG_ROWS = 16;
export const L1P64_N_ROWS = 1 << L1P64_LOG_ROWS;       // 65,536
export const L1P64_M_W = L1P64_LOG_ROWS + L1P_LOG_COLS_W;   // 21
export const L1P64_M_PRE = L1P64_LOG_ROWS + L1P_LOG_COLS_P; // 19
export const PLONK64_LB0 = 10;
export const PLONK64_LOG_N_W = L1P64_M_W + PLONK64_LB0;     // 31
export const PLONK64_LOG_N_PRE = L1P64_M_PRE + PLONK64_LB0; // 29
export const PLONK64_K_W = 5;
export const PLONK64_K_PRE = 3;
export const PLONK64_K1 = 4;
export const PLONK64_K2 = 4;
export const PLONK64_DS0 = 2;
export const PLONK64_DS1 = 2;
export const PLONK64_M1 = L1P64_M_W - PLONK64_K_W;          // 16
export const PLONK64_M2 = PLONK64_M1 - PLONK64_K1;          // 12
export const PLONK64_M_FINAL = PLONK64_M2 - PLONK64_K2;     // 8
export const PLONK64_FINAL_LEN = 1 << PLONK64_M_FINAL;      // 256 EFs
export const PLONK64_FINAL_POLY_BYTES = PLONK64_FINAL_LEN * 24; // 6,144 B
export const PLONK64_LOG_N1 = PLONK64_LOG_N_W - PLONK64_DS0; // 29
export const PLONK64_LOG_N2 = PLONK64_LOG_N1 - PLONK64_DS1;  // 27
export const PLONK64_TREE0_H = PLONK64_LOG_N_W - PLONK64_K_W; // 26
export const PLONK64_TREE1_H = PLONK64_LOG_N1 - PLONK64_K1;   // 25
export const PLONK64_TREE2_H = PLONK64_LOG_N2 - PLONK64_K2;   // 23
export const PLONK64_LEAF_W_ELEMS = 1 << PLONK64_K_W;
export const PLONK64_LEAF_PRE_ELEMS = 1 << PLONK64_K_PRE;
export const PLONK64_LEAF1_ELEMS = 1 << PLONK64_K1;
export const PLONK64_LEAF2_ELEMS = 1 << PLONK64_K2;
export const PLONK64_LEAF_W_BYTES = PLONK64_LEAF_W_ELEMS * 8;
export const PLONK64_LEAF_PRE_BYTES = PLONK64_LEAF_PRE_ELEMS * 8;
export const PLONK64_LEAF1_BYTES = PLONK64_LEAF1_ELEMS * 24;
export const PLONK64_LEAF2_BYTES = PLONK64_LEAF2_ELEMS * 24;
export const PLONK64_Q0 = 21;
export const PLONK64_Q1 = 16;
export const PLONK64_Q2 = 14;
export const W31_INV = fInv(twoAdicGen(PLONK64_LOG_N_W));
export const W29_INV = fInv(twoAdicGen(PLONK64_LOG_N_PRE)); // == W_LOG_N1_INV
export const W26 = twoAdicGen(PLONK64_TREE0_H);
export const PLONK64_PROD_CFG = PLONK_PROD_CFG;
export const PLONK64_DEV8_CFG = PLONK_DEV8_CFG;

export function makePlonkParams(logRows = 15) {
  if (logRows !== 15 && logRows !== 16) {
    throw new Error(`makePlonkParams: unsupported logRows=${logRows} (expected 15 or 16)`);
  }
  const is64 = logRows === 16;
  const nRows = 1 << logRows;
  const mW = logRows + L1P_LOG_COLS_W;
  const mPre = logRows + L1P_LOG_COLS_P;
  const lb0 = 10;
  const logNW = mW + lb0;
  const logNPre = mPre + lb0;
  const kW = 5, kPre = 3, k1 = 4, k2 = 4;
  const ds0 = 2, ds1 = is64 ? 2 : 1;
  const m1 = mW - kW;
  const m2 = m1 - k1;
  const mFinal = m2 - k2;
  const finalLen = 1 << mFinal;
  const finalPolyBytes = finalLen * 24;
  const logN1 = logNW - ds0;
  const logN2 = logN1 - ds1;
  const tree0H = logNW - kW;
  const tree1H = logN1 - k1;
  const tree2H = logN2 - k2;
  const q0 = 21, q1 = 16, q2 = is64 ? 14 : 13;
  return Object.freeze({
    tag: is64 ? 'l1plonk64\x01' : 'l1plonk32\x01',
    logRows, nRows, mW, mPre, lb0, logNW, logNPre,
    kW, kPre, k1, k2, ds0, ds1, m1, m2, mFinal, finalLen, finalPolyBytes,
    logN1, logN2, tree0H, tree1H, tree2H,
    leafWElems: 1 << kW, leafPreElems: 1 << kPre, leaf1Elems: 1 << k1, leaf2Elems: 1 << k2,
    leafWBytes: (1 << kW) * 8, leafPreBytes: (1 << kPre) * 8,
    leaf1Bytes: (1 << k1) * 24, leaf2Bytes: (1 << k2) * 24,
    q0, q1, q2,
    wT0: is64 ? W26 : W25,
    wT1: is64 ? W25 : W24,
    wT2: W23,
  });
}

export const PLONK32_PARAMS = makePlonkParams(15);
export const PLONK64_PARAMS = makePlonkParams(16);

/** Exact 32-byte domain header matching `outer_whir_plonk.rs::OuterPlonkConfig::domain_header`. */
export function domainHeaderPlonk(cfg, logRows = 15) {
  const p = logRows === 16 ? PLONK64_PARAMS : PLONK32_PARAMS;
  const h = new Uint8Array(32);
  h.set(Buffer.from(p.tag), 0);
  h[10] = p.mW;
  h[11] = p.mPre;
  h[12] = p.lb0;
  h[13] = p.kW;
  h[14] = p.kPre;
  h[15] = p.k1;
  h[16] = p.k2;
  h[17] = p.ds0;
  h[18] = p.ds1;
  h[19] = p.q0;
  h[20] = p.q1;
  h[21] = p.q2;
  h[22] = p.mFinal;
  h[23] = L1P_DEG_ZC;
  h[24] = cfg.foldPow[0];
  h[25] = cfg.foldPow[1];
  h[26] = cfg.foldPow[2];
  h[27] = cfg.queryPow[0];
  h[28] = cfg.queryPow[1];
  h[29] = cfg.queryPow[2];
  h[30] = p.logRows;
  h[31] = L1P_N_NEXT_W;
  return h;
}

export function domainHeaderPlonk64(cfg) {
  return domainHeaderPlonk(cfg, 16);
}

/**
 * 26-bit `POW26` (`[T0..T5, b24, exp_26bit] -> [T0..T5, b24, base^exp mod P]`):
 * Drop-in replacement for `FN_M21.POW25` supporting ALL `H <= 26` (`H0 = 26, H1 = 25, H2 = 23`)!
 */
export function buildPow26Ops() {
  const lut9 = (d) => [
    'DUP', 3, 'LSHIFTNUM', 'ADD',
    d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM',
  ];
  return [
    'DUP', 20, 'RSHIFTNUM', 16, 'MOD', ...lut9(3),
    'OVER', 16, 'RSHIFTNUM', 16, 'MOD', ...lut9(5), 'MUL', P, 'MOD',
    'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
    'OVER', 8,  'RSHIFTNUM', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
    'OVER', 4,  'RSHIFTNUM', 16, 'MOD', ...lut9(8), 'MUL', P, 'MOD',
    'OVER', 16, 'MOD', ...lut9(9), 'MUL', P, 'MOD',
    'SWAP', 24, 'RSHIFTNUM', 'DUP', 'IF',
      'DUP', 2, 'MOD', 'IF', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD', 'SWAP', 'ENDIF',
      1, 'RSHIFTNUM', 'IF', 'OVER', 'DUP', 'MUL', P, 'MOD', 'MUL', P, 'MOD', 'ENDIF',
    'ELSE', 'DROP', 'ENDIF',
  ];
}

// =========================================================================
// Pure-JS Reference Evaluators (100% Bit-Exact with `l1_plonk.rs` & `outer_whir_plonk.rs`)
// =========================================================================

function sbox7EF(x) {
  const x2 = efSq(x);
  const x4 = efSq(x2);
  const x6 = efMul(x4, x2);
  return efMul(x6, x);
}

function applyMeEF(state) {
  for (let g = 0; g < 4; g++) {
    const b = 4 * g;
    const x0 = state[b], x1 = state[b + 1], x2 = state[b + 2], x3 = state[b + 3];
    const t01 = efAdd(x0, x1);
    const t23 = efAdd(x2, x3);
    const t0123 = efAdd(t01, t23);
    const t01123 = efAdd(t0123, x1);
    const t01233 = efAdd(t0123, x3);
    state[b] = efAdd(t01123, t01);
    state[b + 1] = efAdd(t01123, efAdd(x2, x2));
    state[b + 2] = efAdd(t01233, t23);
    state[b + 3] = efAdd(t01233, efAdd(x0, x0));
  }
  const s = [efZero(), efZero(), efZero(), efZero()];
  for (let g = 0; g < 4; g++) {
    for (let j = 0; j < 4; j++) s[j] = efAdd(s[j], state[4 * g + j]);
  }
  for (let g = 0; g < 4; g++) {
    for (let j = 0; j < 4; j++) state[4 * g + j] = efAdd(state[4 * g + j], s[j]);
  }
}

function applyMiEF(state) {
  let sum = state[0];
  for (let i = 1; i < 16; i++) sum = efAdd(sum, state[i]);
  state[0] = efSub(sum, efAdd(state[0], state[0]));
  state[1] = efAdd(state[1], sum);
  for (let i = 2; i < 16; i++) {
    state[i] = efAdd(efScale(state[i], 1n << BigInt(i - 1)), sum);
  }
}

export function evalRowLo9JS(rZc) {
  let acc = efZero();
  for (let k = 0; k < 9; k++) {
    acc = efAdd(acc, efScale(rZc[k], 1n << BigInt(k)));
  }
  return acc;
}

/** Exact 160-constraint `L1_PLONK` AIR evaluator matching `l1_plonk.rs::eval_l1p_air` bit-for-bit. */
export function evalL1PlonkAirJS(w, wNext, p, rowLo9, alpha) {
  let acc = efZero();
  let ap = efOne();
  const pushC = (val) => {
    acc = efAdd(acc, efMul(ap, val));
    ap = efMul(ap, alpha);
  };
  const ONE = efOne();
  const qFr = p[7];
  const qPr13 = p[6];
  const qOther = efSub(efSub(ONE, qFr), qPr13);

  const b0 = w[28], b1 = w[29], b2 = w[30], b3 = w[31];
  const omB0 = efSub(ONE, b0);
  const omB1 = efSub(ONE, b1);
  const omB2 = efSub(ONE, b2);
  const omB3 = efSub(ONE, b3);

  // 1. Mode decode (5)
  const modeSum = efAdd(efAdd(efAdd(b0, efScale(b1, 2n)), efScale(b2, 4n)), efScale(b3, 8n));
  pushC(efMul(qOther, efSub(modeSum, p[5])));
  pushC(efMul(qOther, efMul(b0, omB0)));
  pushC(efMul(qOther, efMul(b1, omB1)));
  pushC(efMul(qOther, efMul(b2, omB2)));
  pushC(efMul(qOther, efMul(b3, omB3)));

  // Mode selectors
  const qLo = efMul(qOther, omB3);
  const qLoB20 = efMul(qLo, omB2);
  const qLoB21 = efMul(qLo, b2);
  const aux4 = p[4];
  const omAux4 = efSub(ONE, aux4);

  const mBf = efMul(efMul(qLoB20, omB1), omB0);
  const mIo = efMul(qLoB20, b0);
  const mIoReset = efMul(mIo, omAux4);
  const mIoMe = efMul(mIo, aux4);
  const mIoLoMe = efMul(mIoMe, omB1);
  const mIoHiMe = efMul(mIoMe, b1);
  const mSqz = efMul(efMul(efMul(qLoB20, b1), omB0), aux4);
  const qKeepS = efAdd(qLoB21, efMul(qLoB20, omB0));

  const mDmAdd = efMul(efMul(qLoB21, omB1), omB0);
  const mEf = efMul(efMul(qLoB21, omB1), b0);
  const mUnpack = efMul(efMul(qLoB21, b1), omB0);
  const mLane = efMul(efMul(qLoB21, b1), b0);

  const qTbl = efMul(efMul(qOther, b3), omB2);
  const qHiB21 = efMul(efMul(qOther, b3), b2);
  const qU11OrPub = efMul(qHiB21, omB1);
  const qConstOrPad = efMul(qHiB21, b1);
  const mConst = efMul(qConstOrPad, omB0);

  // 2. Group A (10 + 16 = 26)
  let fSum = efZero(), fIdxSum = efZero();
  for (let k = 0; k < 8; k++) {
    const fk = w[16 + k];
    fSum = efAdd(fSum, fk);
    fIdxSum = efAdd(fIdxSum, efScale(fk, BigInt(k)));
    pushC(efMul(qFr, efMul(fk, efSub(ONE, fk))));
  }
  pushC(efMul(qFr, efSub(fSum, ONE)));
  pushC(efMul(qFr, efSub(fIdxSum, p[0])));

  const qMeAll = efAdd(qFr, mIoMe);
  const tMe = new Array(16);
  for (let j = 0; j < 16; j++) {
    let rcJ = efZero();
    for (let k = 0; k < 4; k++) {
      rcJ = efAdd(rcJ, efScale(w[16 + k], RC_INIT[k][j]));
      rcJ = efAdd(rcJ, efScale(w[20 + k], RC_FINAL[k][j]));
    }
    const sb = sbox7EF(efAdd(w[j], rcJ));
    const sLoJ = j < 11 ? efAdd(w[j], w[16 + j]) : w[j];
    const sHiJ = j < 11 ? w[j] : (j < 15 ? w[16 + (j - 11)] : [DOMAIN_NODE_3, 0n, 0n]);
    tMe[j] = efAdd(efAdd(efMul(qFr, sb), efMul(mIoLoMe, sLoJ)), efMul(mIoHiMe, sHiJ));
  }
  applyMeEF(tMe);
  for (let j = 0; j < 16; j++) {
    pushC(efSub(efMul(qMeAll, wNext[j]), tMe[j]));
  }

  // 3. Group B (13 + 16 = 29)
  const pHi = p[0];
  const pLo = efSub(ONE, pHi);
  const s = w.slice(0, 16);
  for (let k = 0; k < 13; k++) {
    const yk = w[16 + k];
    const rcK = efAdd(efScale(pLo, RC_INT[k]), efScale(pHi, RC_INT[13 + k]));
    const sb = sbox7EF(efAdd(s[0], rcK));
    pushC(efMul(qPr13, efSub(yk, sb)));
    s[0] = yk;
    applyMiEF(s);
  }
  for (let j = 0; j < 16; j++) {
    pushC(efMul(qPr13, efSub(wNext[j], s[j])));
  }

  // 4. Group C (16 + 8 = 24)
  for (let j = 0; j < 11; j++) {
    pushC(efMul(mIoReset, efSub(wNext[j], efMul(omB1, w[16 + j]))));
  }
  for (let j = 0; j < 5; j++) {
    pushC(efMul(mIoReset, efSub(wNext[11 + j], efMul(b1, w[16 + j]))));
  }
  const t1 = w[20], t2 = w[21];
  const t0 = efSub(efSub(ONE, t1), t2);
  pushC(efMul(mIoHiMe, efMul(t1, efSub(ONE, t1))));
  pushC(efMul(mIoHiMe, efMul(t2, efSub(ONE, t2))));
  pushC(efMul(mIoHiMe, efMul(t1, t2)));
  for (let j = 0; j < 5; j++) {
    const ch0 = w[j];
    const ch1 = w[5 + j];
    const ch2 = j === 0 ? w[10] : w[15 + j];
    const cur = w[22 + j];
    const sel = efAdd(efAdd(efMul(t0, ch0), efMul(t1, ch1)), efMul(t2, ch2));
    pushC(efMul(mIoHiMe, efSub(sel, cur)));
  }

  // 5. Group D (12 + 16 = 28)
  for (let j = 0; j < 12; j++) pushC(efMul(mSqz, efSub(w[16 + j], w[j])));
  for (let j = 0; j < 16; j++) pushC(efMul(qKeepS, efSub(wNext[j], w[j])));

  // 6. Group E (3 + 3 + 6 = 12)
  const a = [w[16], w[17], w[18]];
  const b = [w[19], w[20], w[21]];
  const c = [w[22], w[23], w[24]];
  const d = [w[25], w[26], w[27]];
  const ab = [
    efAdd(efMul(a[0], b[0]), efScale(efAdd(efMul(a[1], b[2]), efMul(a[2], b[1])), W)),
    efAdd(efAdd(efMul(a[0], b[1]), efMul(a[1], b[0])), efScale(efMul(a[2], b[2]), W)),
    efAdd(efAdd(efMul(a[0], b[2]), efMul(a[1], b[1])), efMul(a[2], b[0])),
  ];
  for (let t = 0; t < 3; t++) pushC(efMul(mEf, efSub(d[t], efAdd(ab[t], c[t]))));
  const amb = [efSub(a[0], b[0]), efSub(a[1], b[1]), efSub(a[2], b[2])];
  const cAmb = [
    efAdd(efMul(c[0], amb[0]), efScale(efAdd(efMul(c[1], amb[2]), efMul(c[2], amb[1])), W)),
    efAdd(efAdd(efMul(c[0], amb[1]), efMul(c[1], amb[0])), efScale(efMul(c[2], amb[2]), W)),
    efAdd(efAdd(efMul(c[0], amb[2]), efMul(c[1], amb[1])), efMul(c[2], amb[0])),
  ];
  for (let t = 0; t < 3; t++) {
    pushC(efMul(mBf, efSub(d[t], efAdd(efAdd(a[t], b[t]), efMul(cAmb[t], aux4)))));
  }
  pushC(efMul(mDmAdd, efSub(a[0], efAdd(w[0], b[0]))));
  pushC(efMul(mDmAdd, efSub(a[1], efAdd(w[1], b[1]))));
  pushC(efMul(mDmAdd, efSub(a[2], efAdd(w[2], b[2]))));
  pushC(efMul(mDmAdd, efSub(d[0], efAdd(w[3], c[0]))));
  pushC(efMul(mDmAdd, efSub(d[1], efAdd(w[4], c[1]))));
  pushC(efMul(mDmAdd, d[2]));

  // 7. Group F (3)
  for (let t = 0; t < 3; t++) pushC(efMul(mLane, efSub(d[t], efAdd(efMul(a[t], b[t]), c[t]))));

  // 8. Group G (9)
  pushC(efMul(mUnpack, efSub(b[0], a[0])));
  pushC(efMul(mUnpack, efSub(c[0], a[1])));
  pushC(efMul(mUnpack, efSub(d[0], a[2])));
  pushC(efMul(mUnpack, b[1]));
  pushC(efMul(mUnpack, b[2]));
  pushC(efMul(mUnpack, c[1]));
  pushC(efMul(mUnpack, c[2]));
  pushC(efMul(mUnpack, d[1]));
  pushC(efMul(mUnpack, d[2]));

  // 9. Group H (6)
  for (let t = 0; t < 3; t++) pushC(efMul(mConst, efSub(d[t], p[t])));
  pushC(efMul(qConstOrPad, efSub(w[0], ONE)));
  pushC(efMul(qConstOrPad, efSub(efAdd(w[1], ONE), efScale(b0, 2n))));
  pushC(efMul(qConstOrPad, efSub(efAdd(w[2], ONE), efScale(b0, 2n))));

  // 10. Group I (6)
  for (let t = 0; t < 3; t++) pushC(efMul(qU11OrPub, efSub(d[t], a[t])));
  pushC(efMul(qU11OrPub, efAdd(w[0], efScale(omB0, 2n))));
  pushC(efMul(qU11OrPub, efSub(w[1], ONE)));
  pushC(efMul(qU11OrPub, efSub(w[2], ONE)));

  // 11. Group J (12)
  const r4 = efScale(rowLo9, 4n);
  for (let sIdx = 0; sIdx < 4; sIdx++) {
    const base = 16 + 3 * sIdx;
    const expected = efAddBase(r4, BigInt(sIdx));
    pushC(efMul(qTbl, efSub(w[base], expected)));
    pushC(efMul(qTbl, w[base + 1]));
    pushC(efMul(qTbl, w[base + 2]));
  }

  return acc;
}

/** Exact 4-frac GKR-LogUp leaf `(pLeaf, qLeaf)` matching `l1_plonk.rs::eval_l1p_leaf` bit-for-bit. */
export function evalL1PlonkLeafJS(w, p, beta, gamma) {
  const ONE = efOne();
  const g2 = efSq(gamma);
  const g3 = efMul(g2, gamma);
  const g4 = efMul(g3, gamma);

  const qOther = efSub(efSub(ONE, p[7]), p[6]);
  const b0 = w[28], b1 = w[29], b2 = w[30], b3 = w[31];
  const omB0 = efSub(ONE, b0);
  const omB1 = efSub(ONE, b1);
  const omB2 = efSub(ONE, b2);

  const tag = [
    efAdd(efAdd(ONE, b3), efMul(b3, b0)),
    efAdd(ONE, b3),
    efAdd(ONE, b3),
    efAdd(ONE, efMul(b3, omB2)),
  ];
  const b1OmB0 = efMul(b1, omB0);
  const f0 = efSub(
    efAdd(efScale(efMul(b1OmB0, omB2), 3n), efScale(efMul(efMul(b2, omB1), omB0), 2n)),
    ONE,
  );
  const f1 = efSub(efScale(b1OmB0, 2n), ONE);
  const f2 = f1;
  const f3Lo = efAdd(efSub(ONE, efScale(b0, 2n)), b1OmB0);
  const num = [
    efMul(qOther, efAdd(efMul(b3, w[0]), f0)),
    efMul(qOther, efAdd(efMul(b3, w[1]), f1)),
    efMul(qOther, efAdd(efMul(b3, w[2]), f2)),
    efMul(qOther, efAdd(efMul(b2, p[4]), efMul(omB2, efAdd(efMul(b3, w[3]), f3Lo)))),
  ];

  const den = new Array(4);
  for (let s = 0; s < 4; s++) {
    const base = 16 + 3 * s;
    const tup = efAdd(
      efAdd(efAdd(efAdd(tag[s], efMul(gamma, p[s])), efMul(g2, w[base])), efMul(g3, w[base + 1])),
      efMul(g4, w[base + 2]),
    );
    den[s] = efSub(beta, tup);
  }
  const d01 = efMul(den[0], den[1]);
  const d23 = efMul(den[2], den[3]);
  const qLeaf = efMul(d01, d23);
  const pLeaf = efAdd(
    efMul(efAdd(efMul(num[0], den[1]), efMul(num[1], den[0])), d23),
    efMul(efAdd(efMul(num[2], den[3]), efMul(num[3], den[2])), d01),
  );
  return {pLeaf, qLeaf};
}

/** Exact combined Zerocheck integrand matching `l1_plonk.rs::eval_l1p_combined` bit-for-bit. */
export function evalL1PlonkCombinedJS(w, wNext, p, rZc, eqTau, eqLeaf, alpha, alphaLu, beta, gamma, lamLu) {
  const rowLo9 = evalRowLo9JS(rZc);
  const air = evalL1PlonkAirJS(w, wNext, p, rowLo9, alpha);
  const {pLeaf, qLeaf} = evalL1PlonkLeafJS(w, p, beta, gamma);
  return efAdd(
    efMul(eqTau, air),
    efMul(alphaLu, efMul(eqLeaf, efAdd(pLeaf, efMul(lamLu, qLeaf)))),
  );
}

/** Exact Column-LSB initial WHIR weight `w0(z)` matching `outer_whir_plonk.rs::eval_w0_plonk` bit-for-bit (supports both 32K and 64K!). */
export function evalW0PlonkJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const mW = rZc.length + L1P_LOG_COLS_W;
  if (z.length !== mW || rSh.length !== rZc.length) {
    throw new Error(`evalW0PlonkJS: z.length=${z.length} != ${mW} (rZc=${rZc.length}, rSh=${rSh.length})`);
  }
  const ONE = efOne();
  const zRow = z.slice(L1P_LOG_COLS_W, mW);

  let colWGamma = ONE, gp = gammaCol;
  for (let b = 0; b < L1P_LOG_COLS_W; b++) {
    const zb = z[b];
    colWGamma = efMul(colWGamma, efAdd(efSub(ONE, zb), efMul(gp, zb)));
    if (b + 1 < L1P_LOG_COLS_W) gp = efSq(gp);
  }

  let colWBeta = efSub(ONE, z[L1P_LOG_COLS_W - 1]), bp = betaSh;
  for (let b = 0; b < L1P_LOG_NEXT_W; b++) {
    const zb = z[b];
    colWBeta = efMul(colWBeta, efAdd(efSub(ONE, zb), efMul(bp, zb)));
    if (b + 1 < L1P_LOG_NEXT_W) bp = efSq(bp);
  }

  return efAdd(
    efMul(evalEqJS(rZc, zRow), colWGamma),
    efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta)),
  );
}

/** Exact base-field coset fold for `Tree_w` (`k=5, logN=30`) or `Tree_pre` (`k=3, logN=28`). */
export function foldLeafBasePlonkJS(leafBytes, leafIdx, logN, alphas) {
  const k = alphas.length;
  const n = 1 << k;
  const wNInv = fInv(twoAdicGen(logN));
  let yBaseInv = fPow(wNInv, leafIdx);
  const wKInv = fInv(twoAdicGen(k));
  const halfA0 = efScale(alphas[0], fMul(INV_2, yBaseInv));
  const cur = new Array(n >> 1);
  for (let m = 0; m < (n >> 1); m++) {
    const v0 = readU64le(leafBytes, 16 * m);
    const v1 = readU64le(leafBytes, 16 * m + 8);
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(wKInv, bitrev(m, k - 1));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  yBaseInv = fMul(yBaseInv, yBaseInv);
  for (let s = 1; s < k; s++) {
    const pairs = 1 << (k - 1 - s);
    const wInv = fInv(twoAdicGen(k - s));
    const halfAs = efScale(alphas[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, k - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

export function foldLeafBaseK3PlonkJS(leafBytes, leafIdx, alphas3) {
  return foldLeafBasePlonkJS(leafBytes, leafIdx, PLONK_LOG_N_PRE, alphas3);
}

export function foldLeafEFPlonkJS(leafBytes, leafIdx, logN, alphas) {
  const k = alphas.length;
  const n = 1 << k;
  const wNInv = fInv(twoAdicGen(logN));
  let yBaseInv = fPow(wNInv, leafIdx);
  const cur = Array.from({length: n}, (_, i) => readEF(leafBytes, 24 * i));
  for (let s = 0; s < k; s++) {
    const pairs = 1 << (k - 1 - s);
    const wInv = fInv(twoAdicGen(k - s));
    const halfAs = efScale(alphas[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, k - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

/** Reference `FINAL_EVAL(128)`: returns `{uPow127, val}` where `val = sum_{i=0}^{127} c_i * u^(127-i)`. */
export function evalFinalPoly128RevJS(coeffs128, u) {
  if (coeffs128.length !== PLONK_FINAL_LEN) {
    throw new Error(`evalFinalPoly128RevJS: expected ${PLONK_FINAL_LEN} coeffs`);
  }
  let acc = efZero();
  for (let i = 0; i < PLONK_FINAL_LEN; i++) {
    acc = efAdd(efScale(acc, u), coeffs128[i]);
  }
  return {uPow127: fPow(u, PLONK_FINAL_LEN - 1), val: acc};
}

// =========================================================================
// Independent Binary Parser + Verifier for `outer_proof.bin` (`outer_whir_plonk.rs`)
// =========================================================================

class PlonkTranscript {
  constructor(domHdr) {
    this.st = sha256(domHdr);
  }
  observe(bytes) {
    this.st = sha256(this.st, B0, bytes);
  }
  squeezeEF() {
    for (;;) {
      this.st = sha256(this.st, Uint8Array.of(1));
      const v0 = readU64le(this.st, 0);
      const v1 = readU64le(this.st, 8);
      const v2 = readU64le(this.st, 16);
      if (v0 < P && v1 < P && v2 < P) return [v0, v1, v2];
    }
  }
  verifyPow(bits, nonceBytes) {
    if (bits === 0) return;
    const h = sha256(this.st, Uint8Array.of(3), nonceBytes);
    const thresh = (1 << (32 - bits)) >>> 0;
    const v = readU32le(h, 0);
    if (v >= thresh) throw new Error(`PoW failed: ${v} >= ${thresh} (bits=${bits})`);
    this.st = h;
  }
  squeezeQueries(count, mask) {
    const out = [];
    const base = this.st;
    let last = base;
    let blk = 0;
    while (out.length < count) {
      const h = sha256(base, Uint8Array.of(2, blk++));
      last = h;
      for (let j = 0; j < 8 && out.length < count; j++) {
        out.push((readU32le(h, 4 * j) & mask) >>> 0);
      }
    }
    this.st = last;
    return out;
  }
}

function readEFChecked(buf, off) {
  const v0 = readU64le(buf, off);
  const v1 = readU64le(buf, off + 8);
  const v2 = readU64le(buf, off + 16);
  if (v0 >= P || v1 >= P || v2 >= P) {
    throw new Error(`non-canonical EF limb >= P at offset ${off}`);
  }
  return [v0, v1, v2];
}

function readFChecked(buf, off) {
  const v = readU64le(buf, off);
  if (v >= P) throw new Error(`non-canonical F >= P at offset ${off}`);
  return v;
}

/**
 * Parse and independently verify a real Rust `outer_proof.bin` (`OuterPlonkProof::to_bytes`),
 * parameterized by `logRows` (`15` for 32K 1-tx, `16` for 64K 2-tx IVC), returning all
 * intermediate transcript challenges, sliced proof segments, and Merkle openings.
 */
export function parseOuterPlonkProof(proofBytes, rtPre, pubStmtBytes, cfg, logRows = 15) {
  const p = logRows === 16 ? PLONK64_PARAMS : PLONK32_PARAMS;
  const buf = Uint8Array.from(proofBytes);
  const gkrGeo = gkr4Geometry(p.logRows);
  let pos = 0;
  const take = (n) => {
    if (pos + n > buf.length) throw new Error(`parseOuterPlonkProof(${p.logRows}): truncated at ${pos} (need ${n})`);
    const s = buf.subarray(pos, pos + n);
    pos += n;
    return s;
  };
  const takeU16 = () => {
    const s = take(2);
    return s[0] | (s[1] << 8);
  };

  const rtW = take(32);
  const gkr4Bytes = take(gkrGeo.proofBytes);

  const domHdr = domainHeaderPlonk(cfg, p.logRows);
  const tr = new PlonkTranscript(domHdr);
  tr.observe(rtPre);
  tr.observe(rtW);
  const stGkrInit = Uint8Array.from(tr.st);

  // 1. GKR4-LogUp (`logLeaves = p.logRows`)
  const gkrV = verifyGkr4JS(p.logRows, gkr4Bytes, pubStmtBytes, stGkrInit);
  const trPeek = new PlonkTranscript(domHdr);
  trPeek.st = Uint8Array.from(stGkrInit);
  trPeek.observe(pubStmtBytes);
  const gammaLu = trPeek.squeezeEF();
  const betaLu = trPeek.squeezeEF();
  const gammaAir = betaLu;
  const betaAir = efNeg(efAddBase(gammaLu, 1n));
  const lamAir = efNeg(gkrV.lamFinal);
  tr.st = Uint8Array.from(gkrV.stFinal);

  // 2. Zerocheck (`p.logRows` rounds deg-9)
  const alphaAir = tr.squeezeEF();
  const alphaLu = tr.squeezeEF();
  const tauZc = Array.from({length: p.logRows}, () => tr.squeezeEF());

  const zcStart = pos;
  let zcClaim = efMul(alphaLu, efNeg(gkrV.finalClaim));
  const rZc = [];
  for (let rd = 0; rd < p.logRows; rd++) {
    const msg = take(L1P_DEG_ZC * 24);
    tr.observe(msg);
    const send = Array.from({length: L1P_DEG_ZC}, (_, i) => readEFChecked(msg, i * 24));
    let c1 = efSub(zcClaim, efAdd(send[0], send[0]));
    for (let i = 1; i < L1P_DEG_ZC; i++) c1 = efSub(c1, send[i]);
    const ri = tr.squeezeEF();
    rZc.push(ri);
    zcClaim = evalPolyEF([send[0], c1, ...send.slice(1)], ri);
  }
  const zcBytes = buf.subarray(zcStart, pos);

  const outEvals = take(PLONK_OUT_EVALS_BYTES);
  tr.observe(outEvals);
  const wEval = Array.from({length: L1P_N_COLS_W}, (_, i) => readEFChecked(outEvals, i * 24));
  const pEval = Array.from({length: L1P_N_COLS_P}, (_, i) => readEFChecked(outEvals, (L1P_N_COLS_W + i) * 24));
  const wNextEval = Array.from({length: L1P_N_NEXT_W}, (_, i) => readEFChecked(outEvals, (L1P_N_COLS_W + L1P_N_COLS_P + i) * 24));

  const eqTau = evalEqJS(tauZc, rZc);
  const eqLeaf = evalEqJS(gkrV.rLeaf, rZc);
  const rowLo9 = evalRowLo9JS(rZc);
  const airEval = evalL1PlonkAirJS(wEval, wNextEval, pEval, rowLo9, alphaAir);
  const {pLeaf: pLeafEval, qLeaf: qLeafEval} = evalL1PlonkLeafJS(wEval, pEval, betaAir, gammaAir);
  const leafEqComb = efMul(eqLeaf, efAdd(pLeafEval, efMul(lamAir, qLeafEval)));
  const zcCombined = efAdd(efMul(eqTau, airEval), efMul(alphaLu, leafEqComb));
  if (!efEq(zcCombined, zcClaim)) {
    throw new Error('parseOuterPlonkProof: Zerocheck terminal check failed');
  }

  // 3. Shift Sumcheck (`p.logRows` rounds deg-2)
  const betaSh = tr.squeezeEF();
  const sigmaNext = evalPolyEF(wNextEval, betaSh);
  let shClaim = sigmaNext;
  const shStart = pos;
  const rSh = [];
  for (let rd = 0; rd < p.logRows; rd++) {
    const msg = take(48);
    tr.observe(msg);
    const c0 = readEFChecked(msg, 0);
    const c2 = readEFChecked(msg, 24);
    const c1 = efSub(efSub(shClaim, efAdd(c0, c0)), c2);
    const ri = tr.squeezeEF();
    rSh.push(ri);
    shClaim = evalPolyEF([c0, c1, c2], ri);
  }
  const sigmaShiftBytes = take(48);
  const sigmaShift = readEFChecked(sigmaShiftBytes, 0);
  const sigmaShiftPre = readEFChecked(sigmaShiftBytes, 24);
  tr.observe(sigmaShiftBytes);
  const shBytes = buf.subarray(shStart, pos);

  const tVal = evalShiftTJS(rZc, rSh);
  if (!efEq(efMul(sigmaShift, tVal), shClaim)) {
    throw new Error('parseOuterPlonkProof: Shift sumcheck terminal check failed');
  }

  // 4. Initial 2-Tree Batched WHIR Claim
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();
  const betaPre = tr.squeezeEF();
  const sigmaColW = evalPolyEF(wEval, gammaCol);
  const sigmaColP = evalPolyEF(pEval, gammaCol);
  const wPart = efAdd(sigmaColW, efMul(eta, sigmaShift));
  const pPart = efAdd(sigmaColP, efMul(eta, sigmaShiftPre));
  let whirClaim = efAdd(wPart, efMul(betaPre, pPart));

  // 5. WHIR Round 0 (`K_w = 5`, fold PoW at `s == 0`)
  const r0Start = pos;
  const alphas0 = [];
  for (let s = 0; s < p.kW; s++) {
    const msg = take(48);
    tr.observe(msg);
    if (s === 0 && cfg.foldPow[0] > 0) tr.verifyPow(cfg.foldPow[0], take(8));
    const c0 = readEFChecked(msg, 0);
    const c2 = readEFChecked(msg, 24);
    const c1 = efSub(efSub(whirClaim, efAdd(c0, c0)), c2);
    const a = tr.squeezeEF();
    alphas0.push(a);
    whirClaim = evalPolyEF([c0, c1, c2], a);
  }
  const rt1 = take(32);
  tr.observe(rt1);
  const zOod0 = tr.squeezeEF();
  const yOod0Bytes = take(24);
  const yOod0 = readEFChecked(yOod0Bytes, 0);
  tr.observe(yOod0Bytes);
  if (cfg.queryPow[0] > 0) tr.verifyPow(cfg.queryPow[0], take(8));
  const q0Raw = tr.squeezeQueries(p.q0, ((1 << p.tree0H) - 1) >>> 0);
  const q0Unique = Array.from(new Set(q0Raw)).sort((a, b) => a - b);
  const gamma0 = tr.squeezeEF();
  const r0Bytes = buf.subarray(r0Start, pos);

  // 6. WHIR Round 1 (`K1 = 4`, fold PoW at `s == 0`)
  const r1Start = pos;
  const alphas1 = [];
  const r1ScMsgs = [];
  for (let s = 0; s < p.k1; s++) {
    const msg = take(48);
    tr.observe(msg);
    if (s === 0 && cfg.foldPow[1] > 0) tr.verifyPow(cfg.foldPow[1], take(8));
    const c0 = readEFChecked(msg, 0);
    const c2 = readEFChecked(msg, 24);
    const a = tr.squeezeEF();
    alphas1.push(a);
    r1ScMsgs.push([c0, c2, a]);
  }
  const rt2 = take(32);
  tr.observe(rt2);
  const zOod1 = tr.squeezeEF();
  const yOod1Bytes = take(24);
  const yOod1 = readEFChecked(yOod1Bytes, 0);
  tr.observe(yOod1Bytes);
  if (cfg.queryPow[1] > 0) tr.verifyPow(cfg.queryPow[1], take(8));
  const q1Raw = tr.squeezeQueries(p.q1, ((1 << p.tree1H) - 1) >>> 0);
  const q1Unique = Array.from(new Set(q1Raw)).sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();
  const r1Bytes = buf.subarray(r1Start, pos);

  // 7. WHIR Round 2 (`K2 = 4`) + `a_final` (`2^{mFinal}` EFs) + Final SC (`mFinal` rounds) + `q2_pow`
  const r2Start = pos;
  const alphas2 = [];
  const r2ScMsgs = [];
  for (let s = 0; s < p.k2; s++) {
    const msg = take(48);
    tr.observe(msg);
    if (s === 0 && cfg.foldPow[2] > 0) tr.verifyPow(cfg.foldPow[2], take(8));
    const c0 = readEFChecked(msg, 0);
    const c2 = readEFChecked(msg, 24);
    const a = tr.squeezeEF();
    alphas2.push(a);
    r2ScMsgs.push([c0, c2, a]);
  }
  const r2PreBytes = buf.subarray(r2Start, pos);

  const aFinalBytes = take(p.finalPolyBytes);
  const aFinal = Array.from({length: p.finalLen}, (_, i) => readEFChecked(aFinalBytes, i * 24));
  tr.observe(aFinalBytes);

  const finStart = pos;
  const alphasFin = [];
  const finScMsgs = [];
  for (let s = 0; s < p.mFinal; s++) {
    const msg = take(48);
    tr.observe(msg);
    const c0 = readEFChecked(msg, 0);
    const c2 = readEFChecked(msg, 24);
    const a = tr.squeezeEF();
    alphasFin.push(a);
    finScMsgs.push([c0, c2, a]);
  }
  if (cfg.queryPow[2] > 0) tr.verifyPow(cfg.queryPow[2], take(8));
  const q2Raw = tr.squeezeQueries(p.q2, ((1 << p.tree2H) - 1) >>> 0);
  const q2Unique = Array.from(new Set(q2Raw)).sort((a, b) => a - b);
  const finBytes = buf.subarray(finStart, pos);

  // 8. Merkle Openings (`Tree_w`, `Tree_pre`, `Tree1`, `Tree2`)
  const t0WLeaves = q0Unique.map((idx) => {
    const raw = take(p.leafWBytes);
    for (let i = 0; i < p.leafWElems; i++) readFChecked(raw, i * 8);
    return {
      idx,
      raw,
      hash: sha256(raw),
      folded: foldLeafBasePlonkJS(raw, idx, p.logNW, alphas0),
    };
  });
  const nSibW = takeU16();
  const sibW = Array.from({length: nSibW}, () => take(32));

  const t0PLeaves = q0Unique.map((idx) => {
    const raw = take(p.leafPreBytes);
    for (let i = 0; i < p.leafPreElems; i++) readFChecked(raw, i * 8);
    return {
      idx,
      raw,
      hash: sha256(raw),
      folded: foldLeafBasePlonkJS(raw, idx, p.logNPre, alphas0.slice(0, p.kPre)),
    };
  });
  const nSibP = takeU16();
  const sibP = Array.from({length: nSibP}, () => take(32));

  const t1Leaves = q1Unique.map((idx) => {
    const raw = take(p.leaf1Bytes);
    for (let i = 0; i < p.leaf1Elems; i++) readEFChecked(raw, i * 24);
    return {
      idx,
      raw,
      hash: sha256(raw),
      folded: foldLeafEFPlonkJS(raw, idx, p.logN1, alphas1),
    };
  });
  const nSib1 = takeU16();
  const sib1 = Array.from({length: nSib1}, () => take(32));

  const t2Leaves = q2Unique.map((idx) => {
    const raw = take(p.leaf2Bytes);
    for (let i = 0; i < p.leaf2Elems; i++) readEFChecked(raw, i * 24);
    return {
      idx,
      raw,
      hash: sha256(raw),
      folded: foldLeafEFPlonkJS(raw, idx, p.logN2, alphas2),
    };
  });
  const nSib2 = takeU16();
  const sib2 = Array.from({length: nSib2}, () => take(32));

  if (pos !== buf.length) {
    throw new Error(`parseOuterPlonkProof: trailing bytes ${buf.length - pos}`);
  }

  // Finish WHIR claim verification now that openings are loaded!
  const scalePre = efMul(betaPre, efMul(efSub(efOne(), alphas0[3]), efSub(efOne(), alphas0[4])));
  whirClaim = efAdd(whirClaim, efMul(gamma0, yOod0));
  let gp0 = efSq(gamma0);
  for (let j = 0; j < q0Unique.length; j++) {
    const comb = efAdd(t0WLeaves[j].folded, efMul(scalePre, t0PLeaves[j].folded));
    whirClaim = efAdd(whirClaim, efMul(gp0, comb));
    gp0 = efMul(gp0, gamma0);
  }
  for (const [c0, c2, a] of r1ScMsgs) {
    const c1 = efSub(efSub(whirClaim, efAdd(c0, c0)), c2);
    whirClaim = evalPolyEF([c0, c1, c2], a);
  }
  whirClaim = efAdd(whirClaim, efMul(gamma1, yOod1));
  let gp1 = efSq(gamma1);
  for (let j = 0; j < q1Unique.length; j++) {
    whirClaim = efAdd(whirClaim, efMul(gp1, t1Leaves[j].folded));
    gp1 = efMul(gp1, gamma1);
  }
  for (const [c0, c2, a] of r2ScMsgs) {
    const c1 = efSub(efSub(whirClaim, efAdd(c0, c0)), c2);
    whirClaim = evalPolyEF([c0, c1, c2], a);
  }
  for (const [c0, c2, a] of finScMsgs) {
    const c1 = efSub(efSub(whirClaim, efAdd(c0, c0)), c2);
    whirClaim = evalPolyEF([c0, c1, c2], a);
  }

  // Verify Tree2 folds == a_final(u_j) for BOTH 32K (logRows=15) AND 64K (logRows=16)!
  for (let j = 0; j < q2Unique.length; j++) {
    const uJ = fPow(p.wT2, q2Unique[j]);
    let ev = efZero(), up = 1n;
    for (let i = 0; i < p.finalLen; i++) {
      ev = efAdd(ev, efScale(aFinal[i], up));
      up = fMul(up, uJ);
    }
    if (!efEq(t2Leaves[j].folded, ev)) {
      throw new Error(`parseOuterPlonkProof: Tree2 fold != a_final(u_j) at query ${j}`);
    }
  }

  // Terminal WHIR check
  const zFull = [...alphas0, ...alphas1, ...alphas2, ...alphasFin];
  const z1 = zFull.slice(p.kW);
  const z2 = zFull.slice(p.kW + p.k1);
  const w0Eval = evalW0PlonkJS(zFull, rZc, rSh, gammaCol, betaSh, eta);
  let wFinal = w0Eval;
  wFinal = efAdd(wFinal, efMul(gamma0, evalEqJS(powVecEF(zOod0, p.m1), z1)));
  let wgp0 = efSq(gamma0);
  for (const idx of q0Unique) {
    wFinal = efAdd(wFinal, efMul(wgp0, evalEqJS(powVecBase(fPow(p.wT0, idx), p.m1), z1)));
    wgp0 = efMul(wgp0, gamma0);
  }
  wFinal = efAdd(wFinal, efMul(gamma1, evalEqJS(powVecEF(zOod1, p.m2), z2)));
  let wgp1 = efSq(gamma1);
  for (const idx of q1Unique) {
    wFinal = efAdd(wFinal, efMul(wgp1, evalEqJS(powVecBase(fPow(p.wT1, idx), p.m2), z2)));
    wgp1 = efMul(wgp1, gamma1);
  }
  const fFinal = evalFinalMleJS(aFinalBytes, alphasFin);
  if (!efEq(efMul(wFinal, fFinal), whirClaim)) {
    throw new Error('parseOuterPlonkProof: WHIR terminal check failed');
  }

  // Compact `proofHead` (WITHOUT `gkr4Bytes`, `outEvals`, and `aFinalBytes` — each placed cleanly on its own input!)
  const proofHead = Uint8Array.from(Buffer.concat([
    rtW, zcBytes, shBytes, r0Bytes, r1Bytes, r2PreBytes, finBytes,
  ]));

  return {
    rtW, rt1, rt2, gkr4Bytes, proofHead, outEvals, aFinalBytes, aFinal,
    stGkrInit, gkrV, gammaLu, betaLu, gammaAir, betaAir, lamAir,
    alphaAir, alphaLu, tauZc, rZc, rowLo9, airEval, pLeafEval, qLeafEval, leafEqComb, zcCombined,
    betaSh, sigmaNext, rSh, sigmaShift, sigmaShiftPre, tVal,
    gammaCol, eta, betaPre, sigmaColW, sigmaColP, scalePre,
    alphas0, alphas1, alphas2, alphasFin, zFull, z1, z2,
    zOod0, yOod0, q0Raw, q0Unique, gamma0,
    zOod1, yOod1, q1Raw, q1Unique, gamma1,
    q2Raw, q2Unique,
    t0WLeaves, sibW, t0PLeaves, sibP, t1Leaves, sib1, t2Leaves, sib2,
    w0Eval, wFinal, fFinal, whirClaim,
  };
}

export function parseOuterPlonk64KProof(proofBytes, rtPre, pubStmtBytes, cfg) {
  return parseOuterPlonkProof(proofBytes, rtPre, pubStmtBytes, cfg, 16);
}

// =========================================================================
// CashVM Helpers for `L1_PLONK` WHIR Kernels (`FOLD_T0_BASE_K3`, `EVAL_W0_PLONK`, `FINAL_EVAL(128)`)
// =========================================================================

function rotToSignedShift(x) {
  for (let s = 0; s < 96; s++) {
    const p2 = (1n << BigInt(s)) % P;
    if (p2 === x) return {s, neg: false};
    if ((P - p2) % P === x) return {s, neg: true};
  }
  throw new Error('rotToSignedShift: not ±2^s mod P: ' + x);
}

function rotToNegShift(x) {
  const {s, neg} = rotToSignedShift(x);
  return neg ? s : (s === 0 ? 96 : s + 96);
}

const QSH_LIST_K3 = Array.from({length: 2}, (_, idx) => {
  const k = 1 - idx;
  return [rotToNegShift(ROTS[2][k]), rotToNegShift(ROTS[3][2 * k + 1]), rotToNegShift(ROTS[3][2 * k])];
});

/**
 * Build `FOLD_T0_BASE_K3` body (`Tree_pre`: `8` base elems = `64 B` leaf, `k_pre = 3`):
 *   Stack in:  [a0_pk(6), a1_pk(5), R2_0(4), R2_1(3), R2_2(2), leaf_64B(1), ybi(0)]
 *   Stack out: [a0_pk(5), a1_pk(4), R2_0(3), R2_1(2), R2_2(1), folded_unscaled_pk(0)]
 *   Caller scales output by `INV_8` (exact match to `foldLeafBaseK3PlonkJS`!).
 */
export function buildFoldT0BaseK3Ops(F = (x) => x) {
  const {s: s0, neg: neg0} = rotToSignedShift(ROTS[1][0]);
  return [
    'DUP', 'DUP', 'MUL', P, 'MOD',                    // [..., leaf(2), ybi(1), ybi2(0)]
    'DUP', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK',      // alt: [ybi4]
    6, 'PICK', 'MUL', F(BASE_FN.CANON17), 'INVOKE',   // s1 = CANON17(ybi2 * a1)
    'SWAP', 7, 'PICK', 'MUL', F(BASE_FN.CANON17), 'INVOKE', // s0 = CANON17(ybi * a0)
    'SWAP', '2DUP', F(BASE_FN.MULE_PK), 'INVOKE',     // [..., leaf(3), s0(2), s1(1), s01(0)]
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',         // alt top->bot: [s0, s1, s01, ybi4]
    32, 'SPLIT',                                      // [..., chunk0(1), chunk1(0)]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',   // [..., chunk0(4), chunk1(3), s0(2), s1(1), s01(0)]
    ...QSH_LIST_K3.flatMap(([sh1, sh2, sh0]) => [
      sh1, sh2, sh0, 6, 'ROLL', F(BASE_FN.QUAD_STEP), 'INVOKE', 'TOALTSTACK',
    ]),
    '2DROP', 'DROP',                                  // drop s0, s1, s01
    'FROMALTSTACK', 'FROMALTSTACK',                   // [a0, a1, R2_0, R2_1, R2_2, q0, q1]
    // 1-pair final level (`ord = 1, pairs = 1, rOff = 2`)
    'FROMALTSTACK', 5, 'PICK', 5, 'PICK', 5, 'PICK',
    3, 'PICK', ...(s0 === 0 ? [] : [s0, 'LSHIFTNUM', P, 'MOD']),
    ...(neg0 ? [5, 'ROLL', 6, 'ROLL'] : [6, 'ROLL', 6, 'ROLL']),
    F(BASE_FN.PAIRK), 'INVOKE',
    'TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK',
  ];
}

/**
 * Build `EVAL_W0_PLONK` body (Column-LSB `M_w = 20`: `z_col = z[0..5]`, `z_row = z[5..20]`):
 *   Stack in:  [z_480B(5), r_zc_360B(4), r_sh_360B(3), gamma_col_24B(2), beta_sh_24B(1), eta_24B(0)]
 *   Stack out: [w0_0, w0_1, w0_2]
 */
export function buildEvalW0PlonkOps(F = (x) => x) {
  const sb = new StackBuilder(['z', 'rzc', 'rsh', 'gcol', 'bsh', 'eta']);
  const colWLoop = [
    'BEGIN',
      'ROT', 24, 'SPLIT', 'TOALTSTACK',
      F(BASE_HFN.UNP_PK_CANON), 'INVOKE',
      'DUP', 2, 'PICK', F(BASE_FN.MULE_PK), 'INVOKE', 'SWAP', 'SUB', F(BASE_FN.P_PK), 'INVOKE', 'ADD', '1ADD',
      'ROT', F(BASE_FN.MULE_PK), 'INVOKE', 'SWAP',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'IF',
        'ROT', 'ROT', 'DUP', F(BASE_FN.MULE_PK), 'INVOKE', 0,
      'ELSE',
        '2DROP', 1,
      'ENDIF',
    'UNTIL',
  ];

  // 1. col_w_gamma = prod_{b=0..4} (1 - z[b] + gp * z[b])
  sb.pick('z'); sb.op(1, null, L1P_LOG_COLS_W * 24, 'SPLIT', 'DROP');
  sb.push(null, 1);
  sb.pick('gcol'); sb.op(1, null, F(BASE_HFN.UNP_PK_CANON), 'INVOKE');
  sb.op(3, 'cwG', ...colWLoop);

  // 2. col_w_beta = (1 - z[4]) * prod_{b=0..3} (1 - z[b] + bp * z[b])
  sb.pick('z'); sb.op(1, null, L1P_LOG_NEXT_W * 24, 'SPLIT', 'DROP');
  sb.pick('z'); sb.op(1, null, (L1P_LOG_COLS_W - 1) * 24, F(BASE_HFN.GET_PK17), 'INVOKE', F(BASE_HFN.ONE_M_PK), 'INVOKE');
  sb.pick('bsh'); sb.op(1, null, F(BASE_HFN.UNP_PK_CANON), 'INVOKE');
  sb.op(3, 'cwB', ...colWLoop);

  // 3. w0 = eq(r_zc, z[5..20]) * cwG + eta * eq(r_sh, z[5..20]) * cwB
  sb.pick('z'); sb.op(1, 'zRow', L1P_LOG_COLS_W * 24, 'SPLIT', 'NIP');
  sb.pick('rzc'); sb.pick('zRow');
  sb.op(2, null, F(BASE_FN.EVAL_EQ), 'INVOKE');
  sb.roll('cwG'); sb.op(2, 't1', F(BASE_HFN.MULE_RAW), 'INVOKE');

  sb.pick('rsh'); sb.roll('zRow');
  sb.op(2, null, F(BASE_FN.EVAL_EQ), 'INVOKE');
  sb.roll('cwB'); sb.op(2, null, F(BASE_FN.MULE_PK), 'INVOKE');
  sb.pick('eta'); sb.op(1, null, F(BASE_HFN.UNP_PK_CANON), 'INVOKE');
  sb.op(2, null, F(BASE_HFN.MULE_RAW), 'INVOKE');
  sb.roll('t1'); sb.op(2, ['w0', 'w1', 'w2'], 'ADD', F(BASE_FN.CANON17), 'INVOKE', F(BASE_FN.UNPK_SK), 'INVOKE');

  sb.op(3, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
  sb.dropTop(sb.frame.length);
  sb.emit('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
  return sb.finish();
}

/** `PACK_FP_128`: `[a_final_3072B] -> [c_0..c_127]` (reuses `PACK_FP_64` twice!). */
export function buildPackFp128Ops(packFp64Id) {
  return [
    1536, 'SPLIT', 'TOALTSTACK',
    packFp64Id, 'INVOKE',
    'FROMALTSTACK', packFp64Id, 'INVOKE',
  ];
}

function emitUPow127Tail(GH) {
  if (GH === 8) {
    // Stack top: [u^1, ..., u^7, u^8] -> computes u^127 = u^64*u^32*u^16*u^8*u^7, drops u^1..u^6
    return [
      'DUP', 'DUP', 'MUL', P, 'MOD', // u^16
      'DUP', 'DUP', 'MUL', P, 'MOD', // u^32
      'DUP', 'DUP', 'MUL', P, 'MOD', // u^64
      'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      '2DROP', '2DROP', '2DROP',
    ];
  }
  if (GH === 16) {
    // Stack top: [u^1, ..., u^15, u^16] -> computes u^127 = u^64*u^32*u^16*u^15, drops u^1..u^14
    return [
      'DUP', 'DUP', 'MUL', P, 'MOD', // u^32
      'DUP', 'DUP', 'MUL', P, 'MOD', // u^64
      'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      ...Array.from({length: 7}, () => '2DROP'),
    ];
  }
  if (GH === 32) {
    // Stack top: [u^1, ..., u^31, u^32] -> computes u^127 = u^64*u^32*u^31, drops u^1..u^30
    return [
      'DUP', 'DUP', 'MUL', P, 'MOD', // u^64
      'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      ...Array.from({length: 15}, () => '2DROP'),
    ];
  }
  throw new Error(`emitUPow127Tail: unsupported GH=${GH}`);
}

/**
 * `FINAL_EVAL(128)` (`m_fin = 7`, `128` EFs = `3,072 B`, `u^127`):
 *   Stack in:  [c_0..c_127, u]
 *   Stack out: [c_0..c_127, u^127, v0, v1, v2]
 */
export function buildFinalEval128Ops(F = (x) => x, variant = 'looped8') {
  const GH = variant === 'looped32' ? 32 : (variant === 'looped16' ? 16 : 8);
  const body = [
    'DUP', GH - 1, 'TOALTSTACK',
    'BEGIN',
      'OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'DROP',
  ];
  // Stack: [c_0..c_127, u^1..u^GH] -> push base = 130 (depth of c_{GH-1} with [base, acc] on top), acc = 0
  body.push(PLONK_FINAL_LEN + 2, 0);
  body.push('BEGIN');
    body.push(2, 'PICK', 'MUL', 'OVER', 'PICK', 'ADD');
    for (let j = 1; j < GH; j++) {
      body.push('OVER', ...(j === 1 ? ['1ADD'] : [j, 'ADD']), 'PICK', GH + 3 - j, 'PICK', 'MUL', 'ADD');
    }
    body.push('SWAP', GH, 'SUB', 'SWAP');
    body.push('OVER', 2, 'NUMEQUAL', 'IF', 1, 'ELSE', F(BASE_FN.CANON17), 'INVOKE', 0, 'ENDIF');
  body.push('UNTIL');
  body.push('NIP', F(BASE_FN.UNPK_SK), 'INVOKE');
  body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
  body.push(...emitUPow127Tail(GH));
  body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
  return body;
}

// =========================================================================
// Superoptimized Compacted CashVM Evaluator for `L1_PLONK` AIR + 4-Frac Leaf
// =========================================================================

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

const RC_PREFIX = Buffer.from('rec3-dm-gl16-rc-v1', 'ascii');

// Local IDs inside `blob_l1_plonk_air` (pre-compaction; `compact_v2` promotes hottest into `10..16`!)
const AFN = {
  FOLD5_C: 71,
  FOLD5_BIG: 72,
  UNP192: 73,
  ENC_MIN: 74,
  SBOX7_PK: 75,
  M4_PK: 76,
  APPLY_ME_RAW: 77,
  PART_STEP_L1P: 78,
  E3_MUL_DOT3: 79,
  COMB4_GEN: 80,
  M_BLK_CC: 81,
  M_ADD_CC: 82,
  POW_ALPHA: 83,
  ME_LANE_STEP: 84,
  HORNER_VEC: 85,
  CANON_HI9: 86,
  SUB_P: 87,
  HORNER_RANGE: 88,
  RC_AT: 89,
  HPUSH_RT: 13, // runtime-defined 1-byte closure `acc = acc * alpha + c`!
};

/**
 * Build the complete self-contained CashVM `blob_l1_plonk_air` (`OP_DEFINE` library) for `L1_PLONK`.
 *
 * Depends ONLY on `CODE_CORE` kernels (`MULE_PK`, `CANON17`, `P_PK`, `MULE_RAW`, `UNP_PK_CANON`,
 * `PK17_TO_24`, `UNP_EF`, `COLSK`, `EVAL_EQ`, `ONE_M_PK`).
 *
 * Calling convention (`entryId = 98`):
 *   Stack in:  [r_zc(360 B), r_leaf(360 B), outEvals(1,344 B = w32||p8||wn16), chals(96 B = alpha||gamma||beta||lam)]
 *   Stack out: [air_eval_24B || leaf_eq_comb_24B] (48 B)
 */
export function buildL1PlonkAirBlob({
  coreIdMap = null,
  entryId = 98,
  compact = true,
  pinnedIds = new Set(),
  localOneBytePool = [10, 11, 12, 14, 15, 16], // 13 reserved for runtime HPUSH_RT!
  profile = null,
} = {}) {
  const F = (orig) => (coreIdMap ? coreIdMap.get(orig) : orig);
  const MULE_PK = F(BASE_FN.MULE_PK);
  const CANON17 = F(BASE_FN.CANON17);
  const P_PK = F(BASE_FN.P_PK);
  const MULE_RAW = F(BASE_HFN.MULE_RAW);
  const UNP_PK_CANON = F(BASE_HFN.UNP_PK_CANON);
  const PK17_TO_24 = F(BASE_HFN.PK17_TO_24);
  const UNP_EF = F(BASE_FN.UNP_EF);
  const COLSK = F(BASE_FN.COLSK);
  const EVAL_EQ = F(BASE_FN.EVAL_EQ);
  const ONE_M_PK = F(BASE_HFN.ONE_M_PK);

  // Derived from 1-byte global `P_PK` (`id=2`): zero redundant 43 B constants!
  const P2_PK_OPS    = [P_PK, 'INVOKE', 'DUP', 'ADD'];
  const P2_PK_P1_OPS = [P_PK, 'INVOKE', 'DUP', 'ADD', '1ADD'];
  const P_PK_P1_OPS  = [P_PK, 'INVOKE', '1ADD'];
  const P_PK_M1_OPS  = [P_PK, 'INVOKE', '1SUB'];

  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 89. RC_AT: [idx] -> [rc_val] (0 <= idx <= 153; 0 rejections mod P, bit-exact with Rust dm_gl16.rs!)
  def(AFN.RC_AT,
    RC_PREFIX, 'SWAP', 4, 'NUM2BIN', 'CAT',
    'SHA256', 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
  );

  // 71. FOLD5_C: [raw5slot] -> [canon_pk17] (dedups CANON17 via global 1-byte ID!)
  def(AFN.FOLD5_C,
    5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    CANON17, 'INVOKE',
  );

  // 72. FOLD5_BIG: [raw5slot] -> [canon_pk17] (mod-P per slot before *7 -> handles up to 128*P^2!)
  def(AFN.FOLD5_BIG,
    5 * SL, 'NUM2BIN',
    SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 3, 'ROLL', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', 7, 'MUL', 'ROT', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD',
    SHL, 'LSHIFTNUM', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ADD',
    SHL, 'LSHIFTNUM', 'ADD',
  );

  // 73. UNP192: [192B = 8 EFs] -> [e0..e7] (reuses CODE_CORE 1-byte global UNP_PK_CANON!)
  {
    const u8 = [];
    for (let i = 0; i < 7; i++) u8.push(24, 'SPLIT', 'SWAP', UNP_PK_CANON, 'INVOKE', 'SWAP');
    u8.push(UNP_PK_CANON, 'INVOKE');
    def(AFN.UNP192, ...u8);
  }

  // 74. ENC_MIN
  def(AFN.ENC_MIN, ...encMinPush);

  // 75. SBOX7_PK: [x_canon] -> [x^7_canon]
  def(AFN.SBOX7_PK,
    'DUP', 'DUP', MULE_PK, 'INVOKE',  // [x, x2]
    'DUP', 'DUP', MULE_PK, 'INVOKE',  // [x, x2, x4]
    'ROT', 'ROT', MULE_PK, 'INVOKE',  // [x4, x3]
    MULE_PK, 'INVOKE',                // [x7]
  );

  // 76. M4_PK: [x0, x1, x2, x3] -> [r0, r1, r2, r3] (unreduced < 7*P)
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

  // 77. APPLY_ME_RAW: [x0..x15] -> [y0..y15] (unreduced < 35*P)
  def(AFN.APPLY_ME_RAW,
    AFN.M4_PK, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    AFN.M4_PK, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    AFN.M4_PK, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    AFN.M4_PK, 'INVOKE',
    ...Array(12).fill('FROMALTSTACK'),
    // COL_SUM4: compute [s0, s1, s2, s3] on top
    4, 'BEGIN',
      16, 'PICK', 13, 'PICK', 'ADD', 9, 'PICK', 'ADD', 5, 'PICK', 'ADD',
      'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',
    // Add s[0..3] to each 4-element chunk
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

  // 78. PART_STEP_L1P (compact looped M_I + on-chain RC_AT(64+k / 77+k) + deferred-CANON17):
  //     Stack in:  [s15, s14, ..., s1, s0, pLo, pHi, k, yk]
  //     Stack out: [s'15, s'14, ..., s'1, s'0]
  //     Pushes `diff_k = yk - sbox7(s0 + rc_k) + P_PK` onto ALTSTACK!
  def(AFN.PART_STEP_L1P,
    'SWAP', 64, 'ADD',
    'DUP', AFN.RC_AT, 'INVOKE', 4, 'ROLL', 'MUL',
    'SWAP', 13, 'ADD', AFN.RC_AT, 'INVOKE', 3, 'ROLL', 'MUL',
    'ADD', 'ROT', 'ADD', CANON17, 'INVOKE',
    AFN.SBOX7_PK, 'INVOKE',
    'OVER', 'SWAP', 'SUB', P_PK, 'INVOKE', 'ADD',
    'TOALTSTACK',                                     // alt: [diff_k] | stack: [s15..s1, s0_new=yk]
    // sum = CANON17(s0 + s1 + ... + s15) via tight loop
    'DUP', 2,
    'BEGIN',
      'DUP', 1, 'ADD', 'PICK', 'ROT', 'ADD', 'SWAP', '1ADD',
      'DUP', 17, 'NUMEQUAL',
    'UNTIL', 'DROP', CANON17, 'INVOKE',               // [s15..s1, s0(1), sum(0)]
    // s'[0] = CANON17(sum - 2*s0 + 2*P_PK) -> altstack
    'DUP', 'ROT', 'DUP', 'ADD', 'SUB', ...P2_PK_OPS, 'ADD', CANON17, 'INVOKE', 'TOALTSTACK',
    // s'[1..15] = (s_i << (i-1)) + sum via tight loop (`sh = 0..14`)!
    0,
    'BEGIN',
      'ROT', 'OVER', 'LSHIFTNUM', 2, 'PICK', 'ADD', 'TOALTSTACK',
      '1ADD', 'DUP', 15, 'NUMEQUAL',
    'UNTIL', '2DROP',
    16, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // 88. HORNER_RANGE: [..., v_0 (deepest), ..., v_{n-1} (shallowest), ..., d_last, n] -> [sum_{j=0}^{n-1} alpha^j * v_j]
  //     Note: `d_last` is depth of `v_{n-1}` BEFORE pushing `[d_last, n]`!
  //     Since `v_{n-1}` is shallowest (`d_last`) and `v_0` is deepest (`d_last + n - 1`),
  //     looping `d = d_last, d_last+1, ..., d_last+n-1` pushes `v_{n-1} .. v_0` into `HPUSH_RT`!
  //     Wait: with `[d, rem]` on top of stack, `v_k` is at depth `d + 2` -> `OVER 2 ADD PICK`!
  def(AFN.HORNER_RANGE,
    0, 'TOALTSTACK',
    'BEGIN',
      'OVER', 2, 'ADD', 'PICK', AFN.HPUSH_RT, 'INVOKE',
      'SWAP', '1ADD', 'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', '2DROP',
    'FROMALTSTACK', CANON17, 'INVOKE',
  );

  // 86. CANON_HI9: canonicalizes top-side `ps15..ps7` inside `[ps15..ps0]` (`ps0` on top -> skip 7, reduce 9!)
  def(AFN.CANON_HI9,
    ...Array(7).fill('TOALTSTACK'),
    9, 'BEGIN', 'SWAP', CANON17, 'INVOKE', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    ...Array(16).fill('FROMALTSTACK'),
  );

  // 87. SUB_P: [a, b] -> [a - b + P_PK] (unreduced, safe for `HPUSH_RT`!)
  def(AFN.SUB_P, 'SUB', P_PK, 'INVOKE', 'ADD');

  // 79. E3_MUL_DOT3: [a0, a1, a2, b0, b1, b2, p2, p1] -> [sum_{t=0..2} p_t * (a*b)_t] (canonical!)
  //     Note: here `p0 = 1, p1 = alpha, p2 = alpha^2`:
  //     dot = (a*b)_0 + p1*(a*b)_1 + p2*(a*b)_2
  //         = a0*(b0 + p1*b1 + p2*b2) + a1*(7*b2 + p1*b0 + p2*b1) + a2*(7*b1 + 7*p1*b2 + p2*b0)!
  {
    const kb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2', 'p2', 'p1']);
    // u0 = b0 + p1*b1 + p2*b2
    kb.pick('b1'); kb.pick('p1'); kb.op(2, null, 'MUL');
    kb.pick('b2'); kb.pick('p2'); kb.op(3, null, 'MUL', 'ADD');
    kb.pick('b0'); kb.op(2, 'u0', 'ADD', AFN.FOLD5_C, 'INVOKE');
    // u1 = 7*b2 + p1*b0 + p2*b1
    kb.pick('b0'); kb.pick('p1'); kb.op(2, null, 'MUL');
    kb.pick('b1'); kb.pick('p2'); kb.op(3, null, 'MUL', 'ADD');
    kb.pick('b2'); kb.op(2, 'u1', 7, 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    // u2 = 7*b1 + 7*p1*b2 + p2*b0
    kb.roll('b2'); kb.roll('p1'); kb.op(2, null, 'MUL', 7, 'MUL');
    kb.roll('b0'); kb.roll('p2'); kb.op(3, null, 'MUL', 'ADD');
    kb.roll('b1'); kb.op(2, 'u2', 7, 'MUL', 'ADD', AFN.FOLD5_BIG, 'INVOKE');
    // dot = a0*u0 + a1*u1 + a2*u2
    kb.roll('a0'); kb.roll('u0'); kb.op(2, null, 'MUL');
    kb.roll('a1'); kb.roll('u1'); kb.op(3, null, 'MUL', 'ADD');
    kb.roll('a2'); kb.roll('u2'); kb.op(3, 'dot', 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    def(AFN.E3_MUL_DOT3, ...kb.finish());
  }

  // 80. COMB4_GEN: [m0, m1, m2, m3, d0, d1, d2, d3, lam] -> [P_leaf + lam*Q_leaf] (canonical!)
  {
    const cb = new StackBuilder(['m0', 'm1', 'm2', 'm3', 'd0', 'd1', 'd2', 'd3', 'lam']);
    cb.pick('d0'); cb.pick('d1'); cb.op(2, 'd01', MULE_PK, 'INVOKE');
    cb.pick('d2'); cb.pick('d3'); cb.op(2, 'd23', MULE_PK, 'INVOKE');
    cb.roll('m0'); cb.roll('d1'); cb.op(2, null, 'MUL');
    cb.roll('m1'); cb.roll('d0'); cb.op(3, null, 'MUL', 'ADD');
    cb.roll('lam'); cb.pick('d01'); cb.op(3, 'p01L', 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    cb.roll('m2'); cb.roll('d3'); cb.op(2, null, 'MUL');
    cb.roll('m3'); cb.roll('d2'); cb.op(3, 'p23', 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    cb.roll('d23'); cb.roll('p01L'); cb.op(2, null, 'MUL');
    cb.roll('d01'); cb.roll('p23'); cb.op(3, 'out', 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    def(AFN.COMB4_GEN, ...cb.finish());
  }

  // 81. M_BLK_CC: [acc, powA, flag, sub] -> [CANON17(acc * powA + flag * sub)]
  def(AFN.M_BLK_CC, 'MUL', 'ROT', 'ROT', 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');

  // 82. M_ADD_CC: [acc, powA, sub] -> [CANON17(acc * powA + sub)]
  def(AFN.M_ADD_CC, 'ROT', 'ROT', 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');

  // 83. POW_ALPHA: [a1] -> [a1, a2, a3, a4, a5, a6, a8, a9, a10, a11, a12, a16, a29]
  //     Exact powers needed for every group merge in L1_PLONK!
  def(AFN.POW_ALPHA,
    'DUP', 'DUP', MULE_PK, 'INVOKE',          // a1, a2
    'DUP', 2, 'PICK', MULE_PK, 'INVOKE',      // a1, a2, a3
    'OVER', 'DUP', MULE_PK, 'INVOKE',         // a1..a4
    'DUP', 4, 'PICK', MULE_PK, 'INVOKE',      // a1..a5
    2, 'PICK', 'DUP', MULE_PK, 'INVOKE',      // a1..a6
    2, 'PICK', 'DUP', MULE_PK, 'INVOKE',      // a1..a6, a8
    'DUP', 7, 'PICK', MULE_PK, 'INVOKE',      // ..., a9  = a8*a1
    'OVER', 7, 'PICK', MULE_PK, 'INVOKE',     // ..., a10 = a8*a2
    2, 'PICK', 7, 'PICK', MULE_PK, 'INVOKE',  // ..., a11 = a8*a3
    3, 'PICK', 7, 'PICK', MULE_PK, 'INVOKE',  // ..., a12 = a8*a4
    4, 'PICK', 'DUP', MULE_PK, 'INVOKE',      // ..., a16 = a8*a8
    'DUP', 2, 'PICK', MULE_PK, 'INVOKE',      // ..., a28 = a16*a12
    12, 'PICK', MULE_PK, 'INVOKE',            // ..., a29 = a28*a1
  );

  // 84. ME_LANE_STEP: [fw0..fw7(8), p7, mIoLoMe, mIoHiMe, j, w_j, s_lo_j, s_hi_j]
  //                -> [fw0..fw7(8), p7, mIoLoMe, mIoHiMe]  (pushes `t_me[j]` onto ALTSTACK!)
  //     Fuses on-chain RC_AT dot-product + SBOX7 + 3-way selector mix into ONE compact helper!
  def(AFN.ME_LANE_STEP,
    // Stack: [fw0(14)..fw7(7), p7(6), mLo(5), mHi(4), j(3), wj(2), sLo(1), sHi(0)]
    // First compute `mix = mLo * sLo + mHi * sHi` -> save on altstack!
    4, 'PICK', 'MUL',
    'SWAP', 5, 'PICK', 'MUL', 'ADD', 'TOALTSTACK',    // alt: [mix] | stack: [fw0(12)..fw7(5), p7(4), mLo(3), mHi(2), j(1), wj(0)]
    // Compute `acc = wj + sum_{k=0..7} fw_k * RC_AT(idx_k)` where idx = j, j+16, j+32, j+48, j+90, j+106, j+122, j+138
    'SWAP', 14,                                       // [fw0(13)..fw7(6), p7(5), mLo(4), mHi(3), acc(2), idx(1), d=14(0)]
    'BEGIN',
      'OVER', AFN.RC_AT, 'INVOKE',                    // [..., acc(3), idx(2), d(1), rc(0)]
      'OVER', 'PICK', 'MUL',                          // [..., acc(3), idx(2), d(1), rc*fw_k(0)]
      3, 'ROLL', 'ADD',                               // [..., idx(2), d(1), acc'(0)]
      'ROT', 16, 'ADD',                               // [..., d(2), acc'(1), idx'(0)]
      'ROT', '1SUB',                                  // [..., acc'(2), idx'(1), d'(0)]
      'DUP', 10, 'NUMEQUAL', 'IF', 'SWAP', 26, 'ADD', 'SWAP', 'ENDIF',
      'DUP', 6, 'NUMEQUAL',
    'UNTIL',
    '2DROP', CANON17, 'INVOKE',
    AFN.SBOX7_PK, 'INVOKE',                           // [fw0..fw7, p7(3), mLo(2), mHi(1), sb(0)]
    3, 'PICK', 'MUL',                                 // p7 * sb
    'FROMALTSTACK', 'ADD', AFN.FOLD5_C, 'INVOKE',     // t_me[j] canonical!
    'TOALTSTACK',
  );

  // 85. HORNER_VEC: [v_0, ..., v_{n-1}, n] -> [sum_{j=0}^{n-1} alpha^j * v_j] (canonical!)
  //     Uses runtime `HPUSH_RT` (with altstack accumulator initialized to 0).
  def(AFN.HORNER_VEC,
    0, 'TOALTSTACK',
    'BEGIN',
      'SWAP', AFN.HPUSH_RT, 'INVOKE',
      '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',
    'FROMALTSTACK', CANON17, 'INVOKE',
  );

  // ========================================================================= MAIN ENTRY (`entryId`)
  // Stack in: [rzc(360B), rlf(360B), outEvals(1344B), chals(96B)]
  // Stack out: [airEval_24B || leafEqComb_24B] (48B)
  const sb = new StackBuilder(['rzc', 'rlf', 'ev', 'chals']);

  const mul = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, MULE_PK, 'INVOKE'); };
  const addC = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, 'ADD', CANON17, 'INVOKE'); };
  const subC = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE'); };
  const subRaw = (a, b) => { sb.pick(a); sb.pick(b); sb.op(2, null, AFN.SUB_P, 'INVOKE'); };
  const omC = (a, out = null) => { sb.pick(a); sb.op(1, out, ONE_M_PK, 'INVOKE'); };
  const hpush = () => { sb.op(1, [], AFN.HPUSH_RT, 'INVOKE'); };

  const hornerNamed = (names, outName = null) => {
    // Check if `names` is a contiguous ascending range on stack (`depth(names[i]) == depth(names[0]) - i`)!
    const d0 = sb.depth(names[0]);
    let contig = names.length >= 4;
    for (let i = 1; i < names.length && contig; i++) {
      if (sb.depth(names[i]) !== d0 - i) contig = false;
    }
    if (contig) {
      const dLast = sb.depth(names[names.length - 1]);
      sb.push(null, dLast);
      sb.push(null, names.length);
      sb.op(2, outName, AFN.HORNER_RANGE, 'INVOKE');
    } else {
      for (const n of names) sb.pick(n);
      sb.push(null, names.length);
      sb.op(names.length + 1, outName, AFN.HORNER_VEC, 'INVOKE');
    }
  };

  const mergeGroup = (powName, flagName) => {
    sb.renameTop(1, ['_sub']);
    sb.roll('acc');
    sb.pick(powName);
    if (flagName === null) {
      sb.roll('_sub');
      sb.op(3, 'acc', AFN.M_ADD_CC, 'INVOKE');
    } else {
      sb.pick(flagName);
      sb.roll('_sub');
      sb.op(4, 'acc', AFN.M_BLK_CC, 'INVOKE');
    }
  };

  // ---------------- 1. eq(r_leaf, r_zc) + row_lo9 ----------------
  sb.pick('rzc'); sb.roll('rlf');
  sb.op(2, 'eqLeaf', EVAL_EQ, 'INVOKE');

  sb.roll('rzc');
  sb.op(1, 'rowLo9',
    216, 'SPLIT', 'DROP',
    0, 0, 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      UNP_PK_CANON, 'INVOKE',
      'OVER', 'LSHIFTNUM', 'ROT', 'ADD', 'SWAP', '1ADD',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', '2DROP', CANON17, 'INVOKE',
  );

  // ---------------- 2. Unpack chals & define runtime HPUSH_RT ----------------
  sb.roll('chals');
  sb.op(1, ['al24', 'gam', 'bet', 'lam'],
    24, 'SPLIT', 'SWAP', 'TOALTSTACK',
    24, 'SPLIT', 'SWAP', UNP_PK_CANON, 'INVOKE', 'SWAP',
    24, 'SPLIT', 'SWAP', UNP_PK_CANON, 'INVOKE', 'SWAP',
    UNP_PK_CANON, 'INVOKE',
    'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
  );
  sb.roll('al24');
  sb.op(1, ['a1', 'A1', 'A2'], UNP_EF, 'INVOKE', COLSK, 'INVOKE');
  {
    const hHead = asm('FROMALTSTACK', 3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT', 'BIN2NUM', P, 'MOD');
    const hMid1 = asm('MUL', 'SWAP', 'BIN2NUM', P, 'MOD');
    const hMid2 = asm('MUL', 'ADD', 'SWAP', 'BIN2NUM', P, 'MOD');
    const hEnd  = asm('MUL', 'ADD', 'ADD', 'TOALTSTACK');
    sb.pick('a1'); sb.roll('A1'); sb.roll('A2');
    sb.op(3, [],
      AFN.ENC_MIN, 'INVOKE', hHead, 'SWAP', 'CAT', hMid1, 'CAT', 'TOALTSTACK',
      AFN.ENC_MIN, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', hMid2, 'CAT', 'TOALTSTACK',
      AFN.ENC_MIN, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', hEnd, 'CAT',
      AFN.HPUSH_RT, 'DEFINE',
    );
  }
  sb.roll('a1');
  sb.op(1, ['a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a8', 'a9', 'a10', 'a11', 'a12', 'a16', 'a29'], AFN.POW_ALPHA, 'INVOKE');

  // ---------------- 3. Unpack outEvals (1,344 B): w[0..31], p[0..7], wn[0..15] ----------------
  sb.roll('ev');
  sb.op(1, [
    ...Array.from({length: 32}, (_, i) => `w${i}`),
    ...Array.from({length: 8}, (_, i) => `p${i}`),
    ...Array.from({length: 16}, (_, i) => `wn${i}`),
  ],
    'BEGIN',
      192, 'SPLIT', 'TOALTSTACK',
      AFN.UNP192, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // ---------------- 4. Common Mode Selectors ----------------
  sb.pick('p7'); sb.pick('p6');
  sb.op(2, 'qOther', 'ADD', ...P2_PK_P1_OPS, 'SWAP', 'SUB', CANON17, 'INVOKE');
  omC('w28', 'omB0');
  omC('w29', 'omB1');
  omC('w30', 'omB2');
  omC('w31', 'omB3');

  // ---------------- 5. 4-Fraction GKR Leaf (`leafEq24`) ----------------
  {
    mul('gam', 'gam', 'g2');
    mul('g2', 'gam', 'g3');
    mul('g3', 'gam', 'g4');

    mul('w31', 'w28', 'b3b0');
    sb.pick('w31'); sb.op(1, 't12', '1ADD', CANON17, 'INVOKE');
    addC('t12', 'b3b0', 't0');
    sb.drop('b3b0');
    mul('w31', 'omB2', 'b3omB2');
    sb.roll('b3omB2'); sb.op(1, 't3', '1ADD', CANON17, 'INVOKE');

    mul('w29', 'omB0', 'b1OmB0');
    mul('b1OmB0', 'omB2', '_t');
    mul('w30', 'omB1', '_u');
    sb.roll('_u'); sb.pick('omB0'); sb.op(2, null, MULE_PK, 'INVOKE');
    sb.roll('_t');
    sb.op(2, 'f0', 3, 'MUL', 'SWAP', 'DUP', 'ADD', 'ADD', ...P_PK_M1_OPS, 'ADD', CANON17, 'INVOKE');
    sb.pick('b1OmB0'); sb.op(1, 'f1', 'DUP', 'ADD', ...P_PK_M1_OPS, 'ADD', CANON17, 'INVOKE');
    sb.roll('b1OmB0'); sb.pick('w28');
    sb.op(2, 'f3Lo', 'DUP', 'ADD', 'SUB', ...P2_PK_P1_OPS, 'ADD', CANON17, 'INVOKE');

    const mkNum = (wName, fName, outName) => {
      sb.pick('w31'); sb.pick(wName); sb.op(2, null, MULE_RAW, 'INVOKE');
      sb.roll(fName); sb.op(2, null, 'ADD', CANON17, 'INVOKE');
      sb.pick('qOther'); sb.op(2, outName, MULE_PK, 'INVOKE');
    };
    mkNum('w0', 'f0', 'm0');
    sb.pick('w31'); sb.pick('w1'); sb.op(2, null, MULE_RAW, 'INVOKE');
    sb.pick('f1'); sb.op(2, null, 'ADD', CANON17, 'INVOKE');
    sb.pick('qOther'); sb.op(2, 'm1', MULE_PK, 'INVOKE');
    mkNum('w2', 'f1', 'm2');
    sb.pick('w31'); sb.pick('w3'); sb.op(2, null, MULE_RAW, 'INVOKE');
    sb.roll('f3Lo'); sb.op(2, null, 'ADD', CANON17, 'INVOKE');
    sb.pick('omB2'); sb.op(2, null, 'MUL');
    sb.pick('w30'); sb.pick('p4'); sb.op(2, null, 'MUL');
    sb.op(2, null, 'ADD', AFN.FOLD5_C, 'INVOKE');
    sb.pick('qOther'); sb.op(2, 'm3', MULE_PK, 'INVOKE');

    const mkDen = (s, tagName, outName) => {
      const base = 16 + 3 * s;
      sb.pick('gam'); sb.pick(`p${s}`); sb.op(2, null, 'MUL');
      sb.pick('g2'); sb.pick(`w${base}`); sb.op(3, null, 'MUL', 'ADD');
      sb.pick('g3'); sb.pick(`w${base + 1}`); sb.op(3, null, 'MUL', 'ADD');
      sb.pick('g4'); sb.pick(`w${base + 2}`); sb.op(3, null, 'MUL', 'ADD');
      sb.pick(tagName); sb.op(2, null, 'ADD', AFN.FOLD5_C, 'INVOKE');
      sb.pick('bet'); sb.op(2, outName, 'SWAP', 'SUB', P_PK, 'INVOKE', 'ADD', CANON17, 'INVOKE');
    };
    mkDen(0, 't0', 'd0');
    mkDen(1, 't12', 'd1');
    mkDen(2, 't12', 'd2');
    mkDen(3, 't3', 'd3');

    sb.drop('t0'); sb.drop('t12'); sb.drop('t3');
    sb.drop('gam'); sb.drop('bet'); sb.drop('g2'); sb.drop('g3'); sb.drop('g4');
    for (const n of ['m0', 'm1', 'm2', 'm3', 'd0', 'd1', 'd2', 'd3', 'lam']) sb.roll(n);
    sb.op(9, null, AFN.COMB4_GEN, 'INVOKE');
    sb.roll('eqLeaf'); sb.op(2, 'leafEq24', MULE_PK, 'INVOKE', PK17_TO_24, 'INVOKE');
  }

  // ---------------- 6. Remaining Mode Selectors + Shared `S_wn16` ----------------
  mul('qOther', 'omB3', 'qLo');
  mul('qLo', 'omB2', 'qLoB20');
  mul('qLo', 'w30', 'qLoB21');
  sb.drop('qLo');
  omC('p4', 'omAux4');

  mul('qLoB20', 'omB1', '_t0'); mul('_t0', 'omB0', 'mBf'); sb.drop('_t0');
  mul('qLoB20', 'w28', 'mIo');
  mul('mIo', 'omAux4', 'mIoReset'); sb.drop('omAux4');
  mul('mIo', 'p4', 'mIoMe'); sb.drop('mIo');
  mul('mIoMe', 'omB1', 'mIoLoMe');
  mul('mIoMe', 'w29', 'mIoHiMe');
  mul('qLoB20', 'w29', '_t1'); mul('_t1', 'omB0', '_t2'); sb.drop('_t1');
  mul('_t2', 'p4', 'mSqz'); sb.drop('_t2');
  mul('qLoB20', 'omB0', '_t3'); addC('qLoB21', '_t3', 'qKeepS'); sb.drop('_t3');
  sb.drop('qLoB20');

  mul('qLoB21', 'omB1', '_qB21_0');
  mul('qLoB21', 'w29', '_qB21_1');
  sb.drop('qLoB21');
  mul('_qB21_0', 'omB0', 'mDmAdd');
  mul('_qB21_0', 'w28', 'mEf');
  sb.drop('_qB21_0');
  mul('_qB21_1', 'omB0', 'mUnpack');
  mul('_qB21_1', 'w28', 'mLane');
  sb.drop('_qB21_1');

  mul('qOther', 'w31', 'qHi');
  mul('qHi', 'omB2', 'qTbl');
  mul('qHi', 'w30', 'qHiB21');
  sb.drop('qHi');
  mul('qHiB21', 'omB1', 'qU11OrPub');
  mul('qHiB21', 'w29', 'qConstOrPad');
  sb.drop('qHiB21');
  mul('qConstOrPad', 'omB0', 'mConst');

  hornerNamed(Array.from({length: 16}, (_, j) => `wn${j}`), 'S_wn16');

  // =========================================================================
  // Evaluate ALL 11 Groups in REVERSE Order (`Group J -> Group 1`)
  // =========================================================================
  sb.push('acc', 0);

  // ---- Group J (`12` constraints, indices 148..159, selector `qTbl`) ----
  {
    sb.roll('rowLo9'); sb.op(1, 'r4', 2, 'LSHIFTNUM', CANON17, 'INVOKE');
    sb.emit(0, 'TOALTSTACK');
    for (let sIdx = 3; sIdx >= 0; sIdx--) {
      const base = 16 + 3 * sIdx;
      sb.pick(`w${base + 2}`); hpush();
      sb.pick(`w${base + 1}`); hpush();
      sb.pick(`w${base}`); sb.pick('r4');
      sb.op(2, null, ...(sIdx > 0 ? [sIdx, 'ADD'] : []), 'SUB', ...P2_PK_OPS, 'ADD', CANON17, 'INVOKE');
      hpush();
    }
    sb.drop('r4');
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a12', 'qTbl');
    sb.drop('qTbl');
  }

  // ---- Group I (`6` constraints, indices 142..147, selector `qU11OrPub`) ----
  {
    sb.emit(0, 'TOALTSTACK');
    sb.pick('w2'); sb.op(1, null, ...P_PK_M1_OPS, 'ADD'); hpush();
    sb.pick('w1'); sb.op(1, null, ...P_PK_M1_OPS, 'ADD'); hpush();
    sb.pick('w0'); sb.pick('omB0'); sb.op(2, null, 'DUP', 'ADD', 'ADD'); hpush();
    for (let t = 2; t >= 0; t--) { subRaw(`w${25 + t}`, `w${16 + t}`); hpush(); }
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a6', 'qU11OrPub');
    sb.drop('qU11OrPub');
  }

  // ---- Group H2 (`3` constraints, indices 139..141, selector `qConstOrPad`) ----
  {
    sb.pick('w28'); sb.op(1, 'm2b0', 'DUP', 'ADD', ...P2_PK_P1_OPS, 'SWAP', 'SUB', CANON17, 'INVOKE');
    sb.emit(0, 'TOALTSTACK');
    sb.pick('w2'); sb.pick('m2b0'); sb.op(2, null, 'ADD'); hpush();
    sb.pick('w1'); sb.roll('m2b0'); sb.op(2, null, 'ADD'); hpush();
    sb.pick('w0'); sb.op(1, null, ...P_PK_M1_OPS, 'ADD'); hpush();
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a3', 'qConstOrPad');
    sb.drop('qConstOrPad');
  }

  // ---- Group H1 (`3` constraints, indices 136..138, selector `mConst`) ----
  {
    sb.emit(0, 'TOALTSTACK');
    for (let t = 2; t >= 0; t--) { subRaw(`w${25 + t}`, `p${t}`); hpush(); }
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a3', 'mConst');
    sb.drop('mConst');
  }

  // ---- Group G (`9` constraints, indices 127..135, selector `mUnpack`) ----
  {
    sb.emit(0, 'TOALTSTACK');
    for (const nm of ['w27', 'w26', 'w24', 'w23', 'w21', 'w20']) { sb.pick(nm); hpush(); }
    subRaw('w25', 'w18'); hpush();
    subRaw('w22', 'w17'); hpush();
    subRaw('w19', 'w16'); hpush();
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a9', 'mUnpack');
    sb.drop('mUnpack');
  }

  // ---- Group F (`3` constraints, indices 124..126, selector `mLane`) ----
  {
    sb.emit(0, 'TOALTSTACK');
    for (let t = 2; t >= 0; t--) {
      sb.pick(`w${16 + t}`); sb.pick(`w${19 + t}`); sb.op(2, null, MULE_PK, 'INVOKE');
      sb.pick(`w${22 + t}`); sb.op(2, null, 'ADD');
      sb.pick(`w${25 + t}`); sb.op(2, null, 'SWAP', 'SUB', ...P2_PK_OPS, 'ADD');
      hpush();
    }
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a3', 'mLane');
    sb.drop('mLane');
  }

  // ---- Group E3 (`6` constraints, indices 118..123, selector `mDmAdd`) ----
  {
    sb.emit(0, 'TOALTSTACK');
    sb.pick('w27'); hpush();
    sb.pick('w26'); sb.pick('w4'); sb.pick('w23'); sb.op(3, null, 'ADD', 'SUB', ...P2_PK_OPS, 'ADD'); hpush();
    sb.pick('w25'); sb.pick('w3'); sb.pick('w22'); sb.op(3, null, 'ADD', 'SUB', ...P2_PK_OPS, 'ADD'); hpush();
    for (let t = 2; t >= 0; t--) {
      sb.pick(`w${16 + t}`); sb.pick(`w${t}`); sb.pick(`w${19 + t}`);
      sb.op(3, null, 'ADD', 'SUB', ...P2_PK_OPS, 'ADD'); hpush();
    }
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a6', 'mDmAdd');
    sb.drop('mDmAdd');
  }

  // ---- Group E2 (`3` constraints, indices 115..117, selector `mBf`) ----
  {
    sb.pick('w22'); sb.pick('w23'); sb.pick('w24');
    subC('w16', 'w19'); subC('w17', 'w20'); subC('w18', 'w21');
    sb.pick('a2'); sb.pick('a1');
    sb.op(8, null, AFN.E3_MUL_DOT3, 'INVOKE');
    sb.pick('p4'); sb.op(2, 'bfProd', MULE_PK, 'INVOKE');
    sb.emit(0, 'TOALTSTACK');
    for (let t = 2; t >= 0; t--) {
      sb.pick(`w${25 + t}`); sb.pick(`w${16 + t}`); sb.pick(`w${19 + t}`);
      sb.op(3, null, 'ADD', 'SUB', ...P2_PK_OPS, 'ADD'); hpush();
    }
    sb.push(null, 'FROMALTSTACK');
    sb.roll('bfProd');
    sb.op(2, null, AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE');
    mergeGroup('a3', 'mBf');
    sb.drop('mBf');
  }

  // ---- Group E1 (`3` constraints, indices 112..114, selector `mEf`) ----
  {
    sb.pick('w16'); sb.pick('w17'); sb.pick('w18');
    sb.pick('w19'); sb.pick('w20'); sb.pick('w21');
    sb.pick('a2'); sb.pick('a1');
    sb.op(8, 'abDot', AFN.E3_MUL_DOT3, 'INVOKE');
    sb.emit(0, 'TOALTSTACK');
    for (let t = 2; t >= 0; t--) { subRaw(`w${25 + t}`, `w${22 + t}`); hpush(); }
    sb.push(null, 'FROMALTSTACK');
    sb.roll('abDot');
    sb.op(2, null, AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE');
    mergeGroup('a3', 'mEf');
    sb.drop('mEf');
  }

  // ---- Group D2 (`16` constraints, indices 96..111, selector `qKeepS`) ----
  {
    hornerNamed(Array.from({length: 16}, (_, j) => `w${j}`), 'S_w16');
    subC('S_wn16', 'S_w16');
    sb.drop('S_w16');
    mergeGroup('a16', 'qKeepS');
    sb.drop('qKeepS');
  }

  // ---- Group D1 (`12` constraints, indices 84..95, selector `mSqz`) ----
  {
    // Contiguous loop `j = 11..0`: `w[16+j] - w[j]`!
    const dHi = sb.depth('w27'); // shallowest
    const dLo = sb.depth('w11'); // deepest (= dHi + 16)
    sb.emit(0, 'TOALTSTACK');
    sb.push(null, dHi); sb.push(null, 12);
    sb.op(2, [],
      'BEGIN',
        'OVER', 2, 'ADD', 'PICK',
        2, 'PICK', 19, 'ADD', 'PICK',
        AFN.SUB_P, 'INVOKE', AFN.HPUSH_RT, 'INVOKE',
        'SWAP', '1ADD', 'SWAP', '1SUB', 'DUP', 'NOT',
      'UNTIL', '2DROP',
    );
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a12', 'mSqz');
    sb.drop('mSqz');
  }

  // ---- Group C2 (`8` constraints, indices 76..83, selector `mIoHiMe`) ----
  {
    sb.pick('w20'); sb.pick('w21');
    sb.op(2, 't0_m', 'ADD', ...P2_PK_P1_OPS, 'SWAP', 'SUB', CANON17, 'INVOKE');
    hornerNamed(['w0', 'w1', 'w2', 'w3', 'w4'], '_ch0');
    hornerNamed(['w5', 'w6', 'w7', 'w8', 'w9'], '_ch1');
    hornerNamed(['w10', 'w16', 'w17', 'w18', 'w19'], '_ch2');
    hornerNamed(['w22', 'w23', 'w24', 'w25', 'w26'], '_cur');
    sb.roll('t0_m'); sb.roll('_ch0'); sb.op(2, null, 'MUL');
    sb.pick('w20'); sb.roll('_ch1'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('w21'); sb.roll('_ch2'); sb.op(3, null, 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    sb.roll('_cur'); sb.op(2, 'muxSub', AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE');

    sb.emit(0, 'TOALTSTACK');
    mul('w20', 'w21'); hpush();
    omC('w21'); sb.pick('w21'); sb.op(2, null, MULE_PK, 'INVOKE'); hpush();
    omC('w20'); sb.pick('w20'); sb.op(2, null, MULE_PK, 'INVOKE'); hpush();
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    sb.roll('muxSub'); sb.pick('a3'); sb.op(2, null, MULE_RAW, 'INVOKE');
    sb.op(2, null, 'ADD', CANON17, 'INVOKE');
    mergeGroup('a8', 'mIoHiMe');
  }

  // ---- Group C1 (`16` constraints, indices 60..75, selector `mIoReset`) ----
  {
    hornerNamed(Array.from({length: 11}, (_, j) => `w${16 + j}`), '_w11');
    hornerNamed(Array.from({length: 5}, (_, j) => `w${16 + j}`), '_w5');
    sb.pick('omB1'); sb.roll('_w11'); sb.op(2, null, 'MUL');
    sb.pick('w29'); sb.pick('a11'); sb.op(2, null, MULE_PK, 'INVOKE');
    sb.roll('_w5'); sb.op(3, null, 'MUL', 'ADD', AFN.FOLD5_C, 'INVOKE');
    sb.pick('S_wn16'); sb.op(2, null, 'SWAP', AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE');
    mergeGroup('a16', 'mIoReset');
    sb.drop('mIoReset');
  }

  // ---- Group B (`29` constraints, indices 31..59, selector `p6` = `q_pr13`) ----
  {
    // Real 13-iteration loop over contiguous `w[16..28]` & on-chain `RC_AT(64+k / 77+k)`!
    omC('p0', 'pLo');
    // Push s[15] down to s[0] on top of stack via loop (`w15` is shallowest, `w0` is deepest!)
    const dW15 = sb.depth('w15');
    sb.push(null, dW15);
    sb.op(1, Array.from({length: 16}, (_, k) => `ps${15 - k}`),
      16, 'BEGIN', 'OVER', 2, 'ADD', 'PICK', 'ROT', 2, 'ADD', 'ROT', '1SUB', 'DUP', 'NOT', 'UNTIL', '2DROP',
    );
    const dP0 = sb.depth('p0');
    const dPLo = sb.depth('pLo');
    const dW16 = sb.depth('w16');
    sb.push(null, 0);
    sb.op(17, Array.from({length: 16}, (_, i) => `ps${15 - i}`),
      'BEGIN',
        'DUP', 'TOALTSTACK',                          // alt: [..., k] | [ps15..ps0, k]
        dPLo + 1, 'PICK',                             // pLo
        dP0 + 2, 'PICK',                              // p0
        2, 'PICK',                                    // k
        dW16 + 3, 4, 'ROLL', 'SUB', 'PICK',           // w_{16+k} (consumes k from main stack!)
        AFN.PART_STEP_L1P, 'INVOKE',                  // alt: [..., k, diff_k] | [ps15..ps0]
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // alt: [..., diff_k] | [ps15..ps0, k]
        'DUP', 3, 'NUMEQUAL', 'OVER', 7, 'NUMEQUAL', 'BOOLOR', 'OVER', 11, 'NUMEQUAL', 'BOOLOR',
        'IF', 'TOALTSTACK', AFN.CANON_HI9, 'INVOKE', 'FROMALTSTACK', 'ENDIF',
        '1ADD', 'DUP', 13, 'NUMEQUAL',
      'UNTIL', 'DROP',
    );
    sb.drop('pLo');
    // Pop 13 diffs (`bd12..bd0`) onto main stack, then fold `[wn15-ps15 .. wn0-ps0]` + `[bd12..bd0]` in tight loops!
    const dWn15 = sb.depth('wn15'); // note: `wn15` is shallowest (`dWn15`), `wn0` is deepest (`dWn15 + 15`)
    // `ps0` is at depth 0, `ps15` is at depth 15!
    // Wait: we want `j = 15..0`: `wn[j] - CANON17(ps[j])`.
    // Notice `ps[15]` is at depth 15, `ps[0]` at depth 0! So if we roll `ps15..ps0` via loop `j = 15..0`:
    // Even easier: reverse `[ps15..ps0]` onto altstack? No, altstack has `diff_12..diff_0`!
    // Pop `diff_12..diff_0` (`13` items) first, then start fresh Horner `0 TOALTSTACK`!
    sb.op(0, Array.from({length: 13}, (_, k) => `bd${12 - k}`),
      13, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    );
    sb.emit(0, 'TOALTSTACK');
    // Now stack top->bot: `[bd0(0)..bd12(12), ps0(13)..ps15(28), ...]`!
    // Wait: `wn15` is at depth `sb.depth('wn15')`!
    // For `j = 15` down to `0`:
    //   `ps[j]` is at depth `13 + j` (constant! we just PICK it, then drop 16 ps's at end!)
    //   `wn[j]` is at depth `dWn15_now + (15 - j)`!
    const dWn15Now = sb.depth('wn15');
    sb.push(null, 15);
    sb.op(1, [],
      'BEGIN',
        dWn15Now + 16, 'OVER', 'SUB', 'PICK',         // wn[j] (depth dWn15Now + 1 + 15 - j)
        'OVER', 15, 'ADD', 'PICK',                    // ps[j] (depth 13 + j + 2)
        CANON17, 'INVOKE',
        AFN.SUB_P, 'INVOKE', AFN.HPUSH_RT, 'INVOKE',
        '1SUB', 'DUP', -1, 'NUMEQUAL',
      'UNTIL', 'DROP',
    );
    // Now fold bd12 (depth 12) down to bd0 (depth 0)!
    // Wait: bd12 is deepest of the 13, bd0 is shallowest! We need bd12 FIRST, then bd11, ..., bd0!
    // Look: altstack BEFORE popping 13 had [diff_12 (top), diff_11, ..., diff_0 (bot)]!
    // So popping 13 pushed: bd12 (bottom of 13 = depth 12), ..., bd0 (top = depth 0)!
    // Wait: rolling depth 12 -> depth 0 consumes bd12..bd0 in order!
    sb.push(null, 12);
    sb.op(14, [],
      'BEGIN',
        'DUP', '1ADD', 'ROLL', AFN.HPUSH_RT, 'INVOKE',
        '1SUB', 'DUP', -1, 'NUMEQUAL',
      'UNTIL', 'DROP',
    );
    sb.dropTop(16); // drop ps15..ps0
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a29', 'p6');
  }

  // ---- Group A2 (`16` constraints, indices 15..30: `q_me_all * wn[j] - t_me[j]`) ----
  {
    addC('p7', 'mIoMe', 'qMeAll');
    sb.drop('mIoMe');
    // Push fw0..fw7 (= w16..w23) via loop (`w16` deepest -> push w16..w23 in order!)
    const dW16 = sb.depth('w16');
    sb.push(null, dW16);
    sb.op(1, Array.from({length: 8}, (_, k) => `fw${k}`),
      8, 'BEGIN', 'OVER', 2, 'ADD', 'PICK', 'ROT', 'ROT', '1SUB', 'DUP', 'NOT', 'UNTIL', '2DROP',
    );
    sb.pick('p7'); sb.roll('mIoLoMe'); sb.roll('mIoHiMe');
    const keep11 = [...Array.from({length: 8}, (_, k) => `fw${k}`), '_p7', '_mLo', '_mHi'];
    sb.renameTop(11, keep11);

    // Lane j = 15 (unique: s_hi = DOMAIN_NODE_3)
    sb.push(null, 15);
    sb.pick('w15'); sb.pick('w15'); sb.push(null, DOMAIN_NODE_3);
    sb.op(15, keep11, AFN.ME_LANE_STEP, 'INVOKE');

    const dW15 = sb.depth('w15'); // w[j] is at depth dW15 + 15 - j
    const dW16Now = sb.depth('w16'); // w[16 + k] is at depth dW16Now - k
    // Lanes j = 14..11:
    sb.push(null, 14);
    sb.op(12, keep11,
      'BEGIN',
        'DUP', 'TOALTSTACK',                          // alt: [..., j] | stack: [..., keep11, j]
        'DUP',                                        // j
        dW15 + 17, 2, 'PICK', 'SUB', 'PICK',          // w[j]
        'DUP',                                        // s_lo = w[j]
        dW16Now + 14, 4, 'ROLL', 'SUB', 'PICK',       // w[16 + (j-11)] (consumes j!)
        AFN.ME_LANE_STEP, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // alt: [..., t_me[j]] | stack: [..., keep11, j]
        '1SUB', 'DUP', 10, 'NUMEQUAL',
      'UNTIL', 'DROP',
    );
    // Lanes j = 10..0: s_lo = w[j] + w[16 + j], s_hi = w[j]
    sb.push(null, 10);
    sb.op(12, keep11,
      'BEGIN',
        'DUP', 'TOALTSTACK',
        'DUP',                                        // j
        dW15 + 17, 2, 'PICK', 'SUB', 'PICK',          // w[j]
        'DUP',
        dW16Now + 3, 4, 'ROLL', 'SUB', 'PICK',        // w[16 + j] (consumes j!)
        'ADD',                                        // s_lo = w[j] + w[16 + j]
        'OVER',                                       // s_hi = w[j]
        AFN.ME_LANE_STEP, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        '1SUB', 'DUP', -1, 'NUMEQUAL',
      'UNTIL', 'DROP',
    );
    sb.dropTop(11);
    sb.op(0, Array.from({length: 16}, (_, j) => `tm${j}`),
      16, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    );
    sb.op(16, Array.from({length: 16}, (_, j) => `me${j}`), AFN.APPLY_ME_RAW, 'INVOKE');
    sb.push(null, 16);
    sb.op(17, 'meSum', AFN.HORNER_VEC, 'INVOKE');
    sb.roll('qMeAll'); sb.roll('S_wn16'); sb.op(2, null, MULE_PK, 'INVOKE');
    sb.roll('meSum'); sb.op(2, null, AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE');
    mergeGroup('a16', null);
  }

  // ---- Group A1 (`10` constraints, indices 5..14, selector `p7` = `q_fr`) ----
  {
    sb.pick('w17');
    for (let k = 2; k < 8; k++) {
      sb.pick(`w${16 + k}`); sb.op(2, null, k, 'MUL', 'ADD');
    }
    sb.pick('p0'); sb.op(2, 'fIdxC', AFN.SUB_P, 'INVOKE', CANON17, 'INVOKE');
    sb.pick('w16');
    for (let k = 1; k < 8; k++) { sb.pick(`w${16 + k}`); sb.op(2, null, 'ADD'); }
    sb.op(1, 'fSumC', ...P_PK_M1_OPS, 'ADD', CANON17, 'INVOKE');

    sb.emit(0, 'TOALTSTACK');
    sb.roll('fIdxC'); hpush();
    sb.roll('fSumC'); hpush();
    // Contiguous loop k = 7..0: `w[16+k] * (1 - w[16+k])`
    const dW23 = sb.depth('w23');
    sb.push(null, dW23); sb.push(null, 8);
    sb.op(2, [],
      'BEGIN',
        'OVER', 2, 'ADD', 'PICK',
        'DUP', ...P_PK_P1_OPS, 'SWAP', 'SUB', MULE_RAW, 'INVOKE',
        AFN.HPUSH_RT, 'INVOKE',
        'SWAP', '1ADD', 'SWAP', '1SUB', 'DUP', 'NOT',
      'UNTIL', '2DROP',
    );
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a10', 'p7');
  }

  // ---- Group 1 (`5` constraints, indices 0..4, selector `qOther`) ----
  {
    // c[0] = b0 + 2*b1 + 4*b2 + 8*b3 - p5, c[1..4] = b_k*(1 - b_k)
    sb.emit(0, 'TOALTSTACK');
    for (let k = 3; k >= 0; k--) {
      sb.pick(`w${28 + k}`); sb.pick(`omB${k}`); sb.op(2, null, MULE_PK, 'INVOKE'); hpush();
    }
    sb.pick('w28');
    sb.pick('w29'); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.pick('w30'); sb.op(2, null, 2, 'LSHIFTNUM', 'ADD');
    sb.pick('w31'); sb.op(2, null, 3, 'LSHIFTNUM', 'ADD');
    sb.pick('p5'); sb.op(2, null, 'SUB', P_PK, 'INVOKE', 'ADD', CANON17, 'INVOKE');
    hpush();
    sb.push(null, 'FROMALTSTACK', CANON17, 'INVOKE');
    mergeGroup('a5', 'qOther');
  }

  // ---------------- 7. Output `[airEval_24B || leafEqComb_24B]` (48 B) ----------------
  sb.roll('acc'); sb.op(1, null, PK17_TO_24, 'INVOKE');
  sb.roll('leafEq24'); sb.op(2, 'out48', 'CAT');
  sb.op(1, [], 'TOALTSTACK');
  sb.dropTop(sb.frame.length);
  sb.emit('FROMALTSTACK');

  def(entryId, ...sb.finish());

  const rawBlob = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) {
    return {blob: rawBlob, rawBytes: rawBlob.length, savedBytes: 0, entryId};
  }

  const allPinned = new Set([
    ...pinnedIds,
    ...(coreIdMap ? coreIdMap.values() : [MULE_PK, CANON17, P_PK, MULE_RAW, UNP_PK_CANON, PK17_TO_24, UNP_EF, COLSK, EVAL_EQ, ONE_M_PK]),
    AFN.HPUSH_RT, entryId, -1, -2, -3,
  ]);
  const frozenOrigIds = new Set([AFN.SBOX7_PK, AFN.RC_AT]);
  const cmp = compactProgramV2(rawBlob, {
    pinnedIds: allPinned,
    globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
    localOneBytePool,
    frozenOrigIds,
    profile,
    mode: 'size',
    minSave: 2,
    maxOutlines: 180,
    skipLoops: false,
  });
  return {
    blob: cmp.bytecode,
    rawBytes: rawBlob.length,
    savedBytes: rawBlob.length - cmp.bytecode.length,
    entryId,
    oneByteAssigned: cmp.oneByteAssigned,
    outlinesAdded: cmp.outlinesAdded,
  };
}

