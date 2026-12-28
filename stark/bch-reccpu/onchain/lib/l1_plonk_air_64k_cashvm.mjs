// Exact JS Reference + CashVM (BCH-2026) Helpers for On-Chain `L1_PLONK_64K`
// (`65,536 x 32w + 8p`, `M_w = 21`, `M_pre = 19`, `LB0 = 10`, `K = [5/3, 4, 4]`,
//  `ds = [2, 2]`, `H = [26, 25, 23]`, `Q = [21, 16, 14]`, `M_FINAL = 8` = `256 EFs = 6,144 B`,
//  `pow <= 28` -> `128.3298 b` outer SHA-256 WHIR -> `128.3113 b` E2E at `K = 64`!).
//
// Reuses `buildL1PlonkAirBlob`, `buildFoldT0BaseK3Ops`, `buildEvalW0PlonkOps`,
// `evalL1PlonkAirJS`, `evalL1PlonkLeafJS`, `evalRowLo9JS` from `l1_plonk_air_cashvm.mjs`
// (all 100% length-agnostic!) with ZERO duplication!
import {
  P, fInv, fPow, twoAdicGen,
  efZero, efOne, efAdd, efSub, efNeg, efMul, efSq, efAddBase, efEq,
  sha256, readU64le, readU32le,
  evalEqJS, evalShiftTJS, evalFinalMleJS, evalPolyEF, powVecBase, powVecEF,
} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {verifyGkr4JS, gkr4Geometry} from './gkr4_cashvm.mjs';
import {
  L1P_LOG_COLS_W, L1P_N_COLS_W, L1P_LOG_COLS_P, L1P_N_COLS_P,
  L1P_LOG_NEXT_W, L1P_N_NEXT_W, L1P_DEG_ZC,
  PLONK_OUT_EVALS_BYTES, PLONK_PUB_STMT_BYTES, INV_8,
  evalRowLo9JS, evalL1PlonkAirJS, evalL1PlonkLeafJS,
  foldLeafBasePlonkJS, foldLeafEFPlonkJS,
  buildFoldT0BaseK3Ops, buildEvalW0PlonkOps, buildL1PlonkAirBlob,
} from './l1_plonk_air_cashvm.mjs';

export {
  L1P_LOG_COLS_W, L1P_N_COLS_W, L1P_LOG_COLS_P, L1P_N_COLS_P,
  L1P_LOG_NEXT_W, L1P_N_NEXT_W, L1P_DEG_ZC,
  PLONK_OUT_EVALS_BYTES, PLONK_PUB_STMT_BYTES, INV_8,
  buildFoldT0BaseK3Ops, buildEvalW0PlonkOps, buildL1PlonkAirBlob,
};

const B0 = Uint8Array.of(0);

// =========================================================================
// Exact Locked `L1_PLONK_64K` (`65,536 x 32w + 8p`) Parameters
// =========================================================================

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

export const PLONK64_M1 = L1P64_M_W - PLONK64_K_W;          // 16 (EVEN!)
export const PLONK64_M2 = PLONK64_M1 - PLONK64_K1;          // 12 (EVEN!)
export const PLONK64_M_FINAL = PLONK64_M2 - PLONK64_K2;     // 8
export const PLONK64_FINAL_LEN = 1 << PLONK64_M_FINAL;      // 256 EFs
export const PLONK64_FINAL_POLY_BYTES = PLONK64_FINAL_LEN * 24; // 6,144 B

export const PLONK64_LOG_N1 = PLONK64_LOG_N_W - PLONK64_DS0; // 29
export const PLONK64_LOG_N2 = PLONK64_LOG_N1 - PLONK64_DS1;  // 27
export const PLONK64_TREE0_H = PLONK64_LOG_N_W - PLONK64_K_W; // 26 (== LOG_N_PRE - K_PRE!)
export const PLONK64_TREE1_H = PLONK64_LOG_N1 - PLONK64_K1;   // 25
export const PLONK64_TREE2_H = PLONK64_LOG_N2 - PLONK64_K2;   // 23

export const PLONK64_LEAF_W_ELEMS = 1 << PLONK64_K_W;       // 32 base F
export const PLONK64_LEAF_PRE_ELEMS = 1 << PLONK64_K_PRE;   // 8 base F
export const PLONK64_LEAF1_ELEMS = 1 << PLONK64_K1;         // 16 EF
export const PLONK64_LEAF2_ELEMS = 1 << PLONK64_K2;         // 16 EF
export const PLONK64_LEAF_W_BYTES = PLONK64_LEAF_W_ELEMS * 8;     // 256 B
export const PLONK64_LEAF_PRE_BYTES = PLONK64_LEAF_PRE_ELEMS * 8; // 64 B
export const PLONK64_LEAF1_BYTES = PLONK64_LEAF1_ELEMS * 24;      // 384 B
export const PLONK64_LEAF2_BYTES = PLONK64_LEAF2_ELEMS * 24;      // 384 B

export const PLONK64_Q0 = 21;
export const PLONK64_Q1 = 16;
export const PLONK64_Q2 = 14;

export const W31_INV = fInv(twoAdicGen(PLONK64_LOG_N_W));
export const W29_INV = fInv(twoAdicGen(PLONK64_LOG_N_PRE)); // == W_LOG_N1_INV!
export const W27_INV = fInv(twoAdicGen(PLONK64_LOG_N2));
export const W26 = twoAdicGen(PLONK64_TREE0_H);
export const W25 = twoAdicGen(PLONK64_TREE1_H);
export const W23 = twoAdicGen(PLONK64_TREE2_H);

export const PLONK64_PROD_CFG = Object.freeze({foldPow: [28, 28, 28], queryPow: [28, 28, 28]});
export const PLONK64_DEV8_CFG = Object.freeze({foldPow: [8, 8, 8], queryPow: [8, 8, 8]});

/** Exact 32-byte domain header matching `outer_whir_plonk_64k.rs::OuterPlonk64KConfig::domain_header`. */
export function domainHeaderPlonk64(cfg) {
  const h = new Uint8Array(32);
  const tag = Buffer.from('l1plonk64\x01');
  h.set(tag, 0);
  h[10] = L1P64_M_W;
  h[11] = L1P64_M_PRE;
  h[12] = PLONK64_LB0;
  h[13] = PLONK64_K_W;
  h[14] = PLONK64_K_PRE;
  h[15] = PLONK64_K1;
  h[16] = PLONK64_K2;
  h[17] = PLONK64_DS0;
  h[18] = PLONK64_DS1;
  h[19] = PLONK64_Q0;
  h[20] = PLONK64_Q1;
  h[21] = PLONK64_Q2;
  h[22] = PLONK64_M_FINAL;
  h[23] = L1P_DEG_ZC;
  h[24] = cfg.foldPow[0];
  h[25] = cfg.foldPow[1];
  h[26] = cfg.foldPow[2];
  h[27] = cfg.queryPow[0];
  h[28] = cfg.queryPow[1];
  h[29] = cfg.queryPow[2];
  h[30] = L1P64_LOG_ROWS;
  h[31] = L1P_N_NEXT_W;
  return h;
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

export function evalW0Plonk64JS(z, rZc, rSh, gammaCol, betaSh, eta) {
  if (z.length !== L1P64_M_W) throw new Error(`evalW0Plonk64JS: z.length=${z.length} != ${L1P64_M_W}`);
  const ONE = efOne();
  const zRow = z.slice(L1P_LOG_COLS_W, L1P64_M_W);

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

class Plonk64Transcript {
  constructor(domHdr) { this.st = sha256(domHdr); }
  observe(bytes) { this.st = sha256(this.st, B0, bytes); }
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
  if (v0 >= P || v1 >= P || v2 >= P) throw new Error(`non-canonical EF limb >= P at ${off}`);
  return [v0, v1, v2];
}
function readFChecked(buf, off) {
  const v = readU64le(buf, off);
  if (v >= P) throw new Error(`non-canonical F >= P at ${off}`);
  return v;
}

/**
 * Parse and independently verify a real Rust `OuterPlonk64KProof::to_bytes` proof (`L1_PLONK_64K`),
 * returning all intermediate challenges, sliced proof segments, and Merkle openings for `tx-ivc.mjs`.
 */
export function parseOuterPlonk64KProof(proofBytes, rtPre, pubStmtBytes, cfg) {
  const buf = Uint8Array.from(proofBytes);
  const gkrGeo = gkr4Geometry(L1P64_LOG_ROWS);
  let pos = 0;
  const take = (n) => {
    if (pos + n > buf.length) throw new Error(`parseOuterPlonk64KProof: truncated at ${pos} (need ${n})`);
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

  const tr = new Plonk64Transcript(domainHeaderPlonk64(cfg));
  tr.observe(rtPre);
  tr.observe(rtW);
  const stGkrInit = Uint8Array.from(tr.st);

  // 1. GKR4-LogUp (`logLeaves = 16`, 8,280 B)
  const gkrV = verifyGkr4JS(L1P64_LOG_ROWS, gkr4Bytes, pubStmtBytes, stGkrInit);
  const trPeek = new Plonk64Transcript(domainHeaderPlonk64(cfg));
  trPeek.st = Uint8Array.from(stGkrInit);
  trPeek.observe(pubStmtBytes);
  const gammaLu = trPeek.squeezeEF();
  const betaLu = trPeek.squeezeEF();
  const gammaAir = betaLu;
  const betaAir = efNeg(efAddBase(gammaLu, 1n));
  const lamAir = efNeg(gkrV.lamFinal);
  tr.st = Uint8Array.from(gkrV.stFinal);

  // 2. Zerocheck (16 rounds deg-9)
  const alphaAir = tr.squeezeEF();
  const alphaLu = tr.squeezeEF();
  const tauZc = Array.from({length: L1P64_LOG_ROWS}, () => tr.squeezeEF());

  const zcStart = pos;
  let zcClaim = efMul(alphaLu, efNeg(gkrV.finalClaim));
  const rZc = [];
  for (let rd = 0; rd < L1P64_LOG_ROWS; rd++) {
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
    throw new Error('parseOuterPlonk64KProof: Zerocheck terminal check failed');
  }

  // 3. Shift Sumcheck (16 rounds deg-2)
  const betaSh = tr.squeezeEF();
  const sigmaNext = evalPolyEF(wNextEval, betaSh);
  let shClaim = sigmaNext;
  const shStart = pos;
  const rSh = [];
  for (let rd = 0; rd < L1P64_LOG_ROWS; rd++) {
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
    throw new Error('parseOuterPlonk64KProof: Shift sumcheck terminal check failed');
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

  // 5. WHIR Round 0 (`K_w = 5`, `H = 26`, `Q0 = 21`)
  const r0Start = pos;
  const alphas0 = [];
  for (let s = 0; s < PLONK64_K_W; s++) {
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
  const q0Raw = tr.squeezeQueries(PLONK64_Q0, ((1 << PLONK64_TREE0_H) - 1) >>> 0);
  const q0Unique = Array.from(new Set(q0Raw)).sort((a, b) => a - b);
  const gamma0 = tr.squeezeEF();
  const r0Bytes = buf.subarray(r0Start, pos);

  // 6. WHIR Round 1 (`K1 = 4`, `H = 25`, `Q1 = 16`)
  const r1Start = pos;
  const alphas1 = [];
  const r1ScMsgs = [];
  for (let s = 0; s < PLONK64_K1; s++) {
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
  const q1Raw = tr.squeezeQueries(PLONK64_Q1, ((1 << PLONK64_TREE1_H) - 1) >>> 0);
  const q1Unique = Array.from(new Set(q1Raw)).sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();
  const r1Bytes = buf.subarray(r1Start, pos);

  // 7. WHIR Round 2 (`K2 = 4`) + `a_final` (`256` EFs = `6,144 B`) + Final SC (`8` rds) + `q2_pow`
  const r2Start = pos;
  const alphas2 = [];
  const r2ScMsgs = [];
  for (let s = 0; s < PLONK64_K2; s++) {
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

  const aFinalBytes = take(PLONK64_FINAL_POLY_BYTES);
  const aFinal = Array.from({length: PLONK64_FINAL_LEN}, (_, i) => readEFChecked(aFinalBytes, i * 24));
  tr.observe(aFinalBytes);

  const finStart = pos;
  const alphasFin = [];
  const finScMsgs = [];
  for (let s = 0; s < PLONK64_M_FINAL; s++) {
    const msg = take(48);
    tr.observe(msg);
    const c0 = readEFChecked(msg, 0);
    const c2 = readEFChecked(msg, 24);
    const a = tr.squeezeEF();
    alphasFin.push(a);
    finScMsgs.push([c0, c2, a]);
  }
  if (cfg.queryPow[2] > 0) tr.verifyPow(cfg.queryPow[2], take(8));
  const q2Raw = tr.squeezeQueries(PLONK64_Q2, ((1 << PLONK64_TREE2_H) - 1) >>> 0);
  const q2Unique = Array.from(new Set(q2Raw)).sort((a, b) => a - b);
  const finBytes = buf.subarray(finStart, pos);

  // 8. Merkle Openings (`Tree_w`, `Tree_pre`, `Tree1`, `Tree2`)
  const t0WLeaves = q0Unique.map((idx) => {
    const raw = take(PLONK64_LEAF_W_BYTES);
    for (let i = 0; i < PLONK64_LEAF_W_ELEMS; i++) readFChecked(raw, i * 8);
    return {idx, raw, hash: sha256(raw), folded: foldLeafBasePlonkJS(raw, idx, PLONK64_LOG_N_W, alphas0)};
  });
  const nSibW = takeU16();
  const sibW = Array.from({length: nSibW}, () => take(32));

  const t0PLeaves = q0Unique.map((idx) => {
    const raw = take(PLONK64_LEAF_PRE_BYTES);
    for (let i = 0; i < PLONK64_LEAF_PRE_ELEMS; i++) readFChecked(raw, i * 8);
    return {idx, raw, hash: sha256(raw), folded: foldLeafBasePlonkJS(raw, idx, PLONK64_LOG_N_PRE, alphas0.slice(0, PLONK64_K_PRE))};
  });
  const nSibP = takeU16();
  const sibP = Array.from({length: nSibP}, () => take(32));

  const t1Leaves = q1Unique.map((idx) => {
    const raw = take(PLONK64_LEAF1_BYTES);
    for (let i = 0; i < PLONK64_LEAF1_ELEMS; i++) readEFChecked(raw, i * 24);
    return {idx, raw, hash: sha256(raw), folded: foldLeafEFPlonkJS(raw, idx, PLONK64_LOG_N1, alphas1)};
  });
  const nSib1 = takeU16();
  const sib1 = Array.from({length: nSib1}, () => take(32));

  const t2Leaves = q2Unique.map((idx) => {
    const raw = take(PLONK64_LEAF2_BYTES);
    for (let i = 0; i < PLONK64_LEAF2_ELEMS; i++) readEFChecked(raw, i * 24);
    return {idx, raw, hash: sha256(raw), folded: foldLeafEFPlonkJS(raw, idx, PLONK64_LOG_N2, alphas2)};
  });
  const nSib2 = takeU16();
  const sib2 = Array.from({length: nSib2}, () => take(32));

  if (pos !== buf.length) {
    throw new Error(`parseOuterPlonk64KProof: trailing bytes ${buf.length - pos}`);
  }

  // Finish WHIR claim verification!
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

  const zFull = [...alphas0, ...alphas1, ...alphas2, ...alphasFin];
  const z1 = zFull.slice(PLONK64_K_W);
  const z2 = zFull.slice(PLONK64_K_W + PLONK64_K1);

  const w0Eval = evalW0Plonk64JS(zFull, rZc, rSh, gammaCol, betaSh, eta);
  let wFinal = efAdd(w0Eval, efMul(gamma0, evalEqJS(powVecEF(zOod0, PLONK64_M1), z1)));
  let gw0 = efSq(gamma0);
  for (const idx of q0Unique) {
    wFinal = efAdd(wFinal, efMul(gw0, evalEqJS(powVecBase(fPow(W26, idx), PLONK64_M1), z1)));
    gw0 = efMul(gw0, gamma0);
  }
  wFinal = efAdd(wFinal, efMul(gamma1, evalEqJS(powVecEF(zOod1, PLONK64_M2), z2)));
  let gw1 = efSq(gamma1);
  for (const idx of q1Unique) {
    wFinal = efAdd(wFinal, efMul(gw1, evalEqJS(powVecBase(fPow(W25, idx), PLONK64_M2), z2)));
    gw1 = efMul(gw1, gamma1);
  }
  const fFinal = evalFinalMleJS(aFinalBytes, alphasFin);
  if (!efEq(efMul(wFinal, fFinal), whirClaim)) {
    throw new Error('parseOuterPlonk64KProof: terminal wFinal * fFinal != whirClaim');
  }

  const proofHead = Uint8Array.from(Buffer.concat([rtW, zcBytes, shBytes, r0Bytes, r1Bytes, r2PreBytes, finBytes]));
  return {
    rtW, rt1, rt2, gkr4Bytes, gkrV, outEvals, aFinalBytes, aFinal, proofHead,
    alphaAir, alphaLu, betaSh, gammaCol, eta, betaPre,
    zOod0, gamma0, zOod1, gamma1,
    rZc, rSh, zFull, z1, z2, alphas0, alphas1, alphas2, alphasFin,
    q0Raw, q0Unique, q1Raw, q1Unique, q2Raw, q2Unique,
    t0WLeaves, sibW, t0PLeaves, sibP, t1Leaves, sib1, t2Leaves, sib2,
    airEval, leafEqComb, sigmaNext, tVal, sigmaColW, sigmaColP, wFinal, fFinal, whirClaim,
  };
}
