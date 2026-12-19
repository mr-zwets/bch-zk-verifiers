// Direct CashVM (BCH-2026) 4-ary GKR-LogUp Verifier Library + Bit-Exact JS Prover & Reference
// for `BCH-RecCPU` (Gate 0a):
//   - Supports BOTH tree geometries cleanly via `logLeaves`:
//       * `logLeaves = 14` (16,384 = 4^7 leaves):
//           4-ary root Layer 0 (9 EFs = 216 B) + 6 4-ary layers (2+4+6+8+10+12 = 42 deg-5 SC rounds = 5,040 B)
//           + 6 child layers (6 * 192 B = 1,152 B) = 6,408 B proof
//       * `logLeaves = 15` (32,768 = 2 * 4^7 leaves):
//           binary root Layer 0 (5 EFs = 120 B) + 7 4-ary layers (1+3+5+7+9+11+13 = 49 deg-5 SC rounds = 5,880 B)
//           + 7 child layers (7 * 192 B = 1,344 B) = 7,344 B proof
//   - Full 128 B `PubStmtBytes` (16 u64le canonical Goldilocks words) binding into `(P_pub, Q_pub)`
//   - Layer-0 root check `(p_root * Q_pub + P_pub * q_root) == 0` + zero-denominator guard
//     `(q_root * Q_pub) * inv_den0 == 1` (single product inverse blocks ALL silent 0/0 forgeries!)
//   - Full SHA-256 Fiat-Shamir transcript (`OBS` / `SQZ_EF_PK`) matching `kernels.mjs`
//   - Unrolled `SC_DEG5` using `MULE_PK` + `MULE_RAW` + deferred `CANON17` (zero intermediate `CANON17`!)
import {asm} from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import {FN, SHL, P_PACKED} from '../../../recursive-rv32im/onchain/lib/kernels.mjs';
import {HFN, StackBuilder} from '../../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {
  P, W, fMod, fAdd, fSub, fMul, fInv,
  efZero, efOne, efAdd, efSub, efNeg, efScale, efMul, efSq, efEq,
  sha256, u64le, readU64le, readEF, encodeEF, evalEqJS, buildEqTableJS,
} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';

const B0 = Uint8Array.of(0);

export const PUB_WORDS = 16;
export const PUB_STMT_BYTES = PUB_WORDS * 8; // 128 B
export const TAG_PUB = 4n;

// Disjoint OP_DEFINE function IDs for `blob_gkr4` (zero collision with FN 1..57, HFN 35..56, or loader IDs < 0)
export const GFN = {
  SQZ_EF_PK: 0,       // 1-byte OP_0 ID! Most frequently invoked helper
  ADD_FRAC: 60,
  COMBINE4_KEEP: 61,
  LERP_PK: 62,
  UNP_EFS_CANON: 63,
  EVAL_EQ2_PQ: 64,
  SC_DEG5: 65,
  CALC_PUB_PQ: 66,
  GKR4_VERIFY: 67,
  EVAL_EQ_PK51: 68,
};

/**
 * Exact 4-ary GKR-LogUp tree geometry for any `logLeaves >= 2`.
 */
export function gkr4Geometry(logLeaves) {
  if (!Number.isInteger(logLeaves) || logLeaves < 2) {
    throw new Error(`gkr4Geometry: invalid logLeaves=${logLeaves}`);
  }
  const nLeaves = 1 << logLeaves;
  const rootIs4 = (logLeaves % 2) === 0;
  const r0Len = rootIs4 ? 2 : 1;
  const nLayers = (logLeaves - r0Len) / 2;
  const rootChildEfs = rootIs4 ? 8 : 4;
  const rootEfs = rootChildEfs + 1; // + inv_den0
  const rootChildBytes = rootChildEfs * 24;
  const rootBytes = rootEfs * 24;
  const layerVars = Array.from({length: nLayers}, (_, idx) => r0Len + 2 * idx);
  const totalScRounds = layerVars.reduce((a, b) => a + b, 0);
  const scBytes = totalScRounds * 5 * 24;
  const childBytes = nLayers * 8 * 24;
  const proofBytes = rootBytes + scBytes + childBytes;
  return {
    logLeaves,
    nLeaves,
    rootIs4,
    r0Len,
    nLayers,
    rootChildEfs,
    rootEfs,
    rootChildBytes,
    rootBytes,
    layerVars,
    totalScRounds,
    scBytes,
    childBytes,
    proofBytes,
  };
}

// =========================================================================
// Pure-JS Goldilocks^3 Reference Arithmetic & Transcript
// =========================================================================

/** Exact multiplicative inverse in F_{p^3} = F_p[X]/(X^3 - 7). */
export function efInv(a) {
  const [a0, a1, a2] = a;
  if (a0 === 0n && a1 === 0n && a2 === 0n) {
    throw new Error('efInv: division by zero');
  }
  const c0 = fSub(fMul(a0, a0), fMul(W, fMul(a1, a2)));
  const c1 = fSub(fMul(W, fMul(a2, a2)), fMul(a0, a1));
  const c2 = fSub(fMul(a1, a1), fMul(a0, a2));
  const norm = fAdd(
    fMul(a0, c0),
    fMul(W, fAdd(fMul(a1, c2), fMul(a2, c1))),
  );
  const invN = fInv(norm);
  return [fMul(c0, invN), fMul(c1, invN), fMul(c2, invN)];
}

export function addFracEF(p0, q0, p1, q1) {
  return [efAdd(efMul(p0, q1), efMul(p1, q0)), efMul(q0, q1)];
}

export function combine4FracEF(p, q) {
  const [p01, q01] = addFracEF(p[0], q[0], p[1], q[1]);
  const [p23, q23] = addFracEF(p[2], q[2], p[3], q[3]);
  return addFracEF(p01, q01, p23, q23);
}

/** SHA-256 Fiat-Shamir transcript matching CashVM `OBS` (`0x00`) & `SQZ_EF_PK` (`0x01`). */
export class Gkr4Transcript {
  constructor(stInit) {
    if (!(stInit instanceof Uint8Array) || stInit.length !== 32) {
      throw new Error('Gkr4Transcript: stInit must be 32 bytes');
    }
    this.st = Uint8Array.from(stInit);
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
}

export function gkr4DomainInit(logLeaves, rt0 = new Uint8Array(32)) {
  return sha256(Buffer.from('bch-reccpu-gkr4-v1'), Uint8Array.of(logLeaves), rt0);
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

/**
 * Compute `(P_pub, Q_pub) = sum_{i=0}^{15} 1 / d_i` from `pubStmtBytes` (128 B = 16 u64le < P)
 * and `(gammaLu, betaLu)`, where `d_i = gammaLu + TAG_PUB + i * betaLu + w_i * betaLu^2`.
 */
export function calcPubPQJS(pubStmtBytes, gammaLu, betaLu) {
  if (pubStmtBytes.length !== PUB_STMT_BYTES) {
    throw new Error(`calcPubPQJS: bad pubStmt len ${pubStmtBytes.length} != ${PUB_STMT_BYTES}`);
  }
  const beta2 = efSq(betaLu);
  let curG = [fAdd(gammaLu[0], TAG_PUB), gammaLu[1], gammaLu[2]];
  let pAcc = efZero();
  let qAcc = efOne();
  const denoms = [];
  for (let i = 0; i < PUB_WORDS; i++) {
    const w = readU64le(pubStmtBytes, i * 8);
    if (w >= P) throw new Error(`calcPubPQJS: non-canonical public word ${i} >= P`);
    const di = efAdd(curG, efScale(beta2, w));
    denoms.push(di);
    pAcc = efAdd(efMul(pAcc, di), qAcc);
    qAcc = efMul(qAcc, di);
    curG = efAdd(curG, betaLu);
  }
  return {pPub: pAcc, qPub: qAcc, denoms};
}

/** Interpolate degree-5 polynomial over F_{p^3} from `y[t] = p(t)` for `t = 0..5`. */
const INV_FACT_6 = [1n, 1n, 2n, 6n, 24n, 120n].map((f) => fInv(f));

function interpDeg5EF(ys) {
  const diff = ys.map((e) => [...e]);
  const newton = Array.from({length: 6}, () => efZero());
  newton[0] = diff[0];
  for (let k = 1; k < 6; k++) {
    for (let i = 5; i >= k; i--) {
      diff[i] = efSub(diff[i], diff[i - 1]);
    }
    newton[k] = efScale(diff[k], INV_FACT_6[k]);
  }
  const c = Array.from({length: 6}, () => efZero());
  let basis = [1n, 0n, 0n, 0n, 0n, 0n];
  for (let k = 0; k < 6; k++) {
    for (let d = 0; d <= k; d++) {
      c[d] = efAdd(c[d], efScale(newton[k], basis[d]));
    }
    if (k < 5) {
      const fk = BigInt(k);
      const next = [0n, 0n, 0n, 0n, 0n, 0n];
      for (let d = 0; d <= k; d++) {
        next[d + 1] = fAdd(next[d + 1], basis[d]);
        next[d] = fSub(next[d], fMul(basis[d], fk));
      }
      basis = next;
    }
  }
  return c;
}

function evalDeg5EF(c, x) {
  let acc = c[5];
  acc = efAdd(efMul(acc, x), c[4]);
  acc = efAdd(efMul(acc, x), c[3]);
  acc = efAdd(efMul(acc, x), c[2]);
  acc = efAdd(efMul(acc, x), c[1]);
  acc = efAdd(efMul(acc, x), c[0]);
  return acc;
}

function lerpEF(a, b, s) {
  return efAdd(a, efMul(s, efSub(b, a)));
}

function evalEq2PQ(ch, s0, s1) {
  const p01 = lerpEF(ch[0], ch[2], s0);
  const p23 = lerpEF(ch[4], ch[6], s0);
  const q01 = lerpEF(ch[1], ch[3], s0);
  const q23 = lerpEF(ch[5], ch[7], s0);
  return [lerpEF(p01, p23, s1), lerpEF(q01, q23, s1)];
}

/**
 * Generate a realistic balanced GKR-LogUp leaf table of size `2^logLeaves` where:
 *   - Leaves `0..15` carry `-1 / d_i` cancelling `PubStmtBytes` (`+1 / d_i`)
 *   - Remaining leaves carry cancelling non-trivial rational pairs so `sum_i p[i]/q[i] + P_pub/Q_pub == 0`
 *   - Every `q[i] != 0`
 */
export function makeBalancedGkr4Instance(logLeaves, pubStmtBytes, stInit) {
  const geo = gkr4Geometry(logLeaves);
  const tr = new Gkr4Transcript(stInit);
  tr.observe(pubStmtBytes);
  const gammaLu = tr.squeezeEF();
  const betaLu = tr.squeezeEF();
  const {denoms} = calcPubPQJS(pubStmtBytes, gammaLu, betaLu);

  const pLeaves = new Array(geo.nLeaves);
  const qLeaves = new Array(geo.nLeaves);
  const negOne = efNeg(efOne());
  for (let i = 0; i < PUB_WORDS; i++) {
    pLeaves[i] = negOne;
    qLeaves[i] = denoms[i];
  }
  for (let i = PUB_WORDS; i < geo.nLeaves; i += 2) {
    const k = BigInt(i);
    const num = [fMod(k * 131n + 7n), fMod(k * 53n + 3n), fMod(k * 17n + 1n)];
    const den = [fMod(k * 977n + 11n), fMod(k * 193n + 5n), fMod(k * 29n + 3n)];
    pLeaves[i] = num;
    qLeaves[i] = den;
    pLeaves[i + 1] = efNeg(num);
    qLeaves[i + 1] = den;
  }
  return {pLeaves, qLeaves, gammaLu, betaLu};
}

/**
 * Pure-JS 4-ary GKR-LogUp Prover supporting BOTH `logLeaves = 14` (4-ary root) and `logLeaves = 15` (binary root).
 */
export function proveGkr4JS(logLeaves, pLeaves, qLeaves, pubStmtBytes, stInit, opts = {}) {
  const geo = gkr4Geometry(logLeaves);
  if (pLeaves.length !== geo.nLeaves || qLeaves.length !== geo.nLeaves) {
    throw new Error(`proveGkr4JS: leaf count mismatch (${pLeaves.length} != ${geo.nLeaves})`);
  }

  const tr = new Gkr4Transcript(stInit);
  tr.observe(pubStmtBytes);
  const gammaLu = tr.squeezeEF();
  const betaLu = tr.squeezeEF();
  const {pPub, qPub} = calcPubPQJS(pubStmtBytes, gammaLu, betaLu);

  // Build layers bottom-up: layersP[nLayers] has len 2^logLeaves; layersP[0] has len 2^r0Len (4 or 2).
  const layersP = new Array(geo.nLayers + 1);
  const layersQ = new Array(geo.nLayers + 1);
  layersP[geo.nLayers] = pLeaves.slice();
  layersQ[geo.nLayers] = qLeaves.slice();

  for (let k = geo.nLayers - 1; k >= 0; k--) {
    const len = 1 << (geo.r0Len + 2 * k);
    const lp = new Array(len);
    const lq = new Array(len);
    const cp = layersP[k + 1];
    const cq = layersQ[k + 1];
    for (let i = 0; i < len; i++) {
      const b = 4 * i;
      const [po, qo] = combine4FracEF(
        [cp[b], cp[b + 1], cp[b + 2], cp[b + 3]],
        [cq[b], cq[b + 1], cq[b + 2], cq[b + 3]],
      );
      lp[i] = po;
      lq[i] = qo;
    }
    layersP[k] = lp;
    layersQ[k] = lq;
  }

  const outChunks = [];
  const pushEF = (e) => outChunks.push(encodeEF(e));

  // Layer 0 (4-ary if rootIs4 else binary)
  let rCur, pCur, qCur, pRoot, qRoot;
  if (geo.rootIs4) {
    const ch0 = [
      layersP[0][0], layersQ[0][0],
      layersP[0][1], layersQ[0][1],
      layersP[0][2], layersQ[0][2],
      layersP[0][3], layersQ[0][3],
    ];
    [pRoot, qRoot] = combine4FracEF(
      [ch0[0], ch0[2], ch0[4], ch0[6]],
      [ch0[1], ch0[3], ch0[5], ch0[7]],
    );
    const denAll = efMul(qRoot, qPub);
    const isZeroDen = efEq(denAll, efZero());
    const invDen0 = opts.forceInvDen0 ?? (isZeroDen ? efOne() : efInv(denAll));
    const ch0Bytes = Uint8Array.from(Buffer.concat(ch0.map(encodeEF)));
    outChunks.push(ch0Bytes);
    pushEF(invDen0);
    tr.observe(ch0Bytes);
    const s0 = tr.squeezeEF();
    const s1 = tr.squeezeEF();
    rCur = [s0, s1];
    [pCur, qCur] = evalEq2PQ(ch0, s0, s1);
  } else {
    const pl0 = layersP[0][0], ql0 = layersQ[0][0];
    const pr0 = layersP[0][1], qr0 = layersQ[0][1];
    [pRoot, qRoot] = addFracEF(pl0, ql0, pr0, qr0);
    const denAll = efMul(qRoot, qPub);
    const isZeroDen = efEq(denAll, efZero());
    const invDen0 = opts.forceInvDen0 ?? (isZeroDen ? efOne() : efInv(denAll));
    const r0Bytes = Uint8Array.from(Buffer.concat([pl0, ql0, pr0, qr0].map(encodeEF)));
    outChunks.push(r0Bytes);
    pushEF(invDen0);
    tr.observe(r0Bytes);
    const s0 = tr.squeezeEF();
    rCur = [s0];
    pCur = lerpEF(pl0, pr0, s0);
    qCur = lerpEF(ql0, qr0, s0);
  }

  let lam = tr.squeezeEF();
  let claim = efAdd(pCur, efMul(lam, qCur));

  // Layers k = 1..nLayers (all 4-ary)
  for (let k = 1; k <= geo.nLayers; k++) {
    const nVars = geo.layerVars[k - 1];
    const nNodes = 1 << nVars;
    const cp = layersP[k];
    const cq = layersQ[k];

    let eqCur = buildEqTableJS(rCur);
    let pCh = [new Array(nNodes), new Array(nNodes), new Array(nNodes), new Array(nNodes)];
    let qCh = [new Array(nNodes), new Array(nNodes), new Array(nNodes), new Array(nNodes)];
    for (let i = 0; i < nNodes; i++) {
      for (let j = 0; j < 4; j++) {
        pCh[j][i] = cp[4 * i + j];
        qCh[j][i] = cq[4 * i + j];
      }
    }

    const rSc = [];
    for (let round = 0; round < nVars; round++) {
      const half = 1 << (nVars - 1 - round);
      const ys = Array.from({length: 6}, () => efZero());

      for (let b = 0; b < half; b++) {
        const i0 = 2 * b;
        const i1 = i0 + 1;
        let curE = eqCur[i0];
        const dE = efSub(eqCur[i1], curE);
        const curP = [pCh[0][i0], pCh[1][i0], pCh[2][i0], pCh[3][i0]];
        const curQ = [qCh[0][i0], qCh[1][i0], qCh[2][i0], qCh[3][i0]];
        const dP = [0, 1, 2, 3].map((j) => efSub(pCh[j][i1], curP[j]));
        const dQ = [0, 1, 2, 3].map((j) => efSub(qCh[j][i1], curQ[j]));

        for (let t = 0; t < 6; t++) {
          const [po, qo] = combine4FracEF(curP, curQ);
          ys[t] = efAdd(ys[t], efMul(curE, efAdd(po, efMul(lam, qo))));
          if (t < 5) {
            curE = efAdd(curE, dE);
            for (let j = 0; j < 4; j++) {
              curP[j] = efAdd(curP[j], dP[j]);
              curQ[j] = efAdd(curQ[j], dQ[j]);
            }
          }
        }
      }

      const coeffs = interpDeg5EF(ys);
      const send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
      const msg120 = Uint8Array.from(Buffer.concat(send.map(encodeEF)));
      outChunks.push(msg120);
      tr.observe(msg120);

      let c1 = efSub(claim, efAdd(send[0], send[0]));
      for (let j = 1; j < 5; j++) c1 = efSub(c1, send[j]);
      const ri = tr.squeezeEF();
      rSc.push(ri);
      claim = evalDeg5EF([send[0], c1, send[1], send[2], send[3], send[4]], ri);

      const nE = new Array(half);
      const nP = [new Array(half), new Array(half), new Array(half), new Array(half)];
      const nQ = [new Array(half), new Array(half), new Array(half), new Array(half)];
      for (let b = 0; b < half; b++) {
        const i0 = 2 * b, i1 = i0 + 1;
        nE[b] = lerpEF(eqCur[i0], eqCur[i1], ri);
        for (let j = 0; j < 4; j++) {
          nP[j][b] = lerpEF(pCh[j][i0], pCh[j][i1], ri);
          nQ[j][b] = lerpEF(qCh[j][i0], qCh[j][i1], ri);
        }
      }
      eqCur = nE;
      pCh = nP;
      qCh = nQ;
    }

    const ch = [
      pCh[0][0], qCh[0][0],
      pCh[1][0], qCh[1][0],
      pCh[2][0], qCh[2][0],
      pCh[3][0], qCh[3][0],
    ];
    const ch192 = Uint8Array.from(Buffer.concat(ch.map(encodeEF)));
    outChunks.push(ch192);
    tr.observe(ch192);
    const s0 = tr.squeezeEF();
    const s1 = tr.squeezeEF();
    rCur = [s0, s1, ...rSc];
    [pCur, qCur] = evalEq2PQ(ch, s0, s1);

    lam = tr.squeezeEF();
    claim = efAdd(pCur, efMul(lam, qCur));
  }

  const proofBytes = Uint8Array.from(Buffer.concat(outChunks));
  if (proofBytes.length !== geo.proofBytes) {
    throw new Error(`proveGkr4JS: len ${proofBytes.length} != ${geo.proofBytes}`);
  }
  return {
    proofBytes,
    stFinal: tr.st,
    rLeaf: rCur,
    rLeafBytes: Uint8Array.from(Buffer.concat(rCur.map(encodeEF))),
    pLeaf: pCur,
    qLeaf: qCur,
    lamFinal: lam,
    lamFinalBytes: encodeEF(lam),
    finalClaim: claim,
    finalClaimBytes: encodeEF(claim),
    gammaLu,
    betaLu,
    pPub,
    qPub,
  };
}

/**
 * Independent Pure-JS 4-ary GKR-LogUp Verifier (bit-exact mirror of CashVM `GKR4_VERIFY`).
 */
export function verifyGkr4JS(logLeaves, proofBytes, pubStmtBytes, stInit) {
  const geo = gkr4Geometry(logLeaves);
  if (proofBytes.length !== geo.proofBytes) {
    throw new Error(`verifyGkr4JS: proof length ${proofBytes.length} != ${geo.proofBytes}`);
  }
  let pos = 0;
  const take = (n) => {
    if (pos + n > proofBytes.length) throw new Error('verifyGkr4JS: truncated proof');
    const s = proofBytes.subarray(pos, pos + n);
    pos += n;
    return s;
  };

  const tr = new Gkr4Transcript(stInit);
  tr.observe(pubStmtBytes);
  const gammaLu = tr.squeezeEF();
  const betaLu = tr.squeezeEF();
  const {pPub, qPub} = calcPubPQJS(pubStmtBytes, gammaLu, betaLu);

  let rCur, pCur, qCur;
  if (geo.rootIs4) {
    const ch192 = take(192);
    const inv24 = take(24);
    tr.observe(ch192);
    const ch = Array.from({length: 8}, (_, i) => readEFChecked(ch192, i * 24));
    const invDen0 = readEFChecked(inv24, 0);
    const [pRoot, qRoot] = combine4FracEF(
      [ch[0], ch[2], ch[4], ch[6]],
      [ch[1], ch[3], ch[5], ch[7]],
    );
    const [numAll, denAll] = addFracEF(pRoot, qRoot, pPub, qPub);
    if (!efEq(numAll, efZero())) throw new Error('verifyGkr4JS: Layer-0 4-ary grand sum != 0');
    if (!efEq(efMul(denAll, invDen0), efOne())) throw new Error('verifyGkr4JS: Layer-0 zero-denom guard failed');
    const s0 = tr.squeezeEF();
    const s1 = tr.squeezeEF();
    rCur = [s0, s1];
    [pCur, qCur] = evalEq2PQ(ch, s0, s1);
  } else {
    const r96 = take(96);
    const inv24 = take(24);
    tr.observe(r96);
    const [pl0, ql0, pr0, qr0] = Array.from({length: 4}, (_, i) => readEFChecked(r96, i * 24));
    const invDen0 = readEFChecked(inv24, 0);
    const [pRoot, qRoot] = addFracEF(pl0, ql0, pr0, qr0);
    const [numAll, denAll] = addFracEF(pRoot, qRoot, pPub, qPub);
    if (!efEq(numAll, efZero())) throw new Error('verifyGkr4JS: Layer-0 binary grand sum != 0');
    if (!efEq(efMul(denAll, invDen0), efOne())) throw new Error('verifyGkr4JS: Layer-0 zero-denom guard failed');
    const s0 = tr.squeezeEF();
    rCur = [s0];
    pCur = lerpEF(pl0, pr0, s0);
    qCur = lerpEF(ql0, qr0, s0);
  }

  let lam = tr.squeezeEF();
  let claim = efAdd(pCur, efMul(lam, qCur));

  for (let k = 1; k <= geo.nLayers; k++) {
    const nVars = geo.layerVars[k - 1];
    const rSc = [];
    for (let round = 0; round < nVars; round++) {
      const msg120 = take(120);
      tr.observe(msg120);
      const c0 = readEFChecked(msg120, 0);
      const c2 = readEFChecked(msg120, 24);
      const c3 = readEFChecked(msg120, 48);
      const c4 = readEFChecked(msg120, 72);
      const c5 = readEFChecked(msg120, 96);
      const c1 = efSub(efSub(efSub(efSub(efSub(claim, efAdd(c0, c0)), c2), c3), c4), c5);
      const ri = tr.squeezeEF();
      rSc.push(ri);
      claim = evalDeg5EF([c0, c1, c2, c3, c4, c5], ri);
    }
    const ch192 = take(192);
    const ch = Array.from({length: 8}, (_, i) => readEFChecked(ch192, i * 24));
    const [pOut, qOut] = combine4FracEF(
      [ch[0], ch[2], ch[4], ch[6]],
      [ch[1], ch[3], ch[5], ch[7]],
    );
    const eqV = evalEqJS(rCur, rSc);
    const expected = efMul(eqV, efAdd(pOut, efMul(lam, qOut)));
    if (!efEq(claim, expected)) {
      throw new Error(`verifyGkr4JS: layer ${k} sumcheck terminal mismatch`);
    }
    tr.observe(ch192);
    const s0 = tr.squeezeEF();
    const s1 = tr.squeezeEF();
    rCur = [s0, s1, ...rSc];
    [pCur, qCur] = evalEq2PQ(ch, s0, s1);
    lam = tr.squeezeEF();
    claim = efAdd(pCur, efMul(lam, qCur));
  }

  if (pos !== proofBytes.length) throw new Error('verifyGkr4JS: trailing bytes');

  return {
    stFinal: tr.st,
    rLeaf: rCur,
    rLeafBytes: Uint8Array.from(Buffer.concat(rCur.map(encodeEF))),
    pLeaf: pCur,
    qLeaf: qCur,
    lamFinal: lam,
    lamFinalBytes: encodeEF(lam),
    finalClaim: claim,
    finalClaimBytes: encodeEF(claim),
  };
}

// =========================================================================
// CashVM (BCH-2026) Direct 4-ary GKR-LogUp Verifier Bytecode Builder
// =========================================================================

function reorderFrame(sb, target) {
  if (sb.frame.length !== target.length) {
    throw new Error(`reorderFrame: len ${sb.frame.length} != ${target.length} ([${sb.frame}] vs [${target}])`);
  }
  for (const name of target) {
    if (sb.frame[sb.frame.length - 1] !== name || sb.frame.indexOf(name) !== sb.frame.length - 1) {
      sb.roll(name);
    }
  }
  for (let i = 0; i < target.length; i++) {
    if (sb.frame[i] !== target[i]) {
      throw new Error(`reorderFrame failed: got [${sb.frame}], want [${target}]`);
    }
  }
}

/**
 * Build `blob_gkr4` (`OP_DEFINE` library) for `logLeaves` (`14` = 4^7 or `15` = 2 * 4^7).
 * Depends ONLY on `blob1` (`buildCoreDefs()` + `buildRecCoreOpsDefs()`).
 *
 * `GFN.GKR4_VERIFY` ABI:
 *   Stack in:  [st_init_32B, pubStmt_128B, gkrProof]
 *   Stack out: [st_final_32B, r_leaf_(24*logLeaves)B, final_claim_24B, lam_final_24B]
 */
export function buildGkr4Blob({logLeaves}) {
  const geo = gkr4Geometry(logLeaves);
  const defs = [];
  const defsMeta = [];
  const def = (name, id, ...body) => {
    const bodyBytes = asm(...body);
    const full = asm(bodyBytes, id, 'DEFINE');
    defs.push(full);
    defsMeta.push({name, id, bodyBytes: bodyBytes.length, totalBytes: full.length});
  };

  // 0. SQZ_EF_PK: [st] -> [st', r_pk]  (canonical r_pk matching st'[0..24], zero altstack, zero PK_EF!)
  def('SQZ_EF_PK', GFN.SQZ_EF_PK,
    'BEGIN',
      Uint8Array.of(1), 'CAT', 'SHA256', 'DUP',
      8, 'SPLIT', 8, 'SPLIT', 8, 'SPLIT', 'DROP',
      'ROT', B0, 'CAT', 'BIN2NUM',
      'ROT', B0, 'CAT', 'BIN2NUM',
      'ROT', B0, 'CAT', 'BIN2NUM',
      '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN',
      'IF',
        SHL, 'LSHIFTNUM', 'ADD',
        SHL, 'LSHIFTNUM', 'ADD', 1,
      'ELSE',
        '2DROP', 'DROP', 0,
      'ENDIF',
    'UNTIL',
  );

  // 60. ADD_FRAC: [p0, q0, p1, q1] -> [p_out, q_out]
  //     p_out = CANON17(MULE_RAW(p0, q1) + MULE_RAW(p1, q0)), q_out = MULE_PK(q0, q1)
  def('ADD_FRAC', GFN.ADD_FRAC,
    2, 'PICK', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
    3, 'ROLL', HFN.MULE_RAW, 'INVOKE',
    'ROT', 'ROT', HFN.MULE_RAW, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE',
    'FROMALTSTACK',
  );

  // 61. COMBINE4_KEEP: [p0, q0, p1, q1, p2, q2, p3, q3] -> [p0..q3, p_out, q_out]
  def('COMBINE4_KEEP', GFN.COMBINE4_KEEP,
    7, 'PICK', 7, 'PICK', 7, 'PICK', 7, 'PICK',
    7, 'PICK', 7, 'PICK', 7, 'PICK', 7, 'PICK',
    GFN.ADD_FRAC, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK',
    GFN.ADD_FRAC, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK',
    GFN.ADD_FRAC, 'INVOKE',
  );

  // 62. LERP_PK: [a, b, s] -> [CANON17(a + MULE_RAW(s, b - a + P_PK))]
  def('LERP_PK', GFN.LERP_PK,
    'ROT', 'DUP', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD',
    HFN.MULE_RAW, 'INVOKE',
    'FROMALTSTACK', 'ADD', FN.CANON17, 'INVOKE',
  );

  // 63. UNP_EFS_CANON: [blob_24kB] -> [e_0, ..., e_{k-1}] (canonical < P on every limb!)
  def('UNP_EFS_CANON', GFN.UNP_EFS_CANON,
    'BEGIN',
      24, 'SPLIT', 'SWAP', HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // 64. EVAL_EQ2_PQ: [p0, q0, p1, q1, p2, q2, p3, q3, s0, s1] -> [p_next, q_next]
  {
    const sb = new StackBuilder(['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 's0', 's1']);
    sb.roll('p0'); sb.roll('p1'); sb.pick('s0'); sb.op(3, 'p01', GFN.LERP_PK, 'INVOKE');
    sb.roll('p2'); sb.roll('p3'); sb.pick('s0'); sb.op(3, 'p23', GFN.LERP_PK, 'INVOKE');
    sb.roll('p01'); sb.roll('p23'); sb.pick('s1'); sb.op(3, 'p_next', GFN.LERP_PK, 'INVOKE');
    sb.roll('q0'); sb.roll('q1'); sb.pick('s0'); sb.op(3, 'q01', GFN.LERP_PK, 'INVOKE');
    sb.roll('q2'); sb.roll('q3'); sb.roll('s0'); sb.op(3, 'q23', GFN.LERP_PK, 'INVOKE');
    sb.roll('q01'); sb.roll('q23'); sb.roll('s1'); sb.op(3, 'q_next', GFN.LERP_PK, 'INVOKE');
    if (sb.frame.join(',') !== 'p_next,q_next') {
      throw new Error('EVAL_EQ2_PQ frame mismatch: ' + sb.frame.join(','));
    }
    def('EVAL_EQ2_PQ', GFN.EVAL_EQ2_PQ, ...sb.finish());
  }

  // 68. EVAL_EQ_PK51: [a_51kB, b_51kB] -> [eq_pk] (canonical!)
  //     Operates directly on 51B packed EF chunks (1-op BIN2NUM instead of 17-op pk24To17 -> saves ~200k ops!)
  def('EVAL_EQ_PK51', GFN.EVAL_EQ_PK51,
    1, 'ROT', 'ROT',
    'BEGIN',
      51, 'SPLIT', 'TOALTSTACK', 'SWAP', 51, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', 'SWAP', 'BIN2NUM',
      '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 65. SC_DEG5 (Unrolled deg-5 Horner on pre-sliced layer SC blob, 4x MULE_PK + 1x MULE_RAW + 1x CANON17):
  //     [st, cl_pk, sc_blob_120kB] -> [st', cl_new, r_sc_51kB]
  //     Zero rounds counter, zero full-proof SPLIT copies, zero intermediate CANON17!
  def('SC_DEG5', GFN.SC_DEG5,
    new Uint8Array(0), 'TOALTSTACK',                             // alt: [r_sc_51]
    'BEGIN',
      120, 'SPLIT',                                              // [st(3), cl_pk(2), msg120(1), remSc(0)]
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',          // [cl_pk(3), msg120(2), remSc(1), st'(0)]
      GFN.SQZ_EF_PK, 'INVOKE',                                   // [cl_pk(4), msg120(3), remSc(2), st''(1), r_pk(0)]
      'DUP', 51, 'NUM2BIN', 'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      3, 'ROLL',                                                 // [cl_pk(4), remSc(3), st''(2), r_pk(1), msg120(0)]
      // Clean unrolled 5-EF canonical unpack (zero ROT/ROLL per EF!):
      24, 'SPLIT', 'SWAP', HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      HFN.UNP_PK_CANON, 'INVOKE',
      // [cl_pk(8), remSc(7), st''(6), r_pk(5), c0(4), c2(3), c3(2), c4(1), c5(0)]
      // sumAll = c5 + c4 + c3 + c2 + 2*c0; c1_b = cl_pk - sumAll + 6*P_PK (lanes in [6, 7*P-1], zero CANON17!)
      '2DUP', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD', 5, 'PICK', 'DUP', 'ADD', 'ADD',
      9, 'ROLL', 'SWAP', 'SUB', 6n * P_PACKED, 'ADD', 'TOALTSTACK',
      // Unrolled 5-step Horner: ((((c5*r + c4)*r + c3)*r + c2)*r + c1_b)*r + c0
      5, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD',                    // t4 < 2*P
      4, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD',                    // t3 < 2*P
      3, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD',                    // t2 < 2*P
      2, 'PICK', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',    // t1 < 8*P (lanes <= 8*P-2 => MULE_RAW < 120*P^2 < 2^135!)
      'ROT', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE',// cl_new canonical!
      // [remSc(2), st''(1), cl_new(0)] -> [st''(2), cl_new(1), remSc(0)]
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK',
  );

  // 66. CALC_PUB_PQ: [pubStmt_128B, gamma_pk, beta_pk] -> [P_pub, Q_pub]
  //     Computes sum_{i=0}^{15} 1 / (gamma + TAG_PUB + i*beta + w_i*beta^2) with canonical w_i < P check!
  //     Unrolls i=0 (P=1, Q=d_0) to skip 2 wasted muls, then loops i=1..15.
  {
    const sb = new StackBuilder(['rem', 'gamma', 'beta']);
    sb.pick('rem'); sb.op(1, [], 'SIZE', 'NIP', PUB_STMT_BYTES, 'NUMEQUALVERIFY');
    sb.pick('beta'); sb.pick('beta'); sb.op(2, 'beta2', FN.MULE_PK, 'INVOKE');
    sb.roll('gamma'); sb.op(1, 'curG', Number(TAG_PUB), 'ADD');
    // Unrolled i = 0: P = 1, Q = d_0 = CANON17(curG + beta2 * w_0)
    sb.roll('rem'); sb.op(1, ['rem', 'w0'], 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE');
    sb.pick('beta2'); sb.op(2, null, 'MUL');
    sb.pick('curG'); sb.op(2, 'Q', 'ADD', FN.CANON17, 'INVOKE');
    sb.roll('curG'); sb.pick('beta'); sb.op(2, 'curG', 'ADD');
    sb.push('P', 1);
    reorderFrame(sb, ['beta', 'beta2', 'P', 'Q', 'curG', 'rem']);
    sb.emit('BEGIN');
    {
      sb.op(1, ['rem', 'w'], 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE');
      sb.pick('beta2'); sb.op(2, null, 'MUL');
      sb.pick('curG'); sb.op(2, 'd', 'ADD', FN.CANON17, 'INVOKE');
      sb.roll('P'); sb.pick('d'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
      sb.pick('Q'); sb.op(2, 'P', 'ADD', FN.CANON17, 'INVOKE');
      sb.roll('Q'); sb.roll('d'); sb.op(2, 'Q', FN.MULE_PK, 'INVOKE');
      sb.roll('curG'); sb.pick('beta'); sb.op(2, 'curG', 'ADD');
      sb.roll('rem');
      if (sb.frame.join(',') !== 'beta,beta2,P,Q,curG,rem') {
        throw new Error('CALC_PUB_PQ loop frame mismatch: ' + sb.frame.join(','));
      }
      sb.emit('SIZE', 'NOT');
    }
    sb.emit('UNTIL');
    sb.dropTop(2); // drop rem, curG
    sb.op(2, [], 'TOALTSTACK', 'TOALTSTACK'); // alt: [Q, P]
    sb.dropTop(2); // drop beta2, beta
    sb.op(0, ['P', 'Q'], 'FROMALTSTACK', 'FROMALTSTACK');
    def('CALC_PUB_PQ', GFN.CALC_PUB_PQ, ...sb.finish());
  }

  // 67. GKR4_VERIFY: [st_init_32B, pubStmt_128B, gkrProof] -> [st_final_32B, r_leaf_24LB, final_claim_24B, lam_final_24B]
  {
    const sb = new StackBuilder(['st', 'pub', 'proof']);
    // 1. Exact proof byte-length check
    sb.pick('proof'); sb.op(1, [], 'SIZE', 'NIP', geo.proofBytes, 'NUMEQUALVERIFY');
    // 2. Observe PubStmtBytes & squeeze (gamma_lu, beta_lu)
    sb.roll('st'); sb.pick('pub'); sb.op(2, 'st', FN.OBS, 'INVOKE');
    sb.roll('st'); sb.op(1, ['st', 'gamma'], GFN.SQZ_EF_PK, 'INVOKE');
    sb.roll('st'); sb.op(1, ['st', 'beta'], GFN.SQZ_EF_PK, 'INVOKE');
    // 3. Compute (P_pub, Q_pub) from PubStmtBytes (128 B)
    sb.roll('pub'); sb.roll('gamma'); sb.roll('beta');
    sb.op(3, ['P_pub', 'Q_pub'], GFN.CALC_PUB_PQ, 'INVOKE');

    // 4. Layer 0 root check + zero-denominator guard + initial (r_cur_51, p_cur, q_cur)
    if (geo.rootIs4) {
      // 4-ary root (logLeaves = 14): 192 B children + 24 B inv_den0
      sb.roll('proof'); sb.op(1, ['ch192', 'proof'], 192, 'SPLIT');
      sb.roll('proof'); sb.op(1, ['inv24', 'proof'], 24, 'SPLIT');
      sb.roll('st'); sb.pick('ch192'); sb.op(2, 'st', FN.OBS, 'INVOKE');
      sb.roll('ch192');
      sb.op(1, ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3'], GFN.UNP_EFS_CANON, 'INVOKE');
      sb.op(8, ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 'p_root', 'q_root'], GFN.COMBINE4_KEEP, 'INVOKE');
      sb.roll('p_root'); sb.roll('q_root'); sb.roll('P_pub'); sb.roll('Q_pub');
      sb.op(4, ['numAll', 'denAll'], GFN.ADD_FRAC, 'INVOKE');
      sb.roll('numAll'); sb.op(1, [], 0, 'NUMEQUALVERIFY');
      sb.roll('denAll'); sb.roll('inv24'); sb.op(1, null, HFN.UNP_PK_CANON, 'INVOKE');
      sb.op(2, [], FN.MULE_PK, 'INVOKE', 1, 'NUMEQUALVERIFY');

      sb.roll('st'); sb.op(1, ['st', 's0'], GFN.SQZ_EF_PK, 'INVOKE');
      sb.pick('s0'); sb.op(1, 's0b', 51, 'NUM2BIN');
      sb.roll('st'); sb.op(1, ['st', 's1'], GFN.SQZ_EF_PK, 'INVOKE');
      sb.pick('s1'); sb.op(1, 's1b', 51, 'NUM2BIN');
      sb.roll('s0b'); sb.roll('s1b'); sb.op(2, 'r_cur', 'CAT');

      for (const n of ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 's0', 's1']) sb.roll(n);
      sb.op(10, ['p_cur', 'q_cur'], GFN.EVAL_EQ2_PQ, 'INVOKE');
    } else {
      // Binary root (logLeaves = 15): 96 B children + 24 B inv_den0
      sb.roll('proof'); sb.op(1, ['r96', 'proof'], 96, 'SPLIT');
      sb.roll('proof'); sb.op(1, ['inv24', 'proof'], 24, 'SPLIT');
      sb.roll('st'); sb.pick('r96'); sb.op(2, 'st', FN.OBS, 'INVOKE');
      sb.roll('r96');
      sb.op(1, ['pl0', 'ql0', 'pr0', 'qr0'], GFN.UNP_EFS_CANON, 'INVOKE');
      sb.pick('pl0'); sb.pick('ql0'); sb.pick('pr0'); sb.pick('qr0');
      sb.op(4, ['p_root', 'q_root'], GFN.ADD_FRAC, 'INVOKE');
      sb.roll('p_root'); sb.roll('q_root'); sb.roll('P_pub'); sb.roll('Q_pub');
      sb.op(4, ['numAll', 'denAll'], GFN.ADD_FRAC, 'INVOKE');
      sb.roll('numAll'); sb.op(1, [], 0, 'NUMEQUALVERIFY');
      sb.roll('denAll'); sb.roll('inv24'); sb.op(1, null, HFN.UNP_PK_CANON, 'INVOKE');
      sb.op(2, [], FN.MULE_PK, 'INVOKE', 1, 'NUMEQUALVERIFY');

      sb.roll('st'); sb.op(1, ['st', 's0'], GFN.SQZ_EF_PK, 'INVOKE');
      sb.pick('s0'); sb.op(1, 'r_cur', 51, 'NUM2BIN');
      sb.roll('pl0'); sb.roll('pr0'); sb.pick('s0'); sb.op(3, 'p_cur', GFN.LERP_PK, 'INVOKE');
      sb.roll('ql0'); sb.roll('qr0'); sb.roll('s0'); sb.op(3, 'q_cur', GFN.LERP_PK, 'INVOKE');
    }

    // 5. Initial lambda & claim, enter 4-ary layer loop (nVars tracked as scBytes = nVars * 120!)
    sb.roll('st'); sb.op(1, ['st', 'lam'], GFN.SQZ_EF_PK, 'INVOKE');
    sb.roll('p_cur'); sb.pick('lam'); sb.roll('q_cur');
    sb.op(3, 'claim', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    sb.push('scBytes', geo.r0Len * 120);

    const loopInv = ['scBytes', 'r_cur', 'lam', 'proof', 'st', 'claim'];
    reorderFrame(sb, loopInv);

    sb.emit('BEGIN');
    {
      // Pre-slice exact layer SC blob (scBytes = nVars * 120 B) -> avoids full-proof SPLIT per round!
      sb.roll('proof'); sb.pick('scBytes'); sb.op(2, ['scBlob', 'proof'], 'SPLIT');
      sb.roll('st'); sb.roll('claim'); sb.roll('scBlob');
      sb.op(3, ['st', 'claim', 'r_sc'], GFN.SC_DEG5, 'INVOKE');
      // Read 192 B child layer, unpack canonically, and compute 4-ary combine keeping children
      sb.roll('proof'); sb.op(1, ['ch192', 'proof'], 192, 'SPLIT');
      sb.pick('ch192');
      sb.op(1, ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3'], GFN.UNP_EFS_CANON, 'INVOKE');
      sb.op(8, ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 'p_out', 'q_out'], GFN.COMBINE4_KEEP, 'INVOKE');
      // Verify claim == eval_eq_pk51(r_cur, r_sc) * (p_out + lam * q_out)
      sb.roll('r_cur'); sb.pick('r_sc'); sb.op(2, 'eqV', GFN.EVAL_EQ_PK51, 'INVOKE');
      sb.roll('p_out'); sb.roll('lam'); sb.roll('q_out');
      sb.op(3, 'comb', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
      sb.roll('eqV'); sb.roll('comb'); sb.op(2, 'exp', FN.MULE_PK, 'INVOKE');
      sb.roll('claim'); sb.roll('exp'); sb.op(2, [], 'NUMEQUALVERIFY');
      // Observe ch192, squeeze (s0, s1), update r_cur = s0_51 || s1_51 || r_sc
      sb.roll('st'); sb.roll('ch192'); sb.op(2, 'st', FN.OBS, 'INVOKE');
      sb.roll('st'); sb.op(1, ['st', 's0'], GFN.SQZ_EF_PK, 'INVOKE');
      sb.pick('s0'); sb.op(1, 's0b', 51, 'NUM2BIN');
      sb.roll('st'); sb.op(1, ['st', 's1'], GFN.SQZ_EF_PK, 'INVOKE');
      sb.pick('s1'); sb.op(1, 's1b', 51, 'NUM2BIN');
      sb.roll('s0b'); sb.roll('s1b'); sb.op(2, null, 'CAT');
      sb.roll('r_sc'); sb.op(2, 'r_cur', 'CAT');
      // Evaluate bilinear child combination -> (p_next, q_next)
      for (const n of ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 's0', 's1']) sb.roll(n);
      sb.op(10, ['p_next', 'q_next'], GFN.EVAL_EQ2_PQ, 'INVOKE');
      // Squeeze next lambda & form next claim (on final layer: lam_final & final_claim!)
      sb.roll('st'); sb.op(1, ['st', 'lam'], GFN.SQZ_EF_PK, 'INVOKE');
      sb.roll('p_next'); sb.pick('lam'); sb.roll('q_next');
      sb.op(3, 'claim', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
      // Advance scBytes += 240 (2 more vars) and restore exact loop invariant
      sb.roll('scBytes'); sb.op(1, 'scBytes', 240, 'ADD');
      reorderFrame(sb, loopInv);
      sb.pick('scBytes'); sb.op(1, [], logLeaves * 120, 'NUMEQUAL');
    }
    sb.emit('UNTIL');

    // 6. Verify zero trailing proof bytes, convert r_leaf (51B chunks -> 24B chunks) & serialize outputs!
    sb.roll('proof'); sb.op(1, [], 'SIZE', 'NIP', 'NOT', 'VERIFY');
    sb.drop('scBytes');
    sb.roll('r_cur');
    sb.op(1, 'r_leaf_24B',
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        51, 'SPLIT', 'TOALTSTACK',
        17, 'SPLIT', 17, 'SPLIT',
        8, 'SPLIT', 'DROP', 'TOALTSTACK',
        8, 'SPLIT', 'DROP', 'TOALTSTACK',
        8, 'SPLIT', 'DROP',
        'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
        'CAT', 'FROMALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
    );
    sb.roll('claim'); sb.op(1, 'final_claim_24B', HFN.PK17_TO_24, 'INVOKE');
    sb.roll('lam'); sb.op(1, 'lam_final_24B', HFN.PK17_TO_24, 'INVOKE');
    reorderFrame(sb, ['st', 'r_leaf_24B', 'final_claim_24B', 'lam_final_24B']);
    def('GKR4_VERIFY', GFN.GKR4_VERIFY, ...sb.finish());
  }

  const blob = Uint8Array.from(defs.flatMap((d) => [...d]));
  return {blob, bytes: blob.length, defsMeta, geometry: geo};
}
