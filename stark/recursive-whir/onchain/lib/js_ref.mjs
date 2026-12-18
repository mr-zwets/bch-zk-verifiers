// Pure-JS reference implementation & proof parser for recursive-whir Gate 2a Outer Non-ZK WHIR:
//   - Goldilocks F_p and F_{p^3} = F_p[X]/(X^3 - 7)
//   - Exact domain-separated SHA-256 Fiat-Shamir Transcript (Fix A: absorbs PUB96||CTX & INNER_CHAL)
//   - Outer Non-ZK M0=19 (8,192 x 64, N_NEXT=32, DEG_ZC=8, ZK=False, GKR=False)
//   - 3-Round SHA256-WHIR: LB0=8, K=[5,4,4], m_fin=6 (64 EFs = 1,536 B), Q=[27,18,15], H=[22,22,21], 0 B leaf salts
//   - Post-Order DFS pruned Merkle multiproof sharding (matches CashVM MERKLE_PRUNED!)
import {createHash} from 'node:crypto';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const W = 7n;
export const INV_2 = (P + 1n) / 2n;
export const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;

export const LOG_ROWS = 13;
export const N_ROWS = 1 << LOG_ROWS; // 8,192
export const LOG_COLS = 6;
export const N_COLS = 1 << LOG_COLS; // 64
export const LOG_NEXT = 5;
export const N_NEXT = 1 << LOG_NEXT; // 32 (cols 0..31)
export const DEG_ZC = 8;

export const M0 = 19; // LOG_ROWS (13) + LOG_COLS (6) = 19 (Non-ZK!)
export const LB0 = 9;
export const LOG_N0 = M0 + LB0; // 28
export const K0 = 5;
export const K1 = 4;
export const K2 = 4;
export const M1 = M0 - K0; // 14
export const M2 = M1 - K1; // 10
export const M_FINAL = M2 - K2; // 6
export const FINAL_LEN = 1 << M_FINAL; // 64 (1,536 B)

export const LOG_N1 = LOG_N0 - 1; // 27
export const LOG_N2 = LOG_N1 - 1; // 26
export const TREE0_H = LOG_N0 - K0; // 23
export const TREE1_H = LOG_N1 - K1; // 23
export const TREE2_H = LOG_N2 - K2; // 22
export const LEAF0_ELEMS = 1 << K0; // 32 base (256 B)
export const LEAF1_ELEMS = 1 << K1; // 16 EF   (384 B)
export const LEAF2_ELEMS = 1 << K2; // 16 EF   (384 B)

export const Q0 = 23;
export const Q1 = 16;
export const Q2 = 13;
export const SALT_BYTES = 0; // Non-ZK outer proof: 0 B leaf salts!

export const PUB_BYTES_LEN = 96;          // PROG_HASH(32) || STATE_IN(32) || STATE_OUT(32)
export const PROG_BYTES_LEN = 320;        // PROG_CTL(64) || PROG_IMM(256)
export const INNER_CHAL_ELEMS = 351;      // 351 canonical u64le elements < P (incl. col_eval[32] & next_eval[11])
export const INNER_CHAL_BYTES = INNER_CHAL_ELEMS * 8; // 2,808 B
export const OUT_EVALS_BYTES = (N_COLS + N_NEXT) * 24; // (64 + 32) * 24 = 2,304 B
export const FINAL_POLY_BYTES = FINAL_LEN * 24;        // 64 * 24 = 1,536 B

export const PROD_POW_CFG = {foldPow: [27, 27, 26], queryPow: [28, 28, 28]};
export const DEV_POW_CFG = {foldPow: [8, 8, 8], queryPow: [8, 8, 8]};

export const fMod = (a) => ((a % P) + P) % P;
export const fAdd = (a, b) => (a + b) % P;
export const fSub = (a, b) => (a - b + P) % P;
export const fMul = (a, b) => (a * b) % P;
export function fPow(base, exp) {
  let r = 1n, b = fMod(base), e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) r = (r * b) % P;
    b = (b * b) % P;
    e >>= 1n;
  }
  return r;
}
export const fInv = (a) => fPow(a, P - 2n);
export function twoAdicGen(logN) {
  let g = PRIMITIVE_ROOT_32;
  for (let i = logN; i < 32; i++) g = fMul(g, g);
  return g;
}

export const efZero = () => [0n, 0n, 0n];
export const efOne = () => [1n, 0n, 0n];
export const efFromBase = (x) => [fMod(x), 0n, 0n];
export const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
export const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
export const efNeg = (a) => [(P - a[0]) % P, (P - a[1]) % P, (P - a[2]) % P];
export const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
export const efAddBase = (a, s) => [fAdd(a[0], s), a[1], a[2]];
export const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
export const efSq = (a) => efMul(a, a);
export const efEq = (a, b) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];

export function sha256(...chunks) {
  const h = createHash('sha256');
  for (const c of chunks) h.update(c);
  return Uint8Array.from(h.digest());
}
export function u64le(v) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v), true);
  return b;
}
export function u32le(v) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, v >>> 0, true);
  return b;
}
export function u16le(v) {
  return Uint8Array.of(v & 0xff, (v >> 8) & 0xff);
}
export function readU64le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 8).getBigUint64(0, true);
}
export function readU32le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 4).getUint32(0, true);
}
export function readU16le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 2).getUint16(0, true);
}
export function readEF(buf, off) {
  return [readU64le(buf, off), readU64le(buf, off + 8), readU64le(buf, off + 16)];
}
export function encodeEF(e) {
  return Uint8Array.from(Buffer.concat([u64le(e[0]), u64le(e[1]), u64le(e[2])]));
}
export function bitrev(x, bits) {
  let r = 0;
  for (let i = 0; i < bits; i++) {
    r = (r << 1) | (x & 1);
    x >>= 1;
  }
  return r;
}

export function normPow3(v) {
  return Array.isArray(v) ? v : [v, v, v];
}

export function domainHeader(cfg) {
  const fp = normPow3(cfg.foldPow);
  const qp = normPow3(cfg.queryPow);
  const h = new Uint8Array(32);
  h.set(Buffer.from('rec1-whir0'), 0);
  h[10] = M0;
  h[11] = LB0;
  h[12] = K0;
  h[13] = K1;
  h[14] = K2;
  h[15] = Q0;
  h[16] = Q1;
  h[17] = Q2;
  h[18] = M_FINAL;
  h[19] = N_COLS;
  h[20] = N_NEXT;
  h[21] = DEG_ZC;
  h[22] = 0; // Non-ZK, 0 B leaf salts, zero GKR
  h[23] = fp[0];
  h[24] = fp[1];
  h[25] = fp[2];
  h[26] = qp[0];
  h[27] = qp[1];
  h[28] = qp[2];
  h[29] = 0x02;
  h[30] = 0x00;
  h[31] = 0x01;
  return h;
}

export class Transcript {
  constructor(cfg) {
    this.st = sha256(domainHeader(cfg));
  }
  observe(bytes) {
    this.st = sha256(this.st, Uint8Array.of(0), bytes);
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
  grindPow(bits) {
    if (bits === 0) return new Uint8Array(0);
    const thresh = (1 << (32 - bits)) >>> 0;
    const buf = new Uint8Array(41);
    buf.set(this.st, 0);
    buf[32] = 3;
    const dv = new DataView(buf.buffer);
    for (let nonce = 0n; ; nonce++) {
      dv.setBigUint64(33, nonce, true);
      const h = sha256(buf);
      if (readU32le(h, 0) < thresh) {
        this.st = h;
        return Uint8Array.from(buf.subarray(33, 41));
      }
    }
  }
  verifyPow(bits, nonceBytes) {
    if (bits === 0) return true;
    const h = sha256(this.st, Uint8Array.of(3), nonceBytes);
    const v = readU32le(h, 0);
    const ok = v < ((1 << (32 - bits)) >>> 0);
    this.st = h;
    return ok;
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

export function evalFinalMleJS(fpolyBytes, alphaFin) {
  let vals = Array.from({length: FINAL_LEN}, (_, i) => readEF(fpolyBytes, i * 24));
  for (const r of alphaFin) {
    const next = [];
    for (let i = 0; i < vals.length; i += 2) {
      next.push(efAdd(vals[i], efMul(r, vals[i + 1])));
    }
    vals = next;
  }
  return vals[0];
}

export function evalEqJS(a, b) {
  let acc = efOne();
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub(efOne(), a[i]), efSub(efOne(), b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

export function powVecEF(u, m) {
  const out = [];
  let cur = u;
  for (let i = 0; i < m; i++) { out.push(cur); cur = efSq(cur); }
  return out;
}

export function powVecBase(u, m) {
  const out = [];
  let cur = u;
  for (let i = 0; i < m; i++) { out.push([cur, 0n, 0n]); cur = fMul(cur, cur); }
  return out;
}

export function evalPolyEF(c, x) {
  let acc = efZero();
  for (let i = c.length - 1; i >= 0; i--) acc = efAdd(efMul(acc, x), c[i]);
  return acc;
}

export function hornerEF(vals, alpha) {
  let acc = efZero();
  for (let i = vals.length - 1; i >= 0; i--) acc = efAdd(efMul(acc, alpha), vals[i]);
  return acc;
}

export function foldLeafBaseK5(leafBytes, leafIdx, alphas0) {
  const wInvN0 = fInv(twoAdicGen(LOG_N0));
  let yBaseInv = fPow(wInvN0, leafIdx);
  const w5Inv = fInv(twoAdicGen(K0));
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(LEAF0_ELEMS / 2);
  for (let m = 0; m < LEAF0_ELEMS / 2; m++) {
    const v0 = readU64le(leafBytes, 16 * m);
    const v1 = readU64le(leafBytes, 16 * m + 8);
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(w5Inv, bitrev(m, K0 - 1));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  yBaseInv = fMul(yBaseInv, yBaseInv);
  for (let s = 1; s < K0; s++) {
    const pairs = 1 << (K0 - 1 - s);
    const wInv = fInv(twoAdicGen(K0 - s));
    const halfAs = efScale(alphas0[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, K0 - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

export function foldLeafEF(leafBytes, leafIdx, alphas, logN) {
  const k = alphas.length;
  const n = 1 << k;
  const wInvN = fInv(twoAdicGen(logN));
  let yBaseInv = fPow(wInvN, leafIdx);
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

/**
 * Full 13-bit cyclic +1 mod 8,192 shift bijection T(x, y):
 *   T(x, y) = 1 iff y == (x + 1) mod 2^13 for x, y in {0, 1}^13.
 */
export function evalShiftTRecJS(x, y) {
  const one = efOne();
  let noCarry = efZero();
  let carry = efOne();
  for (let i = 0; i < x.length; i++) {
    const omx = efSub(one, x[i]);
    const omy = efSub(one, y[i]);
    const eq1 = efAdd(efMul(x[i], y[i]), efMul(omx, omy));
    const nextNoCarry = efAdd(efMul(noCarry, eq1), efMul(carry, efMul(omx, y[i])));
    const nextCarry = efMul(carry, efMul(x[i], omy));
    noCarry = nextNoCarry;
    carry = nextCarry;
  }
  return efAdd(noCarry, carry);
}

/**
 * Outer Non-ZK M0=19 analytic weight EVAL_W0_REC:
 *   z[0..13]  = z_row (LOG_ROWS = 13)
 *   z[13..19] = z_col (LOG_COLS = 6, cols 0..63; next cols 0..31 have z[18] == 0)
 *   Zero Libra masks, zero z[0] witness/mask selector!
 */
export function evalW0RecJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (v) => efSub(efOne(), v);
  const zRow = z.slice(0, LOG_ROWS);
  let colWGamma = efOne(), gp = gammaCol;
  for (let b = 0; b < LOG_COLS; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(z[LOG_ROWS + b]), efMul(gp, z[LOG_ROWS + b])));
    gp = efSq(gp);
  }
  let colWBeta = om(z[LOG_ROWS + LOG_COLS - 1]); // (1 - z[18]) gates cols 0..31!
  let bp = betaSh;
  for (let b = 0; b < LOG_NEXT; b++) {
    colWBeta = efMul(colWBeta, efAdd(om(z[LOG_ROWS + b]), efMul(bp, z[LOG_ROWS + b])));
    bp = efSq(bp);
  }
  return efAdd(
    efMul(evalEqJS(rZc, zRow), colWGamma),
    efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta)),
  );
}

/**
 * Synthetic-valid Mock Recursive AIR (`mockRecAirJS`) matching `buildMockRecAirBody()` bit-for-bit!
 * Exercises degree-8 Zerocheck (deg-7 AIR * deg-1 eq(tau, x)) and binds EVERY SINGLE element of:
 *   rZc[0..13], colEval[0..64], nextEval[0..32], prog320, stateIn[0..4], stateOut[0..4], innerChal[0..222], alphaAir.
 */
export function mockRecAirBindS(colEval, nextEval, prog320, stateInBytes, stateOutBytes, innerChalBytes, alphaAir) {
  let s = efOne();
  // Fold colEval (64 EFs) & nextEval (32 EFs) in 4-EF groups: s = s * alpha + (v0 + 2*v1 + 4*v2 + 8*v3)
  const foldEFs4 = (arr) => {
    for (let i = 0; i < arr.length; i += 4) {
      let g = arr[i];
      g = efAdd(g, efScale(arr[i + 1], 2n));
      g = efAdd(g, efScale(arr[i + 2], 4n));
      g = efAdd(g, efScale(arr[i + 3], 8n));
      s = efAdd(efMul(s, alphaAir), g);
    }
  };
  foldEFs4(colEval);
  foldEFs4(nextEval);
  // Fold all 294 base-field words (stateIn[4], stateOut[4], progCtl[32], progImm[32], innerChal[222]) in F_p!
  const a0 = alphaAir[0];
  let sb = 1n;
  for (let i = 0; i < 4; i++) sb = fAdd(fMul(sb, a0), readU64le(stateInBytes, 8 * i));
  for (let i = 0; i < 4; i++) sb = fAdd(fMul(sb, a0), readU64le(stateOutBytes, 8 * i));
  for (let i = 0; i < 32; i++) sb = fAdd(fMul(sb, a0), BigInt(readU16le(prog320, 2 * i)));
  for (let i = 0; i < 32; i++) sb = fAdd(fMul(sb, a0), readU64le(prog320, 64 + 8 * i));
  for (let i = 0; i < INNER_CHAL_ELEMS; i++) sb = fAdd(fMul(sb, a0), readU64le(innerChalBytes, 8 * i));
  return efAdd(efMul(s, alphaAir), efFromBase(sb));
}

export function mockRecAirJS(rZc, colEval, nextEval, prog320, stateInBytes, stateOutBytes, innerChalBytes, alphaAir) {
  const one = efOne();
  const two = [2n, 0n, 0n];
  const s = mockRecAirBindS(colEval, nextEval, prog320, stateInBytes, stateOutBytes, innerChalBytes, alphaAir);

  // boolPoly(r) = sum_{j=0..12} alpha^(12 - j) * (r[j]*(1 - r[j]))^3 * (r[j] + 2)
  // Degree 7 in each r[j]; identically 0 on {0, 1}^13; non-zero on F_{p^3}^13!
  let bp = efZero();
  for (let j = 0; j < LOG_ROWS; j++) {
    const rj = rZc[j];
    const b = efMul(rj, efSub(one, rj));
    const b3 = efMul(efSq(b), b);
    const term = efMul(b3, efAdd(rj, two));
    bp = efAdd(efMul(bp, alphaAir), term);
  }

  const stIn0 = efFromBase(readU64le(stateInBytes, 0));
  const stOut0 = efFromBase(readU64le(stateOutBytes, 0));
  const chk0 = efSub(colEval[0], stIn0);
  const chk1 = efSub(colEval[32], stOut0);
  const d0 = efSub(colEval[0], nextEval[0]);
  const d0_2 = efSq(d0);
  const d0_4 = efSq(d0_2);
  const chk2 = efMul(efMul(d0_4, d0_2), d0); // d0^7

  let acc = efMul(s, bp);
  acc = efAdd(acc, chk0);
  acc = efAdd(acc, efMul(alphaAir, chk1));
  acc = efAdd(acc, efMul(efSq(alphaAir), chk2));
  return acc;
}

/**
 * Reconstruct all known nodes from a full BFS pruned multiproof, then extract a self-contained
 * pruned sibling list in exact POST-ORDER DFS order (matching CashVM MERKLE_PRUNED!).
 */
export function shardPrunedMultiproof(height, allLeaves, allSibs, subIndices) {
  const nodes = Array.from({length: height + 1}, () => new Map());
  let cur = allLeaves.map(([idx, h]) => { nodes[0].set(idx, h); return [idx, h]; });
  let sp = 0;
  for (let lvl = 0; lvl < height; lvl++) {
    const next = [];
    for (let i = 0; i < cur.length; ) {
      const [idx, h] = cur[i];
      if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1][0] === idx + 1) {
        const parent = sha256(h, cur[i + 1][1]);
        nodes[lvl + 1].set(idx >> 1, parent);
        next.push([idx >> 1, parent]);
        i += 2;
      } else {
        const sib = allSibs[sp++];
        nodes[lvl].set(idx ^ 1, sib);
        const parent = (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h);
        nodes[lvl + 1].set(idx >> 1, parent);
        next.push([idx >> 1, parent]);
        i += 1;
      }
    }
    cur = next;
  }
  if (sp !== allSibs.length) throw new Error('shardPrunedMultiproof: unused siblings');
  const root = cur[0][1];

  const subSibs = [];
  const stack = [];
  for (let k = 0; k < subIndices.length; k++) {
    let idx = subIndices[k];
    const stopLvl = k + 1 < subIndices.length
      ? 31 - Math.clz32((idx ^ subIndices[k + 1]) >>> 0)
      : height;
    let lvl = 0;
    while (lvl < stopLvl) {
      const savedLvl = stack.length > 0 ? stack[stack.length - 1] : height + 1;
      const target = Math.min(stopLvl, savedLvl);
      while (lvl < target) {
        const sib = nodes[lvl].get(idx ^ 1);
        if (!sib) throw new Error(`missing sibling at lvl=${lvl} idx=${idx ^ 1}`);
        subSibs.push(sib);
        idx >>= 1;
        lvl++;
      }
      if (lvl === savedLvl) {
        stack.pop();
        idx >>= 1;
        lvl++;
      }
    }
    if (k + 1 < subIndices.length) stack.push(stopLvl);
  }
  return {root, subSibs};
}

/**
 * Parse a complete outer Non-ZK M0=19 recursive-whir proof into all chunks & intermediate values
 * needed for the 10-input BCH-2026 transaction!
 *
 * `evalAirFn` defaults to `mockRecAirJS`, and can be overridden with Agent B's exact recursive AIR!
 */
export function parseRecOuterProof(proofBytes, pub96, prog320, ctxBytes32, innerChalBytes, cfg, evalAirFn = mockRecAirJS) {
  const proof = Uint8Array.from(proofBytes);
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };

  if (pub96.length !== PUB_BYTES_LEN) throw new Error('bad pub96 len');
  if (prog320.length !== PROG_BYTES_LEN) throw new Error('bad prog320 len');
  if (ctxBytes32.length !== 32) throw new Error('bad ctx32 len');
  if (innerChalBytes.length !== INNER_CHAL_BYTES) throw new Error('bad innerChal len');

  const tr = new Transcript(cfg);
  tr.observe(Buffer.concat([pub96, ctxBytes32]));
  tr.observe(innerChalBytes);

  const rt0 = take(32);
  tr.observe(rt0);

  // Outer Deg-8 Zerocheck (LOG_ROWS = 13, initial claim = 0, Non-ZK!)
  const alphaAir = tr.squeezeEF();
  const tau = Array.from({length: LOG_ROWS}, () => tr.squeezeEF());
  const zcStart = pos;
  let zcClaim = efZero();
  const rZc = [];
  for (let i = 0; i < LOG_ROWS; i++) {
    const gBytes = take(DEG_ZC * 24);
    tr.observe(gBytes);
    const c0 = readEF(gBytes, 0);
    const hi = [];
    let sumHi = efZero();
    for (let d = 2; d <= DEG_ZC; d++) {
      const cd = readEF(gBytes, (d - 1) * 24);
      hi.push(cd);
      sumHi = efAdd(sumHi, cd);
    }
    const c1 = efSub(efSub(zcClaim, efAdd(c0, c0)), sumHi);
    const ri = tr.squeezeEF();
    rZc.push(ri);
    zcClaim = evalPolyEF([c0, c1, ...hi], ri);
  }
  const zcPolys = proof.subarray(zcStart, pos);

  // outEvals = col_eval[0..64] || next_eval[0..32] (2,304 B; carried on IN 1 push 2!)
  const outEvals = take(OUT_EVALS_BYTES);
  tr.observe(outEvals);
  const colEval = Array.from({length: N_COLS}, (_, i) => readEF(outEvals, 24 * i));
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEF(outEvals, 24 * (N_COLS + i)));

  const stateInBytes = pub96.subarray(32, 64);
  const stateOutBytes = pub96.subarray(64, 96);
  const airV = evalAirFn(rZc, colEval, nextEval, prog320, stateInBytes, stateOutBytes, innerChalBytes, alphaAir, {
    progHash: pub96.subarray(0, 32),
    ctxBytes32,
  });
  const expZc = efMul(evalEqJS(tau, rZc), airV);
  if (!efEq(zcClaim, expZc)) throw new Error('Outer Deg-8 Zerocheck terminal equation failed!');

  // Outer Deg-2 Shift Sumcheck (LOG_ROWS = 13, Non-ZK!)
  const betaSh = tr.squeezeEF();
  const sigmaNext = hornerEF(nextEval, betaSh);
  let shClaim = sigmaNext;
  const shStart = pos;
  const rSh = [];
  for (let i = 0; i < LOG_ROWS; i++) {
    const g48 = take(48);
    tr.observe(g48);
    const c0 = readEF(g48, 0), c2 = readEF(g48, 24);
    const c1 = efSub(efSub(shClaim, efAdd(c0, c0)), c2);
    const ri = tr.squeezeEF();
    rSh.push(ri);
    shClaim = evalPolyEF([c0, c1, c2], ri);
  }
  const sigmaShiftBytes = take(24);
  tr.observe(sigmaShiftBytes);
  const sigmaShift = readEF(sigmaShiftBytes, 0);
  const tVal = evalShiftTRecJS(rZc, rSh);
  if (!efEq(shClaim, efMul(tVal, sigmaShift))) throw new Error('Outer Shift SC terminal equation failed!');

  // Combine into initial WHIR claim (Non-ZK: 2 terms!)
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();
  const sigmaCol = hornerEF(colEval, gammaCol);
  let whirClaim = efAdd(sigmaCol, efMul(eta, sigmaShift));

  const fp = normPow3(cfg.foldPow);
  const qp = normPow3(cfg.queryPow);
  const shAndWhirStart = shStart;

  const runDeg2Fold = (k, powBits) => {
    const alphas = [];
    for (let j = 0; j < k; j++) {
      const g48 = take(48);
      tr.observe(g48);
      if (powBits > 0 && !tr.verifyPow(powBits, take(8))) throw new Error(`Fold PoW failed at step ${j}`);
      const c0 = readEF(g48, 0), c2 = readEF(g48, 24);
      const c1 = efSub(efSub(whirClaim, efAdd(c0, c0)), c2);
      const a = tr.squeezeEF();
      alphas.push(a);
      whirClaim = evalPolyEF([c0, c1, c2], a);
    }
    return alphas;
  };

  // R0 (K0 = 5, TREE0_H = 22, Q0 = 27)
  const alphas0 = runDeg2Fold(K0, fp[0]);
  const rt1 = take(32); tr.observe(rt1);
  const zOod0 = tr.squeezeEF();
  const yOod0 = readEF(take(24), 0); tr.observe(encodeEF(yOod0));
  if (qp[0] > 0 && !tr.verifyPow(qp[0], take(8))) throw new Error('R0 query PoW failed');
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const gamma0 = tr.squeezeEF();

  // R1 (K1 = 4, TREE1_H = 22, Q1 = 18)
  const alphas1 = runDeg2Fold(K1, fp[1]);
  const rt2 = take(32); tr.observe(rt2);
  const zOod1 = tr.squeezeEF();
  const yOod1 = readEF(take(24), 0); tr.observe(encodeEF(yOod1));
  if (qp[1] > 0 && !tr.verifyPow(qp[1], take(8))) throw new Error('R1 query PoW failed');
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const q1Unique = [...new Set(q1Raw)].sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();

  // R2 (K2 = 4, TREE2_H = 21, Q2 = 15) + a_final (64 EFs = 1,536 B) + Final SC (6 rounds)
  const alphas2 = runDeg2Fold(K2, fp[2]);
  const fpOffInShAndWhir = pos - shAndWhirStart;
  const fpoly = take(FINAL_POLY_BYTES);
  tr.observe(fpoly);
  const alphaFin = runDeg2Fold(M_FINAL, 0);
  if (qp[2] > 0 && !tr.verifyPow(qp[2], take(8))) throw new Error('R2 query PoW failed');
  const q2Raw = tr.squeezeQueries(Q2, (1 << TREE2_H) - 1);
  const q2Unique = [...new Set(q2Raw)].sort((a, b) => a - b);

  // ProofHead for IN 0 = rt0(32) || zcPolys(2496) || shAndWhirSlice (NO outEvals — outEvals lives on IN 1!)
  const shAndWhirSlice = proof.subarray(shAndWhirStart, pos);
  const proofHead = Uint8Array.from(Buffer.concat([rt0, zcPolys, shAndWhirSlice]));
  const fpOffInHead = 32 + zcPolys.length + fpOffInShAndWhir;

  // Tree 0, Tree 1, Tree 2 leaves & siblings (0 B leaf salts!)
  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8);
    return {idx, raw, hash: sha256(raw), folded: foldLeafBaseK5(raw, idx, alphas0)};
  });
  const sib0Count = readU16le(take(2), 0);
  const sib0 = Array.from({length: sib0Count}, () => take(32));

  const t1Leaves = q1Unique.map((idx) => {
    const raw = take(LEAF1_ELEMS * 24);
    return {idx, raw, hash: sha256(raw), folded: foldLeafEF(raw, idx, alphas1, LOG_N1)};
  });
  const sib1Count = readU16le(take(2), 0);
  const sib1 = Array.from({length: sib1Count}, () => take(32));

  const t2Leaves = q2Unique.map((idx) => {
    const raw = take(LEAF2_ELEMS * 24);
    return {idx, raw, hash: sha256(raw), folded: foldLeafEF(raw, idx, alphas2, LOG_N2)};
  });
  const sib2Count = readU16le(take(2), 0);
  const sib2 = Array.from({length: sib2Count}, () => take(32));

  if (pos !== proof.length) throw new Error(`parseRecOuterProof trailing bytes: ${proof.length - pos}`);

  const zFull = [...alphas0, ...alphas1, ...alphas2, ...alphaFin];
  const z1 = zFull.slice(K0, M0);
  const z2 = zFull.slice(K0 + K1, M0);
  const wT22 = twoAdicGen(TREE0_H);

  let wFinalV = evalW0RecJS(zFull, rZc, rSh, gammaCol, betaSh, eta);
  wFinalV = efAdd(wFinalV, efMul(gamma0, evalEqJS(powVecEF(zOod0, M1), z1)));
  let g0p = efSq(gamma0);
  for (const idx of q0Unique) {
    wFinalV = efAdd(wFinalV, efMul(g0p, evalEqJS(powVecBase(fPow(wT22, idx), M1), z1)));
    g0p = efMul(g0p, gamma0);
  }
  wFinalV = efAdd(wFinalV, efMul(gamma1, evalEqJS(powVecEF(zOod1, M2), z2)));
  let g1p = efSq(gamma1);
  for (const idx of q1Unique) {
    wFinalV = efAdd(wFinalV, efMul(g1p, evalEqJS(powVecBase(fPow(wT22, idx), M2), z2)));
    g1p = efMul(g1p, gamma1);
  }

  return {
    rt0, rt1, rt2,
    proofHead, outEvals, fpOffInHead, fpoly,
    zFull, z1, z2, alphas0, alphas1, alphas2, alphaFin,
    rZc, rSh, tau, alphaAir, betaSh, gammaCol, eta,
    zOod0, gamma0, zOod1, gamma1,
    q0Raw, q0Unique, q1Raw, q1Unique, q2Raw, q2Unique,
    t0Leaves, sib0, t1Leaves, sib1, t2Leaves, sib2,
    airV, wFinalV, sigmaNext, tVal, sigmaCol,
  };
}
