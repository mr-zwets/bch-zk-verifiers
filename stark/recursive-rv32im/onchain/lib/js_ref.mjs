// Pure-JS reference implementation & proof parser for REC3-RV32IM-v1 Outer Non-ZK WHIR:
//   - Goldilocks F_p and F_{p^3} = F_p[X]/(X^3 - 7)
//   - Outer Non-ZK M0=19 (8,192 x 64, N_NEXT=32, DEG_ZC=9, ZK=False, GKR=False)
//   - 3-Round SHA256-WHIR: LB0=9, K=[5,4,4], m_fin=6 (64 EFs = 1,536 B), Q=[23,16,13], H=[23,23,22], 0 B leaf salts
//   - Post-Order DFS pruned Merkle multiproof sharding (matches CashVM MERKLE_PRUNED!)
import {createHash} from 'node:crypto';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const W = 7n;
export const INV_2 = (P + 1n) / 2n;
export const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;

// Outer Recursive AIR geometry (REC3-RV32IM-v1)
export const OUTER_LOG_ROWS = 13;
export const OUTER_N_ROWS = 1 << OUTER_LOG_ROWS; // 8,192
export const OUTER_LOG_COLS = 6;
export const OUTER_N_COLS = 1 << OUTER_LOG_COLS; // 64
export const OUTER_LOG_NEXT = 5;
export const OUTER_N_NEXT = 32;                  // cols 0..31 (16 state + 15 carries + trit)
export const OUTER_DEG_ZC = 9;                   // S-box deg 8 * eq_tau deg 1 = 9
export const PUB_STMT_BYTES = 180;               // prog_hash[40]||pc[4]||exit[4]||n_in[1]||n_out[1]||rsv[2]||pub_in[32]||pub_out[64]||ctx[32]

// Backwards-compatible short aliases matching outer geometry
export const LOG_ROWS = OUTER_LOG_ROWS;
export const N_ROWS = OUTER_N_ROWS;
export const LOG_COLS = OUTER_LOG_COLS;
export const N_COLS = OUTER_N_COLS;
export const N_NEXT = OUTER_N_NEXT;
export const DEG_ZC = OUTER_DEG_ZC;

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

export const INNER_CHAL_F_ELEMS = 619;
export const INNER_CHAL_F_BYTES = INNER_CHAL_F_ELEMS * 8; // 4,952 B
export const INNER_CHAL_Q_COUNT = 39;                     // 23 + 16 u24le (< 2^20)
export const INNER_CHAL_Q_BYTES = INNER_CHAL_Q_COUNT * 3; // 117 B
export const INNER_CHAL_BYTES = INNER_CHAL_F_BYTES + INNER_CHAL_Q_BYTES; // 5,069 B
export const OUT_EVALS_BYTES = (OUTER_N_COLS + OUTER_N_NEXT) * 24; // (64 + 32) * 24 = 2,304 B
export const FINAL_POLY_BYTES = FINAL_LEN * 24;                    // 64 * 24 = 1,536 B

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
export function u24le(v) {
  return Uint8Array.of(v & 0xff, (v >> 8) & 0xff, (v >> 16) & 0xff);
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
export function readU24le(buf, off) {
  return buf[off] | (buf[off + 1] << 8) | (buf[off + 2] << 16);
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
  h.set(Buffer.from('rec3-whir0'), 0);
  h[10] = M0;
  h[11] = LB0;
  h[12] = K0;
  h[13] = K1;
  h[14] = K2;
  h[15] = Q0;
  h[16] = Q1;
  h[17] = Q2;
  h[18] = M_FINAL;
  h[19] = OUTER_N_COLS;
  h[20] = OUTER_N_NEXT;
  h[21] = OUTER_DEG_ZC;
  h[22] = 0; // Non-ZK, 0 B leaf salts, zero GKR
  h[23] = fp[0];
  h[24] = fp[1];
  h[25] = fp[2];
  h[26] = qp[0];
  h[27] = qp[1];
  h[28] = qp[2];
  h[29] = 0x03;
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
  const n = 1 << alphaFin.length;
  let vals = Array.from({length: n}, (_, i) => readEF(fpolyBytes, i * 24));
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
  if (a.length !== b.length) throw new Error(`evalEqJS length mismatch: ${a.length} != ${b.length}`);
  let acc = efOne();
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub(efOne(), a[i]), efSub(efOne(), b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

export function buildEqTableJS(r) {
  const m = r.length;
  const out = new Array(1 << m);
  out[0] = efOne();
  for (let b = 0; b < m; b++) {
    const rb = r[b];
    const om = efSub(efOne(), rb);
    const half = 1 << b;
    for (let i = half - 1; i >= 0; i--) {
      const v = out[i];
      out[i] = efMul(v, om);
      out[i + half] = efMul(v, rb);
    }
  }
  return out;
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
 * Full L-bit cyclic +1 mod 2^L shift bijection T(x, y):
 *   T(x, y) = 1 iff y == (x + 1) mod 2^L for x, y in {0, 1}^L.
 * Works identically for outer L=13 (8,192 rows) AND inner L=9 (512 rows)!
 */
export function evalShiftTJS(x, y) {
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
export const evalShiftTRecJS = evalShiftTJS;

/**
 * Outer Non-ZK M0=19 analytic weight EVAL_W0_REC for REC3-RV32IM-v1:
 *   z[0..13]  = z_row (OUTER_LOG_ROWS = 13)
 *   z[13..19] = z_col (OUTER_LOG_COLS = 6, cols 0..63)
 *   N_NEXT = 32 (cols 0..31, power-of-2!):
 *     col_w_beta = (1 - z[18]) * prod_{b=0..4} ((1 - z[13+b]) + beta_sh^(2^b) * z[13+b])
 */
export function evalW0RecJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (v) => efSub(efOne(), v);
  const zRow = z.slice(0, OUTER_LOG_ROWS);
  const zCol = z.slice(OUTER_LOG_ROWS, M0);

  let colWGamma = efOne(), gp = gammaCol;
  for (let b = 0; b < OUTER_LOG_COLS; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(zCol[b]), efMul(gp, zCol[b])));
    gp = efSq(gp);
  }

  let colWBeta = om(zCol[OUTER_LOG_COLS - 1]), bp = betaSh;
  for (let b = 0; b < OUTER_LOG_NEXT; b++) {
    colWBeta = efMul(colWBeta, efAdd(om(zCol[b]), efMul(bp, zCol[b])));
    bp = efSq(bp);
  }

  return efAdd(
    efMul(evalEqJS(rZc, zRow), colWGamma),
    efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta)),
  );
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
 * Parse a complete outer Non-ZK M0=19, N_NEXT=32, DEG_ZC=9 REC3-RV32IM-v1 proof.
 * Matches `outer_whir.rs::verify_outer_whir` 100% bit-for-bit:
 *   tr.observe(pubStmtBytes(180 B)) -> tr.observe(sha256(innerChalBytes(5,069 B))) -> tr.observe(rt0)
 */
export function parseRecOuterProof(proofBytes, pubStmtBytes, innerChalBytes, cfg, evalAirFn) {
  const proof = Uint8Array.from(proofBytes);
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };

  if (pubStmtBytes.length !== PUB_STMT_BYTES) throw new Error(`bad pubStmt len ${pubStmtBytes.length}`);
  if (innerChalBytes.length !== INNER_CHAL_BYTES) throw new Error(`bad innerChal len ${innerChalBytes.length}`);

  const tr = new Transcript(cfg);
  tr.observe(pubStmtBytes);
  tr.observe(sha256(innerChalBytes));

  const rt0 = take(32);
  tr.observe(rt0);

  // Outer Deg-9 Zerocheck (OUTER_LOG_ROWS = 13, initial claim = 0, Non-ZK!)
  const alphaAir = tr.squeezeEF();
  const tau = Array.from({length: OUTER_LOG_ROWS}, () => tr.squeezeEF());
  const zcStart = pos;
  let zcClaim = efZero();
  const rZc = [];
  for (let i = 0; i < OUTER_LOG_ROWS; i++) {
    const gBytes = take(OUTER_DEG_ZC * 24); // 9 * 24 = 216 B/round
    tr.observe(gBytes);
    const c0 = readEF(gBytes, 0);
    const hi = [];
    let sumHi = efZero();
    for (let d = 2; d <= OUTER_DEG_ZC; d++) {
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

  // outEvals = col_eval[0..64] || next_eval[0..32] (2,304 B)
  const outEvals = take(OUT_EVALS_BYTES);
  tr.observe(outEvals);
  const colEval = Array.from({length: OUTER_N_COLS}, (_, i) => readEF(outEvals, 24 * i));
  const nextEval = Array.from({length: OUTER_N_NEXT}, (_, i) => readEF(outEvals, 24 * (OUTER_N_COLS + i)));

  const airV = evalAirFn ? evalAirFn(rZc, colEval, nextEval, pubStmtBytes, innerChalBytes, alphaAir) : null;
  if (airV !== null) {
    const expZc = efMul(evalEqJS(tau, rZc), airV);
    if (!efEq(zcClaim, expZc)) throw new Error('Outer Deg-9 Zerocheck terminal equation failed!');
  }

  // Outer Deg-2 Shift Sumcheck (OUTER_LOG_ROWS = 13, Non-ZK!)
  const betaSh = tr.squeezeEF();
  const sigmaNext = hornerEF(nextEval, betaSh);
  let shClaim = sigmaNext;
  const shStart = pos;
  const rSh = [];
  for (let i = 0; i < OUTER_LOG_ROWS; i++) {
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
  const tVal = evalShiftTJS(rZc, rSh);
  if (!efEq(shClaim, efMul(tVal, sigmaShift))) throw new Error('Outer Shift SC terminal equation failed!');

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

  // R0 (K0 = 5, TREE0_H = 23, Q0 = 23)
  const alphas0 = runDeg2Fold(K0, fp[0]);
  const rt1 = take(32); tr.observe(rt1);
  const zOod0 = tr.squeezeEF();
  const yOod0 = readEF(take(24), 0); tr.observe(encodeEF(yOod0));
  if (qp[0] > 0 && !tr.verifyPow(qp[0], take(8))) throw new Error('R0 query PoW failed');
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const gamma0 = tr.squeezeEF();

  // R1 (K1 = 4, TREE1_H = 23, Q1 = 16)
  const alphas1 = runDeg2Fold(K1, fp[1]);
  const rt2 = take(32); tr.observe(rt2);
  const zOod1 = tr.squeezeEF();
  const yOod1 = readEF(take(24), 0); tr.observe(encodeEF(yOod1));
  if (qp[1] > 0 && !tr.verifyPow(qp[1], take(8))) throw new Error('R1 query PoW failed');
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const q1Unique = [...new Set(q1Raw)].sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();

  // R2 (K2 = 4, TREE2_H = 22, Q2 = 13) + a_final (64 EFs = 1,536 B) + Final SC (6 rounds)
  const alphas2 = runDeg2Fold(K2, fp[2]);
  const fpOffInShAndWhir = pos - shAndWhirStart;
  const fpoly = take(FINAL_POLY_BYTES);
  tr.observe(fpoly);
  const alphaFin = runDeg2Fold(M_FINAL, 0);
  if (qp[2] > 0 && !tr.verifyPow(qp[2], take(8))) throw new Error('R2 query PoW failed');
  const q2Raw = tr.squeezeQueries(Q2, (1 << TREE2_H) - 1);
  const q2Unique = [...new Set(q2Raw)].sort((a, b) => a - b);

  const shAndWhirSlice = proof.subarray(shAndWhirStart, pos);
  const proofHead = Uint8Array.from(Buffer.concat([rt0, zcPolys, shAndWhirSlice]));
  const fpOffInHead = 32 + zcPolys.length + fpOffInShAndWhir;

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
  const wT23 = twoAdicGen(TREE0_H);

  let wFinalV = evalW0RecJS(zFull, rZc, rSh, gammaCol, betaSh, eta);
  wFinalV = efAdd(wFinalV, efMul(gamma0, evalEqJS(powVecEF(zOod0, M1), z1)));
  let g0p = efSq(gamma0);
  for (const idx of q0Unique) {
    wFinalV = efAdd(wFinalV, efMul(g0p, evalEqJS(powVecBase(fPow(wT23, idx), M1), z1)));
    g0p = efMul(g0p, gamma0);
  }
  wFinalV = efAdd(wFinalV, efMul(gamma1, evalEqJS(powVecEF(zOod1, M2), z2)));
  let g1p = efSq(gamma1);
  for (const idx of q1Unique) {
    wFinalV = efAdd(wFinalV, efMul(g1p, evalEqJS(powVecBase(fPow(wT23, idx), M2), z2)));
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
