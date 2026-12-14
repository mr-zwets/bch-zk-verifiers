// JS reference helpers for whir-m1-v2: Goldilocks^3 (X^3 - 7), domain-separated bias-free transcript,
// proof parser (M0=16, LB0=10, K=(5,4), Q=(21,15), 11-rd row-blinded ZC/SH), and pruned Merkle sharding.
import {createHash} from 'node:crypto';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const W = 7n;
export const INV_2 = (P + 1n) / 2n;
export const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;
export const G1_SHIFT = 7n;

export const LOG_ROWS_BLIND = 11;
export const M0 = 16;
export const LB0 = 10;
export const LOG_N0 = M0 + LB0; // 26
export const K0 = 5;
export const TREE0_H = LOG_N0 - K0; // 21
export const LEAF0_ELEMS = 1 << K0; // 32

export const M1 = 11;
export const LB1 = 14;
export const LOG_N1 = M1 + LB1; // 25
export const K1 = 4;
export const TREE1_H = LOG_N1 - K1; // 21
export const LEAF1_ELEMS = 1 << K1; // 16

export const M_FINAL = 7;
export const FINAL_LEN = 1 << M_FINAL; // 128

export const Q0 = 21;
export const Q1 = 15;
export const SALT_BYTES = 16;
export const ZK_FLAGS = 0x03;

export const modP = (x) => ((x % P) + P) % P;
export const fAdd = (a, b) => (a + b) % P;
export const fSub = (a, b) => (a - b + P) % P;
export const fMul = (a, b) => (a * b) % P;
export function fPow(base, exp) {
  let r = 1n, b = modP(base), e = BigInt(exp);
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

export const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
export const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
export const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
export const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
export const efSq = (a) => efMul(a, a);
export const efAddBase = (a, s) => [fAdd(a[0], s), a[1], a[2]];

export const sha256 = (...chunks) => {
  const h = createHash('sha256');
  for (const c of chunks) h.update(c);
  return Uint8Array.from(h.digest());
};

export function u32le(v) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, v >>> 0, true);
  return b;
}
export function u64le(v) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v), true);
  return b;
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
  return Buffer.concat([u64le(e[0]), u64le(e[1]), u64le(e[2])]);
}

export function bitrev(x, bits) {
  let r = 0;
  for (let i = 0; i < bits; i++) { r = (r << 1) | (x & 1); x >>= 1; }
  return r;
}

/**
 * Canonical 26-byte domain header binding protocol version, full geometry, ZK flags, and PoW params (M3).
 */
export function domainHeader(cfg) {
  const h = new Uint8Array(26);
  h.set(Buffer.from('whir-m1-v2'), 0);
  h[10] = M0;
  h[11] = LB0;
  h[12] = K0;
  h[13] = Q0;
  h[14] = M1;
  h[15] = LB1;
  h[16] = K1;
  h[17] = Q1;
  h[18] = M_FINAL;
  h[19] = Number(G1_SHIFT);
  h[20] = SALT_BYTES;
  h[21] = ZK_FLAGS;
  h[22] = cfg.foldPow[0];
  h[23] = cfg.foldPow[1];
  h[24] = cfg.queryPow[0];
  h[25] = cfg.queryPow[1];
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
  verifyPow(bits, nonceBytes) {
    if (bits === 0) return true;
    const h = sha256(this.st, Uint8Array.of(3), nonceBytes);
    const v = readU32le(h, 0);
    if (v >= (1 << (32 - bits)) >>> 0) throw new Error('PoW failed');
    this.st = h;
    return true;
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

export function foldLeafBase(leafBytes, leafIdx, alphas0) {
  const wInvN0 = fInv(twoAdicGen(LOG_N0));
  let yBaseInv = fPow(wInvN0, leafIdx);
  const w5Inv = fInv(twoAdicGen(5));
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(16);
  for (let m = 0; m < 16; m++) {
    const v0 = readU64le(leafBytes, 16 * m);
    const v1 = readU64le(leafBytes, 16 * m + 8);
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(w5Inv, bitrev(m, 4));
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

export function foldLeafEF(leafBytes, leafIdx, alphas1) {
  const wInvN1 = fInv(twoAdicGen(LOG_N1));
  let yBaseInv = fMul(fInv(G1_SHIFT), fPow(wInvN1, leafIdx));
  const cur = [];
  for (let i = 0; i < LEAF1_ELEMS; i++) cur.push(readEF(leafBytes, 24 * i));
  for (let s = 0; s < K1; s++) {
    const pairs = 1 << (K1 - 1 - s);
    const wInv = fInv(twoAdicGen(K1 - s));
    const halfAs = efScale(alphas1[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, K1 - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

export function evalEqPowBase(z, alpha) {
  let acc = [1n, 0n, 0n];
  let cur = z;
  for (const a of alpha) {
    const twoA = efAdd(a, a);
    const term = efAdd(efSub([1n, 0n, 0n], a), efScale(efSub(twoA, [1n, 0n, 0n]), cur));
    acc = efMul(acc, term);
    cur = fMul(cur, cur);
  }
  return acc;
}

/**
 * Reconstruct all known nodes from a full pruned multiproof, then extract a self-contained
 * pruned sibling list for any sorted subset `subIndices` of `allIndices`.
 */
export function shardPrunedMultiproof(height, allLeaves, allSibs, subIndices) {
  const nodes = Array.from({length: height + 1}, () => new Map());
  let cur = allLeaves.map(([idx, h]) => {
    nodes[0].set(idx, h);
    return [idx, h];
  });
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

  // Extract per-shard pruned siblings in exact POST-ORDER DFS order (identical sibling set,
  // zero level-reverse loops and ~2x lower CashVM op-cost in MERKLE_PRUNED!).
  const subSibs = [];
  const stack = []; // saved merge heights (strictly decreasing)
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
 * Parse a complete whir-m1-v2 proof (from Rust prover) and replay transcript to produce
 * exact sections, shared state, and sharded Tree-0 / Tree-1 openings for the 6-input BCH-2026 tx.
 */
export function parseWhirProof(proofBytes, pubIn, cfg) {
  const proof = Uint8Array.from(proofBytes);
  const {foldPow, queryPow} = cfg;
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };

  const tr = new Transcript(cfg);
  const pubBuf = Buffer.concat([
    ...pubIn.root.map(u64le),
    ...pubIn.nf.map(u64le),
    ...pubIn.ctx.map(u64le),
  ]);
  tr.observe(pubBuf);

  const headStart = pos;
  const rt0 = take(32); tr.observe(rt0);
  const hZc = take(24); tr.observe(hZc);
  tr.squeezeEF(); // alpha_air
  for (let i = 0; i < 10; i++) tr.squeezeEF(); // tau
  tr.squeezeEF(); // rho_zc
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(120)); tr.squeezeEF(); } // 11-rd zc
  tr.observe(take(600)); // outer_evals + v_g_zc
  tr.observe(take(24)); // h_sh
  tr.squeezeEF(); // beta_sh
  tr.squeezeEF(); // rho_sh
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(48)); tr.squeezeEF(); } // 11-rd sh
  tr.observe(take(48)); // sigma_shift + v_g_sh
  tr.squeezeEF(); // gamma_col
  tr.squeezeEF(); // eta

  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    if (foldPow[0] > 0) tr.verifyPow(foldPow[0], take(8));
    alphas0.push(tr.squeezeEF());
  }
  const rt1 = take(32); tr.observe(rt1);
  tr.squeezeEF(); // z_ood
  tr.observe(take(24)); // y_ood
  if (queryPow[0] > 0) tr.verifyPow(queryPow[0], take(8));
  const rawQ0 = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(rawQ0)].sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();
  const proofHead = proof.subarray(headStart, pos);

  const tailStart = pos;
  const alphas1 = [];
  for (let j = 0; j < K1; j++) {
    tr.observe(take(48));
    if (foldPow[1] > 0) tr.verifyPow(foldPow[1], take(8));
    alphas1.push(tr.squeezeEF());
  }
  const finalPoly = take(FINAL_LEN * 24);
  tr.observe(finalPoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) {
    tr.observe(take(48));
    alphaFin.push(tr.squeezeEF());
  }
  if (queryPow[1] > 0) tr.verifyPow(queryPow[1], take(8));
  const rawQ1 = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const q1Unique = [...new Set(rawQ1)].sort((a, b) => a - b);
  const proofTail = proof.subarray(tailStart, pos);

  // Tree 0 opening
  const t0Leaves = q0Unique.map((idx) => ({idx, raw: take(LEAF0_ELEMS * 8 + SALT_BYTES)}));
  const sib0Count = readU16le(take(2), 0);
  const sib0 = [];
  for (let i = 0; i < sib0Count; i++) sib0.push(take(32));

  // Tree 1 opening
  const t1Leaves = q1Unique.map((idx) => ({idx, raw: take(LEAF1_ELEMS * 24 + SALT_BYTES)}));
  const sib1Count = readU16le(take(2), 0);
  const sib1 = [];
  for (let i = 0; i < sib1Count; i++) sib1.push(take(32));

  if (pos !== proof.length) throw new Error(`trailing proof bytes: ${pos} != ${proof.length}`);

  const r1Full = [...alphas1, ...alphaFin];
  const wT0 = twoAdicGen(TREE0_H);
  const t0Meta = t0Leaves.map(({idx, raw}, r) => {
    const v = foldLeafBase(raw, idx, alphas0);
    const z = fPow(wT0, idx);
    const w = evalEqPowBase(z, r1Full);
    return {idx, raw, hash: sha256(raw), v, z, w, r};
  });

  const t0Partial = (lo, hi) => {
    let pv = [0n, 0n, 0n], pw = [0n, 0n, 0n];
    let gp = efMul(gamma1, gamma1);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma1);
    for (let r = lo; r < hi; r++) {
      pv = efAdd(pv, efMul(gp, t0Meta[r].v));
      pw = efAdd(pw, efMul(gp, t0Meta[r].w));
      gp = efMul(gp, gamma1);
    }
    return {pv, pw, pvBytes: encodeEF(pv), pwBytes: encodeEF(pw)};
  };

  const t1Meta = t1Leaves.map(({idx, raw}) => ({idx, raw, hash: sha256(raw)}));

  return {
    rt0, rt1, proofHead, proofTail, finalPoly,
    alphas0, alphas1, alphaFin, r1Full, gamma1,
    q0Unique, q1Unique,
    t0Leaves: t0Meta, sib0, t0Partial,
    t1Leaves: t1Meta, sib1,
  };
}
