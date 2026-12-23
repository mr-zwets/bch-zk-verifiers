// Pure-JS reference for MiniVM-v3 (1-round WHIR, M0=13, LB0=12, K0=6, Q0=17, M_FINAL=7):
//   - Goldilocks F_p and F_{p^3} = F_p[X]/(X^3 - 7)
//   - CashVM-aligned domain-separated SHA-256 Fiat-Shamir transcript
//   - post-order DFS pruned Merkle multiproof sharding (matches MERKLE_PRUNED)
//   - the 84-constraint AIR (62 in EVAL_AIR, 22 digit checks in HEAD), shift bijection T, weight W0, k0=6 fold
import {createHash} from 'node:crypto';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const W = 7n;
export const INV_2 = (P + 1n) / 2n;
export const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;

export const LOG_STEPS = 6;
export const N_STEPS = 1 << LOG_STEPS; // 64
export const LOG_ROWS = 7;
export const N_ROWS = 1 << LOG_ROWS;   // 128
export const N_MAIN = 32;              // columns of minivm-v2
export const N_DIG = 22;               // centred base-7 digits of the SHR2 quotient
export const N_COLS = N_MAIN + N_DIG;  // 54 opened columns
export const POW7_22 = 7n ** 22n;
export const SHR_WB = (P - 1n) / 4n - POW7_22; // weight of is_zero in the SHR2 quotient
export const N_NEXT = 11;
export const NEXT_COLS = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
export const PROG_LEN = 32;
export const PROG_BYTES_LEN = 320;     // 64B ctl + 256B imm
export const DEG_ZC = 8;

export const M0 = 13;
export const LB0 = 12;
export const LOG_N0 = M0 + LB0;        // 25
export const K0 = 6;
export const LEAF0_ELEMS = 1 << K0;    // 64
export const TREE0_H = LOG_N0 - K0;    // 19
export const M_FINAL = M0 - K0;        // 7
export const FINAL_LEN = 1 << M_FINAL; // 128
export const Q0 = 17;
export const SALT_BYTES = 16;
export const ZK_FLAGS = 0x03;

export const fMod = (a) => ((a % P) + P) % P;
const modP = fMod;
export const fAdd = (a, b) => (a + b) % P;
export const fSub = (a, b) => (a - b + P) % P;
export const fMul = (a, b) => (a * b) % P;

export function fPow(base, exp) {
  let r = 1n;
  let b = fMod(base);
  let e = BigInt(exp);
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

export const EF_ZERO = [0n, 0n, 0n];
export const EF_ONE = [1n, 0n, 0n];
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
export const efSubBase = (a, s) => [fSub(a[0], s), a[1], a[2]];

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

export function domainHeader(cfg) {
  const h = new Uint8Array(24);
  h.set(Buffer.from('minivm-d13-v03'), 0);
  h[14] = M0;
  h[15] = LB0;
  h[16] = K0;
  h[17] = Q0;
  h[18] = M_FINAL;
  h[19] = SALT_BYTES;
  h[20] = ZK_FLAGS;
  h[21] = cfg.foldPow;
  h[22] = cfg.queryPow;
  h[23] = DEG_ZC;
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

export function foldLeafBaseK6(leafBytes, leafIdx, alphas0) {
  const wInvN0 = fInv(twoAdicGen(LOG_N0));
  let yBaseInv = fPow(wInvN0, leafIdx);
  const w6Inv = fInv(twoAdicGen(K0));
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(LEAF0_ELEMS / 2);
  for (let m = 0; m < LEAF0_ELEMS / 2; m++) {
    const v0 = readU64le(leafBytes, 16 * m);
    const v1 = readU64le(leafBytes, 16 * m + 8);
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(w6Inv, bitrev(m, K0 - 1));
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

export function evalEqJS(a, b) {
  let acc = EF_ONE;
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub(EF_ONE, a[i]), efSub(EF_ONE, b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

export function evalShiftTJS(x, y) {
  let acc = EF_ZERO;
  let carry = EF_ONE;
  for (let i = 0; i < LOG_STEPS; i++) {
    const xi = x[i], yi = y[i];
    const omx = efSub(EF_ONE, xi);
    const omy = efSub(EF_ONE, yi);
    const eqi = efAdd(efMul(xi, yi), efMul(omx, omy));
    acc = efAdd(efMul(acc, eqi), efMul(efMul(carry, omx), yi));
    carry = efMul(efMul(carry, xi), omy);
  }
  const eq6 = efAdd(efMul(x[6], y[6]), efMul(efSub(EF_ONE, x[6]), efSub(EF_ONE, y[6])));
  return efMul(eq6, efAdd(acc, carry));
}

function expandEqBitsJS(bits) {
  const m = bits.length;
  const out = new Array(1 << m).fill(EF_ZERO);
  out[0] = EF_ONE;
  for (let b = 0; b < m; b++) {
    const rb = bits[b];
    const om = efSub(EF_ONE, rb);
    const half = 1 << b;
    for (let i = half - 1; i >= 0; i--) {
      const v = out[i];
      out[i] = efMul(v, om);
      out[i + half] = efMul(v, rb);
    }
  }
  return out;
}

// The first 62 constraints, without the factor (1 - r[6]): this is AIR_V, checked by input 1.
// HEAD appends the digit checks and multiplies by (1 - r[6]).
export function evalMinivmAirJS(r, col, next, progBytes, stateIn, stateOut, alpha) {
  const om = (x) => efSub(EF_ONE, x);
  let isFirst = EF_ONE, isLast = EF_ONE;
  for (let i = 0; i < LOG_STEPS; i++) {
    isFirst = efMul(isFirst, om(r[i]));
    isLast = efMul(isLast, r[i]);
  }
  const notLast = om(isLast);

  const isPc = expandEqBitsJS(col.slice(11, 16));
  const isOp = expandEqBitsJS(col.slice(16, 20));
  const isDst = expandEqBitsJS(col.slice(20, 23));
  const isSrc = expandEqBitsJS(col.slice(23, 26));

  let progCtlV = EF_ZERO, progImmV = EF_ZERO;
  for (let k = 0; k < PROG_LEN; k++) {
    const ctl = BigInt(readU16le(progBytes, 2 * k));
    const imm = modP(readU64le(progBytes, 64 + 8 * k));
    progCtlV = efAdd(progCtlV, efScale(isPc[k], ctl));
    progImmV = efAdd(progImmV, efScale(isPc[k], imm));
  }

  let muxDst = EF_ZERO, muxSrc = EF_ZERO;
  for (let k = 0; k < 8; k++) {
    muxDst = efAdd(muxDst, efMul(isDst[k], col[k]));
    muxSrc = efAdd(muxSrc, efMul(isSrc[k], col[k]));
  }

  const pc = col[8], clk = col[9], halted = col[10];
  const imm = col[26], valDst = col[27], valSrc = col[28], res = col[29], aux = col[30], isZero = col[31];

  let acc = EF_ZERO;
  const push = (c) => { acc = efAdd(efMul(acc, alpha), c); };

  // Group A (17)
  push(efMul(halted, efSub(halted, EF_ONE)));
  for (let i = 11; i < 26; i++) push(efMul(col[i], efSub(col[i], EF_ONE)));
  push(efMul(isZero, efSub(isZero, EF_ONE)));

  // Group B (7)
  const op32 = efMul(col[19], col[18]);
  push(efMul(op32, col[16]));
  push(efMul(op32, col[17]));

  let pcBits = col[11];
  pcBits = efAdd(pcBits, efScale(col[12], 2n));
  pcBits = efAdd(pcBits, efScale(col[13], 4n));
  pcBits = efAdd(pcBits, efScale(col[14], 8n));
  pcBits = efAdd(pcBits, efScale(col[15], 16n));
  push(efSub(pc, pcBits));

  const opVal = efAdd(efAdd(col[16], efScale(col[17], 2n)), efAdd(efScale(col[18], 4n), efScale(col[19], 8n)));
  const dstVal = efAdd(efAdd(col[20], efScale(col[21], 2n)), efScale(col[22], 4n));
  const srcVal = efAdd(efAdd(col[23], efScale(col[24], 2n)), efScale(col[25], 4n));
  const ctlWord = efAdd(opVal, efAdd(efScale(dstVal, 16n), efScale(srcVal, 128n)));
  push(efSub(ctlWord, progCtlV));
  push(efSub(imm, progImmV));
  push(efSub(valDst, muxDst));
  push(efSub(valSrc, muxSrc));

  // Group C (11)
  push(efMul(halted, om(isOp[0])));

  const tMix = efAdd(efAdd(valDst, valSrc), imm);
  const isKeep = efAdd(efAdd(isOp[0], isOp[8]), isOp[10]);
  let aluRes = efMul(isKeep, efSub(res, valDst));
  aluRes = efAdd(aluRes, efMul(isOp[1], efSub(efSub(res, valDst), valSrc)));
  aluRes = efAdd(aluRes, efMul(isOp[2], efAdd(efSub(res, valDst), valSrc)));
  aluRes = efAdd(aluRes, efMul(isOp[3], efSub(res, efMul(valDst, valSrc))));
  aluRes = efAdd(aluRes, efMul(isOp[4], efSub(efSub(res, valDst), imm)));
  aluRes = efAdd(aluRes, efMul(isOp[5], efSub(res, valSrc)));
  aluRes = efAdd(aluRes, efMul(isOp[6], efSub(res, imm)));
  aluRes = efAdd(aluRes, efMul(isOp[7], efSub(res, isZero)));
  aluRes = efAdd(aluRes, efMul(isOp[12], efSub(efSub(res, efMul(efSq(aux), tMix)), valDst)));
  push(aluRes);

  const isZop = efAdd(isOp[7], isOp[8]);
  push(efMul(efMul(isZop, valSrc), isZero));
  push(efMul(isZop, efSub(efMul(valSrc, aux), om(isZero))));
  push(efMul(isOp[10], valSrc));

  const dShr = efSub(valSrc, efScale(res, 4n));
  const uShr = efSubBase(dShr, 2n);
  push(efMul(isOp[11], efAdd(efScale(aux, 6n), efMul(uShr, efSubBase(efSq(uShr), 1n)))));
  push(efMul(efMul(isOp[11], aux), dShr));

  const t3 = efMul(efSq(tMix), tMix);
  push(efMul(isOp[12], efSub(aux, t3)));

  const usesAux = efAdd(efAdd(isZop, isOp[11]), isOp[12]);
  push(efMul(om(usesAux), aux));
  push(efMul(om(efAdd(isZop, isOp[11])), isZero));
  let s7 = EF_ZERO;
  for (let i = N_DIG - 1; i >= 0; i--) s7 = efAdd(efScale(s7, 7n), col[N_MAIN + i]);
  s7 = efAdd([s7[0] + (POW7_22 - 1n) / 2n, s7[1], s7[2]], efMul(isZero, efAddBase(aux, SHR_WB)));
  push(efMul(isOp[11], efSub(res, s7)));

  // Group D (11)
  for (let k = 0; k < 8; k++) {
    const target = efAdd(col[k], efMul(isDst[k], efSub(res, col[k])));
    push(efMul(notLast, efSub(next[k], target)));
  }
  const pcPlus1 = efAddBase(pc, 1n);
  const pcTarget = efAdd(
    efSub(pcPlus1, isOp[0]),
    efMul(efMul(isOp[8], om(isZero)), efSub(imm, pcPlus1)),
  );
  push(efMul(notLast, efSub(next[8], pcTarget)));
  push(efMul(notLast, efSub(next[9], efAddBase(clk, 1n))));
  push(efMul(notLast, efSub(next[10], isOp[0])));

  // Group E (16)
  for (let k = 0; k < 4; k++) push(efMul(isFirst, efSubBase(col[k], stateIn[k])));
  for (let k = 4; k < 8; k++) push(efMul(isFirst, col[k]));
  push(efMul(isFirst, pc));
  push(efMul(isFirst, clk));
  push(efMul(isFirst, halted));
  for (let k = 0; k < 4; k++) push(efMul(isLast, efSubBase(col[k], stateOut[k])));
  push(efMul(isLast, om(isOp[0])));

  return acc;
}

// Total batched AIR value as HEAD computes it: Horner over the 22 digits from AIR_V, times (1 - r[6]).
export function finishAirJS(airV, r, col, alpha) {
  let acc = airV;
  for (let i = 0; i < N_DIG; i++) {
    const x = col[N_MAIN + i];
    const y = efMul(x, efSubBase(efSq(x), 7n));
    acc = efAdd(efMul(acc, alpha), efMul(x, efSubBase(efSq(y), 36n)));
  }
  return efMul(acc, efSub(EF_ONE, r[6]));
}

// sum_{j < 11} g^j * eq(j; v0..v3)
export function evalN11JS(v, g) {
  const om = (x) => efSub(EF_ONE, x);
  const g2 = efSq(g), g4 = efSq(g2), g8 = efSq(g4);
  const p01 = efMul(efAdd(om(v[0]), efMul(g, v[0])), efAdd(om(v[1]), efMul(g2, v[1])));
  const p2 = efAdd(om(v[2]), efMul(g4, v[2]));
  const hi = efMul(efMul(g8, om(v[2])), efSub(p01, efMul(efMul(efMul(g2, g), v[0]), v[1])));
  return efAdd(efMul(om(v[3]), efMul(p01, p2)), efMul(v[3], hi));
}

// Weight of the batched claim. Variable layout: prover/src/whir_vm.rs, module header.
export function evalW0MinivmJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (x) => efSub(EF_ONE, x);
  const eq1 = (a, b) => efAdd(efMul(a, b), efMul(om(a), om(b)));

  let colW = EF_ONE, gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    colW = efMul(colW, efAdd(om(z[7 + b]), efMul(gp, z[7 + b])));
    gp = efSq(gp);
  }
  const digW = efMul(efMul(gp, efAdd(om(z[8]), efMul(gammaCol, z[8]))), evalN11JS(z.slice(9, 13), efSq(gammaCol)));
  const nxtW = efMul(om(z[11]), evalN11JS(z.slice(7, 11), betaSh));

  const locPart = efMul(evalEqJS(rZc.slice(1, 6), z.slice(2, 7)), efAdd(
    efMul(efMul(efMul(om(z[0]), eq1(rZc[0], z[1])), eq1(rZc[6], z[12])), colW),
    efMul(efMul(efMul(z[0], eq1(rZc[6], z[1])), eq1(rZc[0], z[7])), digW),
  ));
  const eqSh = efMul(evalEqJS(rSh.slice(0, 6), z.slice(1, 7)), eq1(rSh[6], z[12]));
  const witPart = efAdd(locPart, efMul(efMul(eta, om(z[0])), efMul(eqSh, nxtW)));

  const laneW = efAdd(
    efAdd(efMul(om(z[2]), om(z[3])), efMul([0n, 1n, 0n], efMul(z[2], om(z[3])))),
    efMul([0n, 0n, 1n], efMul(om(z[2]), z[3])),
  );

  const eq6 = expandEqBitsJS(z.slice(6, 12));
  const eta2 = efSq(eta), eta3 = efMul(eta2, eta), eta4 = efMul(eta3, eta), eta5 = efMul(eta4, eta);
  let zcAcc = efMul(eq6[0], efAdd(efScale(eta2, 128n), eta3));
  let k = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    let rp = rZc[i];
    for (let d = 1; d <= DEG_ZC; d++) {
      zcAcc = efAdd(zcAcc, efMul(eq6[k++], efAdd(efScale(eta2, 64n), efMul(eta3, rp))));
      rp = efMul(rp, rZc[i]);
    }
  }
  let shAcc = efMul(eq6[0], efAdd(efScale(eta4, 128n), eta5));
  let ks = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    const r1 = rSh[i], r2 = efSq(r1);
    shAcc = efAdd(shAcc, efMul(eq6[ks++], efAdd(efScale(eta4, 64n), efMul(eta5, r1))));
    shAcc = efAdd(shAcc, efMul(eq6[ks++], efAdd(efScale(eta4, 64n), efMul(eta5, r2))));
  }
  const maskPart = efMul(efMul(efMul(efMul(z[0], z[1]), efMul(om(z[4]), om(z[5]))), laneW), efAdd(efMul(om(z[12]), zcAcc), efMul(z[12], shAcc)));
  return efAdd(witPart, maskPart);
}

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

// The program rule of SPEC.md section 3, word by word: control words < 1024, opcodes <= 12, immediates < p.
export const ctlWordValid = (w) => w < 1024 && (w & 15) <= 12;
export function checkProgram(progBytes) {
  if (progBytes.length !== PROG_BYTES_LEN) throw new Error(`PROG_BYTES length ${progBytes.length}`);
  for (let i = 0; i < PROG_LEN; i++) {
    const w = readU16le(progBytes, 2 * i);
    if (!ctlWordValid(w)) throw new Error(`PROG_CTL[${i}] = ${w} is not a valid control word`);
    if (readU64le(progBytes, 2 * PROG_LEN + 8 * i) >= P) throw new Error(`PROG_IMM[${i}] >= p`);
  }
}

export function parseWhirProof(proofBytes, progBytes, pubIn, cfg) {
  checkProgram(progBytes);
  const proof = Uint8Array.from(proofBytes);
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };

  const tr = new Transcript(cfg);
  tr.observe(Buffer.concat([
    pubIn.progHash,
    ...pubIn.stateIn.map(u64le),
    ...pubIn.stateOut.map(u64le),
    ...pubIn.ctx.map(u64le),
  ]));

  const headStart = pos;
  const rt0 = take(32); tr.observe(rt0);
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < LOG_STEPS; i++) tr.squeezeEF(); // tau[0..6]
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(DEG_ZC * 24)); rZc.push(tr.squeezeEF()); }
  const outEvals = take((N_COLS + N_NEXT + 1) * 24);
  tr.observe(outEvals);
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEF(outEvals, 24 * i));
  const colEval = Array.from({length: N_COLS}, (_, i) => readEF(outEvals, 24 * (N_NEXT + 1 + i)));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rSh = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(48)); rSh.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sigma_shift || v_g_sh
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();

  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    if (cfg.foldPow > 0 && !tr.verifyPow(cfg.foldPow, take(8))) throw new Error(`R0 fold PoW ${j} failed`);
    alphas0.push(tr.squeezeEF());
  }
  const fpoly = take(FINAL_LEN * 24); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (cfg.queryPow > 0 && !tr.verifyPow(cfg.queryPow, take(8))) throw new Error('query PoW failed');
  const stQ0 = Uint8Array.from(tr.st);
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const proofHead = proof.subarray(headStart, pos);

  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib0Count = readU16le(take(2), 0);
  const sib0 = [];
  for (let i = 0; i < sib0Count; i++) sib0.push(take(32));
  if (pos !== proof.length) throw new Error(`parseWhirProof trailing bytes: ${proof.length - pos}`);

  let fbuf = Array.from({length: FINAL_LEN}, (_, i) => readEF(fpoly, 24 * i));
  for (let b = 0; b < M_FINAL; b++) {
    const next = [];
    for (let i = 0; i < fbuf.length / 2; i++) next.push(efAdd(fbuf[2 * i], efMul(alphaFin[b], fbuf[2 * i + 1])));
    fbuf = next;
  }
  const fFinV = fbuf[0];
  const airV = evalMinivmAirJS(rZc, colEval, nextEval, progBytes, pubIn.stateIn, pubIn.stateOut, alphaAir);
  const w0V = evalW0MinivmJS([...alphas0, ...alphaFin], rZc, rSh, gammaCol, betaSh, eta);

  return {
    rt0, proofHead, fpoly,
    alphas0, alphaFin, rZc, rSh, alphaAir, gammaCol, betaSh, eta, stQ0,
    q0Raw, q0Unique, t0Leaves, sib0, fFinV, airV, w0V,
  };
}
