// Pure-JS reference implementation for whir-m1-d13 (1-round WHIR, M0=13, LB0=12, K0=6, Q0=18, M_FINAL=7):
//   - Goldilocks F_p and F_{p^3} = F_p[X]/(X^3 - 7)
//   - CashVM-aligned domain-separated SHA-256 Fiat-Shamir Transcript
//   - Post-Order DFS pruned Merkle multiproof sharding (matches MERKLE_PRUNED kernel!)
//   - Compressed 3+1-phase M1 AIR, shift bijection T, analytic W0, and k0=6 base-field folding
import {createHash} from 'node:crypto';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const W = 7n;
export const INV_2 = (P + 1n) / 2n;
export const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;

export const LOG_ROWS = 7;
export const N_ROWS = 1 << LOG_ROWS; // 128
export const N_COLS = 32;
export const N_NEXT = 12;
export const NEXT_COLS = [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27];
export const DEG_ZC = 8;

export const M0 = 13;
export const LB0 = 12;
export const LOG_N0 = M0 + LB0; // 25
export const K0 = 6;
export const LEAF0_ELEMS = 1 << K0; // 64
export const TREE0_H = LOG_N0 - K0; // 19
export const M_FINAL = M0 - K0;     // 7
export const FINAL_LEN = 1 << M_FINAL; // 128
export const Q0 = 17;
export const SALT_BYTES = 16;
export const ZK_FLAGS = 0x03;

export const RC_INIT = [
  [15949291268843349465n, 14644164809401934923n, 18420360874837380316n, 4756469047455716334n,
   8685499049481102115n,  3799221349720045367n,  13676397835037157930n, 6566439050423619635n],
  [17428268347612331188n, 2833135872454503769n,  4767009016213040191n,  2797635963551733652n,
   5312339450141126694n,  5356668452102813289n,  1234059326449530173n,  7724302552453704877n],
  [14868588146468890290n, 12825281145595371185n, 13097885453579304196n, 7905326782341128063n,
   14167525334039893569n, 2082169701994688927n,  12190787523818595537n, 12602917751946636n],
  [14890907856876319003n, 16552240149997473409n, 5634093690795187558n,  4883714163685656967n,
   12440776365164557866n, 3923800234666204307n,  9858064884105950259n,  16040043470428402038n],
];

export const RC_FINAL = [
  [94277733998400326n,    10891359798487446420n, 18280773820738154043n, 13714589910668449566n,
   10639034072771185213n, 14148790895768484219n, 18341268649720100165n, 3096672942770686236n],
  [12277596046563557393n, 400461754528604020n,   12955488253560265444n, 11773677676764285572n,
   4833837465239476573n,  17645852643693996619n, 6605134696140007471n,  588040525114200273n],
  [11001741536026769411n, 17917086578469406776n, 14893530806420712543n, 727997185253761138n,
   3443873847340254325n,  13095911531247069692n, 8330737046680948619n,  6014364575875986011n],
  [16851679856681761121n, 17817965496543149594n, 12823640325246269760n, 13685256787930775147n,
   4682652317564502291n,  4233879762155685988n,  11097258179564187322n, 10804761421745472094n],
];

export const RC_INT = [
  5226594323142090582n,  1243120476974621208n,  12100812801659301173n, 11228203327983058121n,
  13891617888374767564n, 5742893160230537107n,  3763472116988983643n,  2466655769425769160n,
  6254574254498162968n,  14183251225809189357n, 11565357354521717084n, 17300657704266685688n,
  310485250821938281n,   16853586468012618118n, 1978800426240373849n,  6948188224235462572n,
  1486402152218690509n,  5669161690283398991n,  17943970877073781734n, 17926851897715769433n,
  13052837496695000666n, 18138113741095562305n,
];

export const MATRIX_DIAG_8 = [
  18446744069414584319n, 1n, 2n, 9223372034707292161n,
  3n, 9223372034707292160n, 18446744069414584318n, 18446744069414584317n,
];

export const M4 = [
  [2, 3, 1, 1],
  [1, 2, 3, 1],
  [1, 1, 2, 3],
  [3, 1, 1, 2],
];

export const IV_NF = [0n, 0n, 0n, 0x76632E6E66763031n];

export function rcPhaseTable() {
  const t = [new Array(32).fill(0n), new Array(32).fill(0n), new Array(32).fill(0n)];
  for (let i = 0; i < 8; i++) {
    t[0][i] = RC_INIT[0][i];
    t[0][8 + i] = RC_INIT[1][i];
    t[0][16 + i] = RC_INIT[2][i];
    t[1][i] = RC_INIT[3][i];
    t[2][i] = RC_FINAL[0][i];
    t[2][8 + i] = RC_FINAL[1][i];
    t[2][16 + i] = RC_FINAL[2][i];
    t[2][24 + i] = RC_FINAL[3][i];
  }
  for (let r = 0; r < 22; r++) t[1][8 + r] = RC_INT[r];
  return t;
}

export const fMod = (a) => ((a % P) + P) % P;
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
export const efSbox7 = (x) => {
  const x2 = efSq(x);
  const x3 = efMul(x2, x);
  const x6 = efSq(x3);
  return efMul(x6, x);
};
export function efPow(base, exp) {
  let acc = [1n, 0n, 0n], b = base, e = exp;
  while (e > 0) {
    if (e & 1) acc = efMul(acc, b);
    b = efSq(b);
    e >>= 1;
  }
  return acc;
}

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
  h.set(Buffer.from('whir-m1-d13-v2'), 0);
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
  let acc = [1n, 0n, 0n];
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub([1n, 0n, 0n], a[i]), efSub([1n, 0n, 0n], b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

export function evalShiftTJS(x, y) {
  const eq5 = evalEqJS(x.slice(0, 5), y.slice(0, 5));
  let carry = [1n, 0n, 0n], eqSoFar = [0n, 0n, 0n];
  for (let i = 0; i < 5; i++) {
    const xi = x[i], yi = y[i];
    const eqI = efAdd(efMul(xi, yi), efMul(efSub([1n, 0n, 0n], xi), efSub([1n, 0n, 0n], yi)));
    const tNo = efMul(efSub([1n, 0n, 0n], xi), yi);
    const tCa = efMul(xi, efSub([1n, 0n, 0n], yi));
    eqSoFar = efAdd(efMul(eqSoFar, eqI), efMul(carry, tNo));
    carry = efMul(carry, tCa);
  }
  const nx5 = efAdd(eqSoFar, carry);
  const om = (v) => efSub([1n, 0n, 0n], v);
  const x00 = efMul(om(x[5]), om(x[6])), x10 = efMul(x[5], om(x[6])), x01 = efMul(om(x[5]), x[6]), x11 = efMul(x[5], x[6]);
  const y00 = efMul(om(y[5]), om(y[6])), y10 = efMul(y[5], om(y[6])), y01 = efMul(om(y[5]), y[6]), y11 = efMul(y[5], y[6]);
  const sameSlot = efAdd(efMul(x00, y10), efMul(x10, y01));
  const nextSlot = efAdd(efMul(x01, y00), efMul(x11, y11));
  return efAdd(efMul(eq5, sameSlot), efMul(nx5, nextSlot));
}

function applyMeEF(x) {
  const out = [];
  for (let j = 0; j < 8; j++) {
    let acc = [0n, 0n, 0n];
    for (let i = 0; i < 8; i++) {
      const m = BigInt(M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1));
      acc = efAdd(acc, efScale(x[i], m));
    }
    out.push(acc);
  }
  return out;
}

function applyMiEF(x) {
  let sum = [0n, 0n, 0n];
  for (let i = 0; i < 8; i++) sum = efAdd(sum, x[i]);
  return x.map((xi, j) => efAdd(efScale(xi, MATRIX_DIAG_8[j]), sum));
}

export const INV_105 = fInv(105n);

export function applyMeInvEF(x) {
  const M4_INV35 = [
    [-4n, 3n, -11n, 17n],
    [17n, -4n, 3n, -11n],
    [-11n, 17n, -4n, 3n],
    [3n, -11n, 17n, -4n],
  ];
  const u = [0, 1, 2, 3].map((j) => efSub(efAdd(x[j], x[j]), x[j + 4]));
  const v = [0, 1, 2, 3].map((j) => efSub(efAdd(x[j + 4], x[j + 4]), x[j]));
  const out = new Array(8);
  for (let r = 0; r < 4; r++) {
    let a = [0n, 0n, 0n], b = [0n, 0n, 0n];
    for (let c = 0; c < 4; c++) {
      const coeff = fMod(M4_INV35[r][c]);
      a = efAdd(a, efScale(u[c], coeff));
      b = efAdd(b, efScale(v[c], coeff));
    }
    out[r] = efScale(a, INV_105);
    out[4 + r] = efScale(b, INV_105);
  }
  return out;
}

export function evalAirCompactJS(r, col, next, root, nf, alpha) {
  const om = (v) => efSub([1n, 0n, 0n], v);
  const sel0 = efMul(om(r[5]), om(r[6]));
  const sel1 = efMul(r[5], om(r[6]));
  const sel2 = efMul(om(r[5]), r[6]);

  let tail0 = [1n, 0n, 0n];
  for (let i = 1; i < 5; i++) tail0 = efMul(tail0, om(r[i]));
  const isSlot0 = efMul(om(r[0]), tail0);
  const isSlot1 = efMul(r[0], tail0);
  const notSlot0 = om(isSlot0);

  const rct = rcPhaseTable();
  const y = [];
  for (let c = 0; c < 32; c++) {
    const rc = efAdd(efAdd(efScale(sel0, rct[0][c]), efScale(sel1, rct[1][c])), efScale(sel2, rct[2][c]));
    y.push(efSbox7(efAdd(col[c], rc)));
  }
  const sIn = applyMeInvEF(col.slice(0, 8));

  // Phase 0 (49 constraints, 32-S-box AIR!)
  let p0Acc = [0n, 0n, 0n];
  const p0 = (c) => { p0Acc = efAdd(efMul(p0Acc, alpha), c); };
  const meY0 = applyMeEF(y.slice(0, 8));
  for (let j = 0; j < 8; j++) p0(efSub(col[8 + j], meY0[j]));
  const meY1 = applyMeEF(y.slice(8, 16));
  for (let j = 0; j < 8; j++) p0(efSub(col[16 + j], meY1[j]));
  const meY2 = applyMeEF(y.slice(16, 24));
  for (let j = 0; j < 8; j++) p0(efSub(next[j], meY2[j]));
  const bit = col[28];
  const g0 = efMul(notSlot0, om(bit));
  const g1 = efMul(notSlot0, bit);
  for (let j = 0; j < 4; j++) p0(efMul(g0, efSub(sIn[j], col[24 + j])));
  for (let j = 0; j < 4; j++) p0(efMul(g1, efSub(sIn[4 + j], col[24 + j])));
  p0(efMul(bit, efSub(bit, [1n, 0n, 0n])));
  p0(efMul(efAdd(isSlot0, isSlot1), bit));
  for (let k = 0; k < 4; k++) p0(efMul(isSlot0, efSub(sIn[4 + k], [IV_NF[k], 0n, 0n])));
  for (let j = 0; j < 4; j++) p0(efMul(isSlot0, efSub(col[24 + j], [root[j], 0n, 0n])));
  for (let j = 0; j < 4; j++) p0(efMul(isSlot1, efSub(col[24 + j], [nf[j], 0n, 0n])));
  p0(col[29]); p0(col[30]); p0(col[31]);
  let acc = efMul(sel0, p0Acc);

  // Phase 1 (32 constraints)
  let p1Acc = [0n, 0n, 0n];
  const p1 = (c) => { p1Acc = efAdd(efMul(p1Acc, alpha), c); };
  let st = applyMeEF(y.slice(0, 8));
  for (let rIdx = 0; rIdx < 22; rIdx++) {
    p1(efSub(col[8 + rIdx], st[0]));
    st[0] = y[8 + rIdx];
    st = applyMiEF(st);
  }
  for (let j = 0; j < 8; j++) p1(efSub(next[j], st[j]));
  p1(col[30]); p1(col[31]);
  acc = efAdd(efMul(acc, efPow(alpha, 32)), efMul(sel1, p1Acc));

  // Phase 2 (28 constraints)
  let p2Acc = [0n, 0n, 0n];
  const p2 = (c) => { p2Acc = efAdd(efMul(p2Acc, alpha), c); };
  const mf0 = applyMeEF(y.slice(0, 8));
  for (let j = 0; j < 8; j++) p2(efSub(col[8 + j], mf0[j]));
  const mf1 = applyMeEF(y.slice(8, 16));
  for (let j = 0; j < 8; j++) p2(efSub(col[16 + j], mf1[j]));
  const mf2 = applyMeEF(y.slice(16, 24));
  for (let j = 0; j < 8; j++) p2(efSub(col[24 + j], mf2[j]));
  const mf3 = applyMeEF(y.slice(24, 32));
  for (let j = 0; j < 4; j++) p2(efSub(next[8 + j], mf3[j]));
  acc = efAdd(efMul(acc, efPow(alpha, 28)), efMul(sel2, p2Acc));
  return acc;
}

export function evalW0CompactJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (v) => efSub([1n, 0n, 0n], v);
  let colWGamma = [1n, 0n, 0n], gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(z[8 + b]), efMul(gp, z[8 + b])));
    gp = efSq(gp);
  }
  const b1 = betaSh, b2 = efSq(b1), b4 = efSq(b2), b8 = efSq(b4);
  const p01 = efMul(efAdd(om(z[8]), efMul(b1, z[8])), efAdd(om(z[9]), efMul(b2, z[9])));
  const p2 = efAdd(om(z[10]), efMul(b4, z[10]));
  const lo8 = efMul(efMul(om(z[11]), om(z[12])), efMul(p01, p2));
  const hi4 = efMul(efMul(b8, om(z[10])), efMul(efMul(z[11], z[12]), p01));
  const colWBeta = efAdd(lo8, hi4);

  const zRow = z.slice(1, 8);
  const witPart = efMul(om(z[0]), efAdd(efMul(evalEqJS(rZc, zRow), colWGamma), efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta))));

  const midZero = efMul(efMul(om(z[3]), om(z[4])), om(z[5]));
  const laneW = efAdd(
    efMul(om(z[1]), om(z[2])),
    efAdd(efMul([0n, 1n, 0n], efMul(z[1], om(z[2]))), efMul([0n, 0n, 1n], efMul(om(z[1]), z[2]))),
  );
  let eq6 = [[1n, 0n, 0n]];
  for (let b = 0; b < 6; b++) {
    eq6 = [...eq6.map((v) => efMul(v, om(z[6 + b]))), ...eq6.map((v) => efMul(v, z[6 + b]))];
  }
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
  const maskPart = efMul(efMul(efMul(z[0], midZero), laneW), efAdd(efMul(om(z[12]), zcAcc), efMul(z[12], shAcc)));
  return efAdd(witPart, maskPart);
}

/**
 * Reconstruct all known nodes from a full BFS pruned multiproof, then extract a self-contained
 * pruned sibling list in exact POST-ORDER DFS order (matching MERKLE_PRUNED!).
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

export function parseWhirProof(proofBytes, pubIn, cfg) {
  const proof = Uint8Array.from(proofBytes);
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };

  const tr = new Transcript(cfg);
  tr.observe(Buffer.concat([...pubIn.root.map(u64le), ...pubIn.nf.map(u64le), ...pubIn.ctx.map(u64le)]));

  const headStart = pos;
  const rt0 = take(32); tr.observe(rt0);
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < 5; i++) tr.squeezeEF(); // tau[0..5]
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(DEG_ZC * 24)); rZc.push(tr.squeezeEF()); }
  const outEvals = take((N_COLS + N_NEXT + 1) * 24);
  tr.observe(outEvals);
  const colEval = Array.from({length: N_COLS}, (_, i) => readEF(outEvals, 24 * i));
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEF(outEvals, 24 * (N_COLS + i)));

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
  const airV = evalAirCompactJS(rZc, colEval, nextEval, pubIn.root, pubIn.nf, alphaAir);
  const w0V = evalW0CompactJS([...alphas0, ...alphaFin], rZc, rSh, gammaCol, betaSh, eta);

  return {
    rt0, proofHead, fpoly,
    alphas0, alphaFin, rZc, rSh, alphaAir, gammaCol, betaSh, eta, stQ0,
    q0Raw, q0Unique, t0Leaves, sib0, fFinV, airV, w0V,
  };
}
