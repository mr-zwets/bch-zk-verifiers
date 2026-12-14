#!/usr/bin/env node
// Reproducible exporter for the `whir-m1-d13-v2` open-system entry in `zk-verifier-bench`:
//   node bch-zk-verifiers/stark/whir-m1-d13-v2/onchain/export-entry.mjs [--out <dir>] [--wasm <prebuilt.wasm>]
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram, PAD_TARGETS, N_INPUTS, Q0_SHARD0} from './tx.mjs';
import {
  RC_INIT, RC_FINAL, RC_INT, MATRIX_DIAG_8, M4, IV_NF, INV_105,
  M0, LB0, K0, Q0, M_FINAL, TREE0_H, SALT_BYTES, ZK_FLAGS, LOG_ROWS, DEG_ZC, N_COLS, N_NEXT,
} from './lib/js_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_SRC = path.resolve(__dirname, '../prover/src/main.rs');
const DEFAULT_OUT = path.resolve(__dirname, '../../../../zk-verifier-bench/stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2');

const T0_ROOT = [
  3641507207672338212n,
  14608417632614513423n,
  15668533551871998608n,
  13199674436785279574n,
];

const PROD_CFG = {
  foldPow: 27,
  queryPow: 28,
};

const sha256Hex = (buf) => createHash('sha256').update(buf).digest('hex');

function parseCli(argv) {
  let outDir = DEFAULT_OUT;
  let wasmPath = null;
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--out') outDir = path.resolve(argv[++i]);
    else if (argv[i] === '--wasm') wasmPath = path.resolve(argv[++i]);
    else throw new Error(`Unknown argument: ${argv[i]}`);
  }
  return {outDir, wasmPath};
}

function buildEncodeSource() {
  const serBigMat = (m) => JSON.stringify(m.map((r) => r.map((x) => x.toString())));
  const serBigVec = (v) => JSON.stringify(v.map((x) => x.toString()));
  return `// encode.mjs: pure witness encoder for whir-m1-d13-v2 (4-input single-blob BCH-2026 P2S verifier).
// Zero verdict logic: never checks proof validity, never refuses a shape-valid proof, and passes
// raw proof bytes faithfully into the 4 input unlockings so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const M64 = (1n << 64n) - 1n;

const LOG_ROWS = ${LOG_ROWS};
const N_COLS = ${N_COLS};
const N_NEXT = ${N_NEXT};
const DEG_ZC = ${DEG_ZC};
const M0 = ${M0};
const LB0 = ${LB0};
const K0 = ${K0};
const TREE0_H = ${TREE0_H};
const LEAF0_ELEMS = 1 << K0;
const M_FINAL = ${M_FINAL};
const FINAL_LEN = 1 << M_FINAL;
const Q0 = ${Q0};
const Q0_SHARD0 = ${Q0_SHARD0};
const SALT_BYTES = ${SALT_BYTES};
const ZK_FLAGS = ${ZK_FLAGS};
const FOLD_POW = ${PROD_CFG.foldPow};
const QUERY_POW = ${PROD_CFG.queryPow};
const PAD_TARGETS = ${JSON.stringify(PAD_TARGETS)};

const ROOT_T0 = ${serBigVec(T0_ROOT)}.map(BigInt);
const RC_INIT = ${serBigMat(RC_INIT)}.map((r) => r.map(BigInt));
const RC_FINAL = ${serBigMat(RC_FINAL)}.map((r) => r.map(BigInt));
const RC_INT = ${serBigVec(RC_INT)}.map(BigInt);
const MATRIX_DIAG_8 = ${serBigVec(MATRIX_DIAG_8)}.map(BigInt);
const M4 = ${JSON.stringify(M4)};
const IV_NF = ${serBigVec(IV_NF)}.map(BigInt);
const INV_105 = ${INV_105.toString()}n;

const modP = (x) => ((x % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;

const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
const efSq = (a) => efMul(a, a);
const efSbox7 = (x) => { const x2 = efSq(x); const x3 = efMul(x2, x); const x6 = efSq(x3); return efMul(x6, x); };
function efPow(a, e) {
  let r = [1n, 0n, 0n], b = a, n = BigInt(e);
  while (n > 0n) { if (n & 1n) r = efMul(r, b); b = efSq(b); n >>= 1n; }
  return r;
}

const sha256 = (...chunks) => {
  const h = createHash('sha256');
  for (const c of chunks) h.update(c);
  return Uint8Array.from(h.digest());
};

function u32le(v) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, v >>> 0, true);
  return b;
}
function u64leRaw(v) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v) & M64, true);
  return b;
}
function readU64le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 8).getBigUint64(0, true);
}
function readU32le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 4).getUint32(0, true);
}
function readU16le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 2).getUint16(0, true);
}
function readEFMod(buf, off) {
  return [modP(readU64le(buf, off)), modP(readU64le(buf, off + 8)), modP(readU64le(buf, off + 16))];
}
function encodeEF(e) {
  return Buffer.concat([u64leRaw(modP(e[0])), u64leRaw(modP(e[1])), u64leRaw(modP(e[2]))]);
}

function pushItem(item) {
  const b = Buffer.from(item), n = b.length;
  if (n === 0) return Buffer.from([0x00]);
  if (n === 1 && b[0] >= 1 && b[0] <= 16) return Buffer.from([0x50 + b[0]]);
  if (n === 1 && b[0] === 0x81) return Buffer.from([0x4f]);
  if (n <= 75) return Buffer.concat([Buffer.from([n]), b]);
  if (n <= 255) return Buffer.concat([Buffer.from([0x4c, n]), b]);
  if (n <= 65535) return Buffer.concat([Buffer.from([0x4d, n & 255, n >> 8]), b]);
  const h = Buffer.alloc(5); h[0] = 0x4e; h.writeUInt32LE(n, 1);
  return Buffer.concat([h, b]);
}
const pushes = (items) => Buffer.concat(items.map(pushItem));

function uLe(n, len) {
  const b = Buffer.alloc(len);
  let v = BigInt(n);
  for (let i = 0; i < len; i++) { b[i] = Number(v & 0xffn); v >>= 8n; }
  return b;
}

function ctxLanesFromOutputs(outputs) {
  const parts = [uLe(outputs.length, 4)];
  for (const o of outputs) {
    const t = o.token;
    let cat = Buffer.alloc(0);
    let com = Buffer.alloc(0);
    let amt = 0n;
    if (t) {
      const rawCat = typeof t.category === 'string' ? Buffer.from(t.category, 'hex') : Buffer.from(t.category);
      const revCat = Buffer.from(rawCat).reverse();
      const capStr = t.capability ?? t.nft?.capability;
      const cap = capStr === 'mutable' ? [1] : capStr === 'minting' ? [2] : [];
      cat = Buffer.concat([revCat, Buffer.from(cap)]);
      const rawCom = t.commitment ?? t.nft?.commitment;
      if (rawCom) com = typeof rawCom === 'string' ? Buffer.from(rawCom, 'hex') : Buffer.from(rawCom);
      amt = BigInt(t.amount ?? 0n);
    }
    const lb = typeof o.lockingBytecode === 'string' ? Buffer.from(o.lockingBytecode, 'hex') : Buffer.from(o.lockingBytecode);
    parts.push(uLe(o.valueSatoshis, 8), uLe(cat.length, 1), cat, uLe(com.length, 2), com, uLe(amt, 8), uLe(lb.length, 4), lb);
  }
  const h = sha256(Buffer.concat(parts));
  return [0, 1, 2, 3].map((k) => {
    let v = 0n;
    for (let i = 6; i >= 0; i--) v = (v << 8n) | BigInt(h[7 * k + i]);
    return v;
  });
}

function domainHeader() {
  const h = new Uint8Array(24);
  h.set(Buffer.from('whir-m1-d13-v2'), 0);
  h[14] = M0; h[15] = LB0; h[16] = K0; h[17] = Q0;
  h[18] = M_FINAL; h[19] = SALT_BYTES; h[20] = ZK_FLAGS;
  h[21] = FOLD_POW; h[22] = QUERY_POW; h[23] = DEG_ZC;
  return h;
}
const INIT_ST = sha256(domainHeader());

// Pure transcript replayer: NEVER checks PoW threshold or proof validity.
class Transcript {
  constructor() { this.st = Uint8Array.from(INIT_ST); }
  observe(bytes) { this.st = sha256(this.st, Uint8Array.of(0), bytes); }
  squeezeEF() {
    for (;;) {
      this.st = sha256(this.st, Uint8Array.of(1));
      const v0 = readU64le(this.st, 0);
      const v1 = readU64le(this.st, 8);
      const v2 = readU64le(this.st, 16);
      if (v0 < P && v1 < P && v2 < P) return [v0, v1, v2];
    }
  }
  advancePow(bits, nonceBytes) {
    if (bits === 0) return;
    this.st = sha256(this.st, Uint8Array.of(3), nonceBytes);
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

function rcPhaseTable() {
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
const RCT = rcPhaseTable();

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

function applyMeInvEF(x) {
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
      const coeff = modP(M4_INV35[r][c]);
      a = efAdd(a, efScale(u[c], coeff));
      b = efAdd(b, efScale(v[c], coeff));
    }
    out[r] = efScale(a, INV_105);
    out[4 + r] = efScale(b, INV_105);
  }
  return out;
}

function applyMiEF(x) {
  let sum = [0n, 0n, 0n];
  for (let i = 0; i < 8; i++) sum = efAdd(sum, x[i]);
  return x.map((xi, j) => efAdd(efScale(xi, MATRIX_DIAG_8[j]), sum));
}

function evalEqJS(a, b) {
  let acc = [1n, 0n, 0n];
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub([1n, 0n, 0n], a[i]), efSub([1n, 0n, 0n], b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

function evalAirCompactJS(r, col, next, root, nf, alpha) {
  const om = (v) => efSub([1n, 0n, 0n], v);
  const sel0 = efMul(om(r[5]), om(r[6]));
  const sel1 = efMul(r[5], om(r[6]));
  const sel2 = efMul(om(r[5]), r[6]);

  let tail0 = [1n, 0n, 0n];
  for (let i = 1; i < 5; i++) tail0 = efMul(tail0, om(r[i]));
  const isSlot0 = efMul(om(r[0]), tail0);
  const isSlot1 = efMul(r[0], tail0);
  const notSlot0 = om(isSlot0);

  const y = [];
  for (let c = 0; c < 32; c++) {
    const rc = efAdd(efAdd(efScale(sel0, RCT[0][c]), efScale(sel1, RCT[1][c])), efScale(sel2, RCT[2][c]));
    y.push(efSbox7(efAdd(col[c], rc)));
  }
  const sIn = applyMeInvEF(col.slice(0, 8));

  // Phase 0 (49 constraints, 32-S-box AIR)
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

function evalW0CompactJS(z, rZc, rSh, gammaCol, betaSh, eta) {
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

// Non-throwing Post-Order DFS pruned multiproof sharder matching CashVM MERKLE_PRUNED!
const ZERO32 = new Uint8Array(32);
function shardPrunedMultiproofSafe(height, allLeaves, allSibs, subIndices) {
  if (subIndices.length === 0) return Buffer.alloc(0);
  const nodes = Array.from({length: height + 1}, () => new Map());
  let cur = allLeaves.map(([idx, h]) => [idx, h]);
  let sPos = 0;
  for (let lvl = 0; lvl < height; lvl++) {
    for (const [idx, h] of cur) nodes[lvl].set(idx, h);
    const next = [];
    let i = 0;
    while (i < cur.length) {
      const [idx, h] = cur[i];
      if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1][0] === idx + 1) {
        next.push([idx >> 1, sha256(h, cur[i + 1][1])]);
        i += 2;
      } else {
        const sib = sPos < allSibs.length ? allSibs[sPos++] : ZERO32;
        nodes[lvl].set(idx ^ 1, sib);
        next.push([idx >> 1, (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h)]);
        i += 1;
      }
    }
    cur = next;
  }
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
        subSibs.push(nodes[lvl].get(idx ^ 1) ?? ZERO32);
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
  return Buffer.concat(subSibs);
}

export function encode({proof, publicValues, outputs}) {
  const buf = Uint8Array.from(proof);
  let pos = 0;
  const take = (n) => {
    if (pos + n <= buf.length) {
      const s = buf.subarray(pos, pos + n);
      pos += n;
      return s;
    }
    const out = new Uint8Array(n);
    if (pos < buf.length) out.set(buf.subarray(pos));
    pos += n;
    return out;
  };

  const nfRaw = publicValues.slice(4, 8).map(BigInt);
  const nfMod = nfRaw.map(modP);
  const nfBytes = Buffer.concat(nfRaw.map(u64leRaw));
  const ctxLanes = outputs ? ctxLanesFromOutputs(outputs) : publicValues.slice(8, 12).map((x) => modP(BigInt(x)));

  const tr = new Transcript();
  tr.observe(Buffer.concat([...ROOT_T0.map(u64leRaw), nfBytes, ...ctxLanes.map(u64leRaw)]));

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
  const colEval = Array.from({length: N_COLS}, (_, i) => readEFMod(outEvals, 24 * i));
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEFMod(outEvals, 24 * (N_COLS + i)));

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
    if (FOLD_POW > 0) tr.advancePow(FOLD_POW, take(8));
    alphas0.push(tr.squeezeEF());
  }
  const fpoly = take(FINAL_LEN * 24); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (QUERY_POW > 0) tr.advancePow(QUERY_POW, take(8));
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const proofHead = buf.subarray(headStart, Math.min(pos, buf.length));

  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib0Count = readU16le(take(2), 0);
  const sib0 = [];
  for (let i = 0; i < sib0Count; i++) sib0.push(take(32));

  const pos0 = Uint8Array.from(q0Raw.map((x) => q0Unique.indexOf(x)));
  const shared = Buffer.concat([
    rt0,
    ...alphas0.map(encodeEF),
    ...alphaFin.map(encodeEF),
    ...rZc.map(encodeEF),
    ...rSh.map(encodeEF),
    encodeEF(alphaAir),
    encodeEF(gammaCol),
    encodeEF(betaSh),
    encodeEF(eta),
    Uint8Array.of(q0Unique.length),
    ...q0Unique.map(u32le),
    pos0,
  ]);

  const airV = evalAirCompactJS(rZc, colEval, nextEval, ROOT_T0, nfMod, alphaAir);
  const w0V = evalW0CompactJS([...alphas0, ...alphaFin], rZc, rSh, gammaCol, betaSh, eta);
  const aux48 = Buffer.concat([encodeEF(airV), encodeEF(w0V)]);

  const all0 = t0Leaves.map((l) => [l.idx, l.hash]);
  const ranges = [
    [0, Q0_SHARD0],
    [Q0_SHARD0, q0Unique.length],
  ];
  const shardItems = ranges.map(([lo, hi], si) => {
    const subIdx = q0Unique.slice(lo, hi);
    const sibs = shardPrunedMultiproofSafe(TREE0_H, all0, sib0, subIdx);
    const leaves = Buffer.concat(t0Leaves.slice(lo, hi).map((l) => l.raw));
    const pad = new Uint8Array(Math.max(0, PAD_TARGETS[si] - sibs.length));
    return [leaves, sibs, pad];
  });

  const items = [
    [nfBytes, proofHead, shared],
    [BLOB1, aux48],
    shardItems[0],
    shardItems[1],
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
`;
}

function buildClaimsJson() {
  return {
    schema: 'stark-claims-v1',
    zeroKnowledge: 'yes',
    malleablePushes: [],
    deploymentPremises: [
      'ROOT of the benchmark tree T0 is a constant of the code (code/blob1.hex). The code verifies statements of that tree only.',
      'Every input of the verdict transaction is locked by R (code/R.hex, 70 B bare P2S script). R enforces TXINPUTCOUNT == 4, identical UTXO locking bytecode on all 4 inputs, and SHA-256 of code/blob1.hex on input 1.',
      'M1 is not a pool: nothing here prevents a second transaction with the same proof (RULES §10).',
      'The code does not inspect tokens on its inputs. A token the statement pays out is carried by the coin of input 0 (plan.json statementTokens).',
    ],
    openSystem: {
      calculator: 'whir-crs',
      proofFormat: 'whir-m1-d13-v2',
      field: 'goldilocks',
      digestBytes: 32,
      params: {
        name: 'WHIR-M1-D13-v2-GL3-lb12-k6-q17',
        field: 'goldilocks',
        extensionDegree: 3,
        hash: 'sha256',
        digestBytes: 32,
        whir: {
          m0: M0,
          logInvRate0: LB0,
          foldFactors: [K0],
          domainShrink: [],
          oodSamples: [],
          queries: [Q0],
          caps: [0],
          powBits: {
            fold: [PROD_CFG.foldPow],
            ood: [],
            query: [PROD_CFG.queryPow],
            combine: [],
          },
          multifoldConservative: false,
        },
        outerAir: {
          name: 'M1-3phase-compact-32sbox-row-blinded',
          logRows: LOG_ROWS,
          width: N_COLS,
          nextCols: N_NEXT,
          constraints: 109,
          maxDegree: 7,
          hasShift: true,
          publicValues: 12,
          zkMaskSumcheck: true,
        },
        zk: {
          declared: 'yes',
          rowBlindingVar: true,
          blindingPoly: false,
          foldedSelectorLsb: true,
          whirFoldLibraMask: true,
          saltBytes: SALT_BYTES,
        },
      },
      theorems: {
        outer_ali_batch: '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (AIR constraint batch)',
        outer_zerocheck_tau: '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (zerocheck eq_tau)',
        outer_zerocheck_sc: '[ACFY25] Thm 5.1 list-size union bound + Sumcheck (Lund et al.)',
        outer_shift_beta: '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (shift column batch)',
        outer_shift_sc: '[ACFY25] Thm 5.1 list-size union bound + Sumcheck (Lund et al.)',
        outer_eval_batch: '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (column eval batch)',
        outer_eta_batch: '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (multi-claim eta batch)',
        r0_fold_pg: '[BCIKS20] Thm 7.4 + [ACFY25] Thm 4.8 / 5.1 (Johnson-regime MCA for binary folds)',
        r0_sumcheck: '[ACFY25] Thm 5.1 (WHIR internal degree-2 sumcheck)',
        r0_query: '[ACFY25] Thm 5.1 / 5.6 (Johnson-regime query soundness)',
        final_sumcheck: 'Sumcheck (Lund et al., explicit final polynomial, L = 1)',
        digest: '[BGKTTZ] Cor. 5',
      },
      transcriptOrder: [
        'init(SHA256(domainHeader))',
        'observe(0x00 || ROOT || NF || CTX)',
        'observe(rt0)',
        'observe(h_zc) -> squeeze(alpha_air, tau[0..5], rho_zc)',
        'outer-zerocheck(7 rounds deg-8)',
        'observe(col_eval[0..32], next_eval[0..12], v_g_zc)',
        'observe(h_sh) -> squeeze(beta_sh, rho_sh)',
        'outer-shift-sumcheck(7 rounds deg-2)',
        'observe(sigma_shift, v_g_sh) -> squeeze(gamma_col, eta)',
        'whir-r0-sumcheck(6 rounds deg-2 + 27-bit PoW each)',
        'observe(a_final[0..128])',
        'whir-final-sumcheck(7 rounds deg-2)',
        'pow(28-bit) -> squeeze_queries(Q0=17)',
      ],
    },
  };
}

function buildArgumentMd(prog, wasmBytes) {
  return `# WHIR-M1-D13-v2 (\`whir-m1-d13-v2\`) — 4-Input Sub-36 KB Open-System BCH-2026 Verifier

## 1. Protocol Summary & Soundness (\`whir_bits.py\` — Calculated, Not Proved)

\`whir-m1-d13-v2\` is a single-transaction, **4-input** BCH-2026 CashVM verifier for the
\`private-spend/M1\` statement (30-level Poseidon2-Goldilocks Merkle membership + nullifier derivation
+ transaction output binding \`CTX\`), combining three structural improvements over \`whir-m1-d13\`:

1. **\`PROD_LB12_Q17\` Geometry ($q_0 = 17$, \`foldPow = [27]\`, \`queryPow = [28]\`):** Cuts one Tree-0
   query ($18 \\to 17$) while staying strictly within \`powCapBitsPerSite = 28\` and clearing $\\ge 128$
   bits in standard Johnson, conservative multifold, and Lean 4 multi-step union-sum bounds
   (\`VerifierSoundness.WhirM1D13.prodQ17StdConfig\`).
2. **32-S-box Compact 3-Phase M1 AIR ($M_E \\cdot s_{\\text{in}}$ in Phase 0):** Storing
   $s_0 = M_E \\cdot s_{\\text{in}}$ directly in Phase-0 columns \`0..7\` cuts total \`EVAL_AIR\` S-boxes
   from $40 \\to 32$ ($-20\\%$), eliminates \`RC_INIT0_BLOB\`, shares \`HORNER_ME(y[0..8])\` between
   Phase 0 and Phase 2, and recovers $s_{\\text{in}} = M_E^{-1} \\cdot \\text{col}[0..7]$ linearly via
   \`CashIR\`-compiled \`M4_INV35_ROW\` / \`M4_INV35_P\` / \`ME_INV_SPLIT\`.
3. **4-Input \`9q + 8q\` Single-Blob Layout + Negated-Butterfly \`QUAD_STEP\` + Unrolled \`GH=16\`
   \`FINAL_EVAL\`:** Eliminates an entire funding & spending input ($5 \\to 4$ inputs), shrinks \`blob1\`
   to **${prog.codeBlob.length} B** (using 13 \`CashIR\`-compiled kernels including Lean-4-certified
   \`UNP_EF\` & \`MULE_PK\`), and reduces total score by **~2,700 B (-7.0%)** below \`whir-m1-d13\`
   (sub-36 KB even on the largest-output statement \`public/03\`).

- **Compact 3-Phase M1 AIR:** Compresses all 31 Poseidon2-Goldilocks permutations (1 nullifier + 30
  Merkle levels) into $32$ slots $\\times$ $3$ active phases ($96$ active rows) + $32$ row-blinding
  randomizer rows ($128 = 2^7$ rows $\\times$ $32$ columns = $4{,}096$ cells), with $109$ constraints of
  max degree $7$ (degree-$8$ zerocheck with $\\text{eq}_5(\\tau, x_{0..4})$ and phase selectors).
- **1-Round Committed MLE (Tree 0 only):** $M_0 = 13$ variables ($2^{13} = 8{,}192$ base-field
  evaluations: $4{,}096$ trace cells at $X_0 = 0$ + $4{,}096$ randomizer cells at $X_0 = 1$), starting
  blowup $\\ell_0 = 12$ ($N_0 = 2^{25}$, $\\rho_0 = 2^{-12}$), single folding round $k_0 = 6$ directly to
  $M_{\\text{final}} = 7$ ($128$ explicit extension-field monomials), and a single pruned SHA-256 Merkle
  tree of height $19$ (cap $0$) with $q_0 = 17$ queries (no Tree 1, no OOD round).
- **Proof-of-Work:** \`foldPow = [27]\` (6 rounds $\\times$ 27-bit in R0) and \`queryPow = [28]\` before
  Tree 0 query sampling (all $\\le 28$-bit cap).
- **Soundness (\`whir_bits.py 0.4.0-draft\`, published theorems only):**
  - Standard Johnson regime (\`multifoldConservative: false\`): $\\lambda_{\\text{IOP}} = 129.00$ bits
    (binding round \`r0_query\`, $\\mu = [12]$), $\\lambda = 128.00$ bits, strict digest $127.21$ bits;
    at union-optimal slack $\\mu = [7]$ the full multi-step union sum clears $128.17$ bits (formally
    checked in Lean 4 \`WhirM1D13.lean\`).
  - Conservative multifold check (\`multifoldConservative: true\`): $\\lambda_{\\text{IOP}} = 128.26$ bits
    (binding round \`r0_fold_pg\`, $\\mu = [7]$) — clearing $\\ge 128$ bits even under the conservative
    $63\\times$ multifold curve bound.

## 2. Zero-Knowledge & Transcript Hardening (\`B1\`–\`B3\`, \`M1\`, \`M3\`, \`m3\`)

- **B1 (Final-polynomial blinding via LSB selector \`X_0\`):** The witness/randomizer selector $X_0$ sits
  at bit 0 (LSB) and is folded in WHIR Round 0 step 0. Block-spread Libra masks occupy only $X_3..X_5 = 0$,
  leaving 4,096 fresh base randomizers ($> 3.7\\times$ the 1,088 opened Tree 0 cells) masking \`a_final\`.
- **B2 (Outer evaluation blinding via phase 3):** Rows $96..127$ (phase $3$, $(x_5, x_6) = (1, 1)$) hold
  32 uniform random Goldilocks rows per column. Zerocheck selects phases $0, 1, 2$ exclusively, and
  Shift Sumcheck couples phase $3$ to itself via $\\text{next}_5$, uniformly blinding all 44 outer column
  evaluations and \`sigma_shift\`.
- **B3 (WHIR sumcheck & Merkle hiding):** Dedicated Libra masks blind both outer sumchecks; folding
  $X_0$ at R0 step 0 masks the WHIR R0 and Final sumchecks; every 512 B Tree 0 leaf carries a 128-bit
  (16 B) deterministic leaf salt derived from \`zkSeedHex\`.
- **M1 (Bias-free rejection sampling):** \`SQZ_EF\` in both Rust and CashVM performs exact rejection
  sampling over $\\mathbb{F}_{p^3}$ (rejecting any 64-bit lane $\\ge p$).
- **M3 (Domain-separated transcript):** Initial state \`SHA256(domainHeader)\` pins protocol tag
  \`whir-m1-d13-v2\`, full geometry, ZK flags, and PoW bits; every step uses explicit 1-byte tags
  (\`0x00\` observe, \`0x01\` squeeze EF, \`0x02\` squeeze queries, \`0x03\` PoW).
- **m3 (CTX lane range & canonical residues):** CashVM introspection derives \`CTX\` directly from the
  verdict transaction's outputs as four 56-bit LE lanes ($< 2^{56}$). Every field lane in \`NF\`, outer
  sumchecks, outer evaluations, \`a_final\`, and Tree 0 leaves is verified strictly $< p$.

## 3. Four-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends an identical **${prog.locking.length} B bare P2S** locking script (\`code/R.hex\`) that
enforces \`TXINPUTCOUNT == ${N_INPUTS}\`, checks \`UTXOBYTECODE == ACTIVEBYTECODE\` across all 4 inputs,
pins \`SHA256(blob1)\` on Input 1's first push, defines \`blob1\` (${prog.codeBlob.length} B), and dispatches
by \`INPUTINDEX\`:

| Input | Role | Unlocking Stack (\`DEPTH\` checked) | Checks Owned |
|---|---|---|---|
| **0** | \`HEAD\` | \`[NF(32), PHEAD, SHARED]\` (depth 3) | \`NF < p\`; \`CTX\` output introspection; full domain-separated FS transcript; all 7 PoWs (6×27b + 28b); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; \`EVAL_FINAL_MLE(128)\` (all 384 \`a_final\` lanes $< p$); \`SHARED[0..776]\` prefix + \`SQZ_Q_VERIFY(Q0=17)\`; terminal equation combining \`AUX48\` |
| **1** | \`CODE\` | \`[blob1(${prog.codeBlob.length} B), AUX48(48)]\` (depth 2) | Carries single compacted code blob; verifies \`AUX48 = AIR_V || W0_V\` via 32-S-box \`EVAL_AIR\` (109 constraints against \`ROOT_T0\` and \`NF\`) and \`EVAL_W0\` ($M_0 = 13$ weight + spread Libra masks) |
| **2** | \`TREE-0p0\` | \`[L0(4752), S0, PAD0]\` (depth 3) | Checked zero-pad \`PAD0 == 0 (${PAD_TARGETS[0]} - |S0|) NUM2BIN\`; Post-Order DFS pruned SHA-256 Merkle ($h=19$) vs \`rt0\`; negated-butterfly base-field \`k0=6\` \`LSHIFTNUM\` fold ($< p$ checked) verified against unrolled \`GH=16\` \`FINAL_EVAL(a_final, u)\` for queries \`0..9\` |
| **3** | \`TREE-0p1\` | \`[L1(4224), S1, PAD1]\` (depth 3) | Checked zero-pad \`PAD1 == 0 (${PAD_TARGETS[1]} - |S1|) NUM2BIN\`; same checks for queries \`9..u0\` (8 queries) |

## 4. Zero Malleable Pushes & Guaranteed Constant Size (\`malleablePushes: []\`)

Inputs 2 and 3 use constant-total-size checked zero-pads \`PAD_0\` and \`PAD_1\` satisfying
\`PAD_i == OP_0 (TARGET_i - |SIBS_i|) OP_NUM2BIN\` with \`TARGET = [${PAD_TARGETS[0]}, ${PAD_TARGETS[1]}]\`:
- **Input 2 ($q = 9, h = 19$):** Mathematical maximum pruned siblings is $142 \\times 32 = 4{,}544$ B,
  so \`PAD_0\` always lies in $[256, ${PAD_TARGETS[0]}]$ B (strictly 3-byte \`OP_PUSHDATA2\` header).
- **Input 3 ($q = 8, h = 19$):** Mathematical maximum pruned siblings is $128 \\times 32 = 4{,}096$ B,
  so \`PAD_1\` always lies in $[256, ${PAD_TARGETS[1]}]$ B (strictly 3-byte \`OP_PUSHDATA2\` header).
- Both inputs therefore have **mathematically guaranteed constant unlocking sizes** across all
  possible sibling counts, **0 malleable bytes**, and worst-case all-odd-sibling op-cost $< 98.7\\%$.

## 5. Deterministic WASI Prover (4-Way SIMD128 PoW)

\`prover/prover.wasm\` (${wasmBytes.length.toLocaleString()} B, zero-dependency pure Rust compiled for
\`wasm32-wasip1\` with \`+simd128\`) implements \`version\`, \`info\`, \`prove\`, \`verify\`, and \`defects\`
(6 consistent-transcript defects: \`witness\`, \`pow-fold\`, \`pow-query\`, \`air\`, \`zc\`, \`sh\`) with
100% deterministic lowest-nonce PoW execution from \`(treeId, noteIndex, ctxHex, zkSeedHex)\` and
zero reliance on OS time or randomness.
`;
}

function main() {
  const {outDir, wasmPath} = parseCli(process.argv.slice(2));

  console.log(`Compiling 4-input single-blob BCH-2026 P2S program for WHIR-M1-D13-v2 (pow=${JSON.stringify(PROD_CFG)}, pad=${JSON.stringify(PAD_TARGETS)})...`);
  const prog = buildProgram(T0_ROOT, PROD_CFG);
  const in1Unl = prog.codeBlob.length + 52;
  console.log(`  R     : ${prog.locking.length} B (<= 201 B)`);
  console.log(`  blob1 : ${prog.codeBlob.length} B (raw ${prog.rawCodeLen} B, ${prog.compactStats?.outlinesAdded ?? 0} outlines; In1 unlock=${in1Unl} B <= 10,000 B)`);

  if (in1Unl > 10_000) {
    throw new Error(`Input 1 unlocking ${in1Unl} B > 10,000 B standard limit`);
  }

  fs.mkdirSync(path.join(outDir, 'code'), {recursive: true});
  fs.mkdirSync(path.join(outDir, 'prover'), {recursive: true});

  const targetWasm = path.join(outDir, 'prover', 'prover.wasm');
  if (wasmPath) {
    fs.copyFileSync(wasmPath, targetWasm);
    console.log(`  prover.wasm copied from ${wasmPath}`);
  } else {
    console.log(`Compiling ${PROVER_SRC} -> ${targetWasm} (wasm32-wasip1 +simd128)...`);
    execFileSync('rustc', [
      '--target', 'wasm32-wasip1',
      '--edition', '2021',
      '-O',
      '-C', 'target-feature=+simd128',
      '-C', 'strip=symbols',
      PROVER_SRC,
      '-o', targetWasm,
    ], {stdio: 'inherit'});
  }
  const wasmBytes = fs.readFileSync(targetWasm);

  const rHex = Buffer.from(prog.locking).toString('hex') + '\n';
  const blobHex = Buffer.from(prog.codeBlob).toString('hex') + '\n';
  fs.writeFileSync(path.join(outDir, 'code', 'R.hex'), rHex);
  fs.writeFileSync(path.join(outDir, 'code', 'blob1.hex'), blobHex);

  const plan = {
    schema: 'stark-plan-v1',
    id: path.basename(outDir),
    board: 'private-spend.open-system.bch-2026.128',
    licence: 'MIT',
    code: [
      {name: 'R', file: 'code/R.hex', sha256: sha256Hex(prog.locking)},
      {name: 'blob1', file: 'code/blob1.hex', sha256: sha256Hex(prog.codeBlob)},
    ],
    funding: Array.from({length: N_INPUTS}, (_, i) => ({
      code: 'R',
      wrap: 'p2s',
      valueSats: i === 0 ? 1000000 : 2000,
      ...(i === 0 ? {statementTokens: true} : {}),
    })),
    txs: [
      {
        inputs: Array.from({length: N_INPUTS}, (_, i) => ({from: `funding:${i}`})),
        verdict: true,
      },
    ],
  };
  fs.writeFileSync(path.join(outDir, 'plan.json'), JSON.stringify(plan, null, 1) + '\n');
  fs.writeFileSync(path.join(outDir, 'claims.json'), JSON.stringify(buildClaimsJson(), null, 1) + '\n');
  fs.writeFileSync(path.join(outDir, 'encode.mjs'), buildEncodeSource());
  fs.writeFileSync(path.join(outDir, 'ARGUMENT.md'), buildArgumentMd(prog, wasmBytes));

  const files = [
    'plan.json', 'claims.json', 'encode.mjs', 'ARGUMENT.md',
    'code/R.hex', 'code/blob1.hex', 'prover/prover.wasm',
  ];
  let totalBytes = 0;
  console.log(`\nExported open-system entry to ${outDir}:`);
  for (const f of files) {
    const p = path.join(outDir, f);
    const sz = fs.statSync(p).size;
    totalBytes += sz;
    console.log(`  ${f.padEnd(20)} ${String(sz).padStart(9)} B  sha256=${sha256Hex(fs.readFileSync(p)).slice(0, 16)}...`);
  }
  console.log(`  TOTAL (${files.length} files): ${totalBytes.toLocaleString()} B (<= 8,000,000 B limit)`);
}

main();
