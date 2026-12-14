#!/usr/bin/env node
// Reproducible exporter for the `whir-m1-v2` open-system entry in `zk-verifier-bench`:
//   node stark/whir-m1/onchain/export-entry.mjs [--out <dir>] [--wasm <prebuilt.wasm>]
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram, PAD_TARGETS, N_INPUTS} from './tx.mjs';
import {RC_INIT, RC_FINAL, RC_INT, MATRIX_DIAG_8, M4, IV_NF} from './lib/head_ops.mjs';
import {
  M0, LB0, K0, Q0, M1, LB1, K1, Q1, M_FINAL, TREE0_H, TREE1_H, SALT_BYTES, G1_SHIFT, ZK_FLAGS, LOG_ROWS_BLIND,
} from './lib/js_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_SRC = path.resolve(__dirname, '../prover/src/main.rs');
const DEFAULT_OUT = path.resolve(__dirname, '../../../../zk-verifier-bench/stark/submission/private-spend.open-system.bch-2026.128/whir-m1-v2');

const T0_ROOT = [
  3641507207672338212n,
  14608417632614513423n,
  15668533551871998608n,
  13199674436785279574n,
];

const PROD_CFG = {
  foldPow: [22, 23],
  queryPow: [26, 26],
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
  return `// encode.mjs: pure witness encoder for whir-m1-v2 (6-input single-blob BCH-2026 P2S verifier).
// Zero verdict logic: never checks proof validity, never refuses a shape-valid proof, and passes
// raw proof bytes faithfully into the 6 input unlockings so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const INV_2 = (P + 1n) / 2n;
const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;
const G1_SHIFT = ${G1_SHIFT}n;
const M64 = (1n << 64n) - 1n;

const LOG_ROWS_BLIND = ${LOG_ROWS_BLIND};
const M0 = ${M0};
const LB0 = ${LB0};
const LOG_N0 = M0 + LB0;
const K0 = ${K0};
const TREE0_H = ${TREE0_H};
const LEAF0_ELEMS = 1 << K0;

const M1 = ${M1};
const LB1 = ${LB1};
const K1 = ${K1};
const TREE1_H = ${TREE1_H};
const LEAF1_ELEMS = 1 << K1;

const M_FINAL = ${M_FINAL};
const FINAL_LEN = 1 << M_FINAL;
const Q0 = ${Q0};
const Q1 = ${Q1};
const Q0_SPLIT = 11;
const Q1_SPLIT = 8;
const SALT_BYTES = ${SALT_BYTES};
const ZK_FLAGS = ${ZK_FLAGS};
const FOLD_POW = ${JSON.stringify(PROD_CFG.foldPow)};
const QUERY_POW = ${JSON.stringify(PROD_CFG.queryPow)};
const PAD_TARGETS = ${JSON.stringify(PAD_TARGETS)};

const ROOT_T0 = ${serBigVec(T0_ROOT)}.map(BigInt);
const RC_INIT = ${serBigMat(RC_INIT)}.map((r) => r.map(BigInt));
const RC_FINAL = ${serBigMat(RC_FINAL)}.map((r) => r.map(BigInt));
const RC_INT = ${serBigVec(RC_INT)}.map(BigInt);
const MATRIX_DIAG_8 = ${serBigVec(MATRIX_DIAG_8)}.map(BigInt);
const M4 = ${JSON.stringify(M4)};
const IV_NF = ${serBigVec(IV_NF)}.map(BigInt);

const modP = (x) => ((x % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;
function fPow(base, exp) {
  let r = 1n, b = modP(base), e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) r = (r * b) % P;
    b = (b * b) % P;
    e >>= 1n;
  }
  return r;
}
const fInv = (a) => fPow(a, P - 2n);
function twoAdicGen(logN) {
  let g = PRIMITIVE_ROOT_32;
  for (let i = logN; i < 32; i++) g = fMul(g, g);
  return g;
}

const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
const efSq = (a) => efMul(a, a);
const efAddBase = (a, s) => [fAdd(a[0], s), a[1], a[2]];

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
function bitrev(x, bits) {
  let r = 0;
  for (let i = 0; i < bits; i++) { r = (r << 1) | (x & 1); x >>= 1; }
  return r;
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
  const h = new Uint8Array(26);
  h.set(Buffer.from('whir-m1-v2'), 0);
  h[10] = M0; h[11] = LB0; h[12] = K0; h[13] = Q0;
  h[14] = M1; h[15] = LB1; h[16] = K1; h[17] = Q1;
  h[18] = M_FINAL; h[19] = Number(G1_SHIFT); h[20] = SALT_BYTES; h[21] = ZK_FLAGS;
  h[22] = FOLD_POW[0]; h[23] = FOLD_POW[1]; h[24] = QUERY_POW[0]; h[25] = QUERY_POW[1];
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

const W_INV_N0 = fInv(twoAdicGen(LOG_N0));
const W_T0 = twoAdicGen(TREE0_H);
const W5_INV = fInv(twoAdicGen(5));
const WK0_INVS = [null, ...[1, 2, 3, 4].map((s) => fInv(twoAdicGen(K0 - s)))];

function foldLeafBase(leafBytes, leafIdx, alphas0) {
  let yBaseInv = fPow(W_INV_N0, leafIdx);
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(16);
  for (let m = 0; m < 16; m++) {
    const v0 = modP(readU64le(leafBytes, 16 * m));
    const v1 = modP(readU64le(leafBytes, 16 * m + 8));
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(W5_INV, bitrev(m, 4));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  yBaseInv = fMul(yBaseInv, yBaseInv);
  for (let s = 1; s < K0; s++) {
    const pairs = 1 << (K0 - 1 - s);
    const wInv = WK0_INVS[s];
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

function evalEqPowBase(z, alpha) {
  let acc = [1n, 0n, 0n], cur = z;
  for (const a of alpha) {
    const twoA = efAdd(a, a);
    const term = efAdd(efSub([1n, 0n, 0n], a), efScale(efSub(twoA, [1n, 0n, 0n]), cur));
    acc = efMul(acc, term);
    cur = fMul(cur, cur);
  }
  return acc;
}

function evalEqJS(a, b) {
  return a.reduce((ac, x, i) => efMul(ac, efAdd(efMul(x, b[i]), efMul(efSub([1n, 0n, 0n], x), efSub([1n, 0n, 0n], b[i])))), [1n, 0n, 0n]);
}

function evalAirJS(r, s, u, sn, root, nf, alpha) {
  let eq5 = [[1n, 0n, 0n]];
  for (let b = 0; b < 5; b++) eq5 = [...eq5.map((v) => efMul(v, efSub([1n, 0n, 0n], r[b]))), ...eq5.map((v) => efMul(v, r[b]))];
  const L = eq5[0], C = eq5[31];
  let F = [0n, 0n, 0n], Pt = [0n, 0n, 0n];
  for (const i of [1, 2, 3, 4, 27, 28, 29, 30]) F = efAdd(F, eq5[i]);
  for (let i = 5; i <= 26; i++) Pt = efAdd(Pt, eq5[i]);
  let z = [1n, 0n, 0n], ls = [1n, 0n, 0n];
  for (let i = 5; i < 10; i++) { z = efMul(z, efSub([1n, 0n, 0n], r[i])); ls = efMul(ls, r[i]); }
  const isFirst = efMul(L, z), isLast = efMul(C, ls), cNotLast = efMul(C, efSub([1n, 0n, 0n], ls)), cZ = efMul(C, z);
  const rc = Array.from({length: 8}, () => [0n, 0n, 0n]);
  for (let ri = 0; ri < 4; ri++) {
    for (let i = 0; i < 8; i++) {
      rc[i] = efAdd(rc[i], efAdd(efScale(eq5[1 + ri], RC_INIT[ri][i]), efScale(eq5[27 + ri], RC_FINAL[ri][i])));
    }
  }
  for (let ri = 0; ri < 22; ri++) rc[0] = efAdd(rc[0], efScale(eq5[5 + ri], RC_INT[ri]));
  const x = s.map((si, i) => efAdd(si, rc[i]));
  const u2x = u.map((ui, i) => efMul(efSq(ui), x[i]));
  let acc = [0n, 0n, 0n];
  const push = (c) => { acc = efAdd(efMul(acc, alpha), c); };
  const sig0 = efAdd(F, Pt);
  for (let i = 0; i < 8; i++) push(efMul(i === 0 ? sig0 : F, efSub(u[i], efMul(efSq(x[i]), x[i]))));
  const tm = efAdd(Pt, L), th = efAdd(tm, C);
  for (let i = 0; i < 8; i++) push(efMul(i === 0 ? L : i <= 4 ? tm : th, u[i]));
  const omc = efSub([1n, 0n, 0n], C);
  let ptSum = u2x[0];
  for (let i = 1; i < 8; i++) ptSum = efAdd(ptSum, s[i]);
  for (let j = 0; j < 8; j++) {
    let meF = [0n, 0n, 0n], meL = [0n, 0n, 0n];
    for (let i = 0; i < 8; i++) {
      const m = BigInt(M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1));
      meF = efAdd(meF, efScale(u2x[i], m));
      meL = efAdd(meL, efScale(s[i], m));
    }
    const miJ = efAdd(efScale(j === 0 ? u2x[0] : s[j], MATRIX_DIAG_8[j]), ptSum);
    const rhs = efAdd(efMul(F, meF), efAdd(efMul(Pt, miJ), efMul(L, meL)));
    push(efSub(efMul(omc, sn[j]), rhs));
  }
  for (let j = 0; j < 8; j++) {
    const wj = j < 4 ? efAdd(s[j], efMul(u[4], efSub(u[j], s[j]))) : efAdd(u[j - 4], efMul(u[4], efSub(s[j - 4], u[j - 4])));
    push(efMul(cNotLast, efSub(sn[j], wj)));
  }
  push(efMul(efMul(C, u[4]), efSub(u[4], [1n, 0n, 0n])));
  push(efMul(cZ, u[4]));
  for (let k = 0; k < 4; k++) push(efMul(isFirst, efSub(s[4 + k], [IV_NF[k], 0n, 0n])));
  for (let j = 0; j < 4; j++) push(efMul(cZ, efSub(s[j], [nf[j], 0n, 0n])));
  for (let j = 0; j < 4; j++) push(efMul(isLast, efSub(s[j], [root[j], 0n, 0n])));
  for (let i = 0; i < 5; i++) push(efMul(isLast, u[i]));
  return acc;
}

function evalW0JS(z, rv, rpv, gm, bt, et) {
  let cwg = [1n, 0n, 0n], gp = gm;
  for (let b = 0; b < 4; b++) { cwg = efMul(cwg, efAdd(efSub([1n, 0n, 0n], z[12 + b]), efMul(gp, z[12 + b]))); gp = efSq(gp); }
  let cwb = efSub([1n, 0n, 0n], z[15]), bp = bt;
  for (let b = 0; b < 3; b++) { cwb = efMul(cwb, efAdd(efSub([1n, 0n, 0n], z[12 + b]), efMul(bp, z[12 + b]))); bp = efSq(bp); }
  const wit = efMul(efSub([1n, 0n, 0n], z[0]), efAdd(efMul(evalEqJS(rv, z.slice(1, 12)), cwg), efMul(et, efMul(evalEqJS(rpv, z.slice(1, 12)), cwb))));
  let eq6 = [[1n, 0n, 0n]];
  for (let b = 0; b < 6; b++) eq6 = [...eq6.map((v) => efMul(v, efSub([1n, 0n, 0n], z[5 + b]))), ...eq6.map((v) => efMul(v, z[5 + b]))];
  const et2 = efSq(et), et3 = efMul(et2, et), et4 = efMul(et3, et), et5 = efMul(et4, et);
  let zcA = efMul(eq6[0], efAdd(efScale(et2, 2048n), et3));
  let k = 1;
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { let pw = rv[i]; for (let d = 1; d <= 5; d++) { zcA = efAdd(zcA, efMul(eq6[k++], efAdd(efScale(et2, 1024n), efMul(et3, pw)))); pw = efMul(pw, rv[i]); } }
  let shA = efMul(eq6[0], efAdd(efScale(et4, 2048n), et5));
  k = 1;
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 1024n), efMul(et5, rpv[i])))); shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 1024n), efMul(et5, efSq(rpv[i]))))); }
  const lane = efAdd(efMul(efSub([1n, 0n, 0n], z[12]), efSub([1n, 0n, 0n], z[13])), efAdd(efMul([0n, 1n, 0n], efMul(z[12], efSub([1n, 0n, 0n], z[13]))), efMul([0n, 0n, 1n], efMul(efSub([1n, 0n, 0n], z[12]), z[13]))));
  let mp = efAdd(efMul(efSub([1n, 0n, 0n], z[11]), zcA), efMul(z[11], shA));
  for (const zi of [1, 2, 3, 4, 14, 15]) mp = efMul(mp, efSub([1n, 0n, 0n], z[zi]));
  mp = efMul(mp, efMul(z[0], lane));
  return efAdd(wit, mp);
}

const ZERO32 = new Uint8Array(32);

// Non-throwing pruned Merkle sharder: works identically to exact sharding on honest proofs,
// and degrades gracefully (zero-filling missing siblings) if a tampered proof changed query indices.
function shardPrunedMultiproofSafe(height, allLeaves, allSibs, subIndices) {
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
        const sib = sp < allSibs.length ? allSibs[sp++] : ZERO32;
        nodes[lvl].set(idx ^ 1, sib);
        const parent = (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h);
        nodes[lvl + 1].set(idx >> 1, parent);
        next.push([idx >> 1, parent]);
        i += 1;
      }
    }
    cur = next;
  }
  const subSibs = [];
  let sc = [...subIndices];
  for (let lvl = 0; lvl < height; lvl++) {
    const next = [];
    for (let i = 0; i < sc.length; ) {
      const idx = sc[i];
      if ((idx & 1) === 0 && i + 1 < sc.length && sc[i + 1] === idx + 1) {
        next.push(idx >> 1);
        i += 2;
      } else {
        const sib = nodes[lvl].get(idx ^ 1) ?? ZERO32;
        subSibs.push(sib);
        next.push(idx >> 1);
        i += 1;
      }
    }
    sc = next;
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
  for (let i = 0; i < 10; i++) tr.squeezeEF(); // tau
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(120)); rZc.push(tr.squeezeEF()); }
  const out600 = take(600); tr.observe(out600);
  const sEval = Array.from({length: 8}, (_, i) => readEFMod(out600, 24 * i));
  const uEval = Array.from({length: 8}, (_, i) => readEFMod(out600, 192 + 24 * i));
  const snEval = Array.from({length: 8}, (_, i) => readEFMod(out600, 384 + 24 * i));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rPrime = [];
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(48)); rPrime.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sigma_shift || v_g_sh
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();

  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    if (FOLD_POW[0] > 0) tr.advancePow(FOLD_POW[0], take(8));
    alphas0.push(tr.squeezeEF());
  }
  const rt1 = take(32); tr.observe(rt1);
  tr.squeezeEF(); // z_ood
  tr.observe(take(24)); // y_ood
  if (QUERY_POW[0] > 0) tr.advancePow(QUERY_POW[0], take(8));
  const stQ0 = Uint8Array.from(tr.st);
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();
  const proofHead = buf.subarray(headStart, Math.min(pos, buf.length));

  const tailStart = pos;
  const alphas1 = [];
  for (let j = 0; j < K1; j++) {
    tr.observe(take(48));
    if (FOLD_POW[1] > 0) tr.advancePow(FOLD_POW[1], take(8));
    alphas1.push(tr.squeezeEF());
  }
  const fpoly = take(FINAL_LEN * 24); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (QUERY_POW[1] > 0) tr.advancePow(QUERY_POW[1], take(8));
  const stQ1 = Uint8Array.from(tr.st);
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const q1Unique = [...new Set(q1Raw)].sort((a, b) => a - b);
  const proofTail = buf.subarray(tailStart, Math.min(pos, buf.length));

  // Tree 0 & Tree 1 openings
  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib0Count = readU16le(take(2), 0);
  const sib0 = [];
  for (let i = 0; i < sib0Count; i++) sib0.push(take(32));

  const t1Leaves = q1Unique.map((idx) => {
    const raw = take(LEAF1_ELEMS * 24 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib1Count = readU16le(take(2), 0);
  const sib1 = [];
  for (let i = 0; i < sib1Count; i++) sib1.push(take(32));

  // Cross-input witness hints
  const pos0 = Uint8Array.from(q0Raw.map((x) => q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(q1Raw.map((x) => q1Unique.indexOf(x)));
  const r1Full = [...alphas1, ...alphaFin];

  const shared = Buffer.concat([
    rt0,
    ...alphas0.map(encodeEF),
    encodeEF(gamma1),
    ...r1Full.map(encodeEF),
    rt1,
    ...rZc.map(encodeEF),
    ...rPrime.map(encodeEF),
    encodeEF(alphaAir),
    encodeEF(gammaCol),
    encodeEF(betaSh),
    encodeEF(eta),
    stQ0,
    stQ1,
    Uint8Array.of(q0Unique.length),
    ...q0Unique.map(u32le),
    pos0,
    Uint8Array.of(q1Unique.length),
    ...q1Unique.map(u32le),
    pos1,
  ]);

  let fbuf = Array.from({length: FINAL_LEN}, (_, i) => readEFMod(fpoly, 24 * i));
  for (let b = 0; b < M_FINAL; b++) {
    const next = [];
    for (let i = 0; i < fbuf.length / 2; i++) next.push(efAdd(fbuf[2 * i], efMul(alphaFin[b], fbuf[2 * i + 1])));
    fbuf = next;
  }
  const fFinV = fbuf[0];
  const airV = evalAirJS(rZc.slice(0, 10), sEval, uEval, snEval, ROOT_T0, nfMod, alphaAir);
  const w0V = evalW0JS([...alphas0, ...r1Full], rZc, rPrime, gammaCol, betaSh, eta);
  const aux72 = Buffer.concat([encodeEF(fFinV), encodeEF(airV), encodeEF(w0V)]);

  const t0Meta = t0Leaves.map(({idx, raw}) => ({
    v: foldLeafBase(raw, idx, alphas0),
    w: evalEqPowBase(fPow(W_T0, idx), r1Full),
  }));
  const t0Partial = (lo, hi) => {
    let pv = [0n, 0n, 0n], pw = [0n, 0n, 0n];
    let gp = efMul(gamma1, gamma1);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma1);
    for (let r = lo; r < hi && r < t0Meta.length; r++) {
      pv = efAdd(pv, efMul(gp, t0Meta[r].v));
      pw = efAdd(pw, efMul(gp, t0Meta[r].w));
      gp = efMul(gp, gamma1);
    }
    return Buffer.concat([encodeEF(pv), encodeEF(pw)]);
  };

  const pvpw0 = t0Partial(0, Q0_SPLIT);
  const pvpw1 = t0Partial(Q0_SPLIT, q0Unique.length);

  const all0 = t0Leaves.map((l) => [l.idx, l.hash]);
  const s0aBytes = shardPrunedMultiproofSafe(TREE0_H, all0, sib0, q0Unique.slice(0, Q0_SPLIT));
  const s0bBytes = shardPrunedMultiproofSafe(TREE0_H, all0, sib0, q0Unique.slice(Q0_SPLIT));
  const l0a = Buffer.concat(t0Leaves.slice(0, Q0_SPLIT).map((l) => l.raw));
  const l0b = Buffer.concat(t0Leaves.slice(Q0_SPLIT).map((l) => l.raw));

  const all1 = t1Leaves.map((l) => [l.idx, l.hash]);
  const s1aBytes = shardPrunedMultiproofSafe(TREE1_H, all1, sib1, q1Unique.slice(0, Q1_SPLIT));
  const s1bBytes = shardPrunedMultiproofSafe(TREE1_H, all1, sib1, q1Unique.slice(Q1_SPLIT));
  const l1a = Buffer.concat(t1Leaves.slice(0, Q1_SPLIT).map((l) => l.raw));
  const l1b = Buffer.concat(t1Leaves.slice(Q1_SPLIT).map((l) => l.raw));

  const pad2 = new Uint8Array(Math.max(0, PAD_TARGETS[2] - s0aBytes.length));
  const pad3 = new Uint8Array(Math.max(0, PAD_TARGETS[3] - s0bBytes.length));
  const pad4 = new Uint8Array(Math.max(0, PAD_TARGETS[4] - s1aBytes.length));
  const pad5 = new Uint8Array(Math.max(0, PAD_TARGETS[5] - s1bBytes.length));

  const items = [
    [nfBytes, proofHead, proofTail, shared],
    [BLOB1, aux72],
    [pvpw0, l0a, s0aBytes, pad2],
    [pvpw1, l0b, s0bBytes, pad3],
    [l1a, s1aBytes, pad4],
    [l1b, s1bBytes, pad5],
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
      'Every input of the verdict transaction is locked by R (code/R.hex, 70 B bare P2S script). R enforces TXINPUTCOUNT == 6, identical UTXO locking bytecode on all 6 inputs, and SHA-256 of code/blob1.hex on input 1.',
      'M1 is not a pool: nothing here prevents a second transaction with the same proof (RULES §10).',
      'The code does not inspect tokens on its inputs. A token the statement pays out is carried by the coin of input 0 (plan.json statementTokens).',
    ],
    openSystem: {
      calculator: 'whir-crs',
      proofFormat: 'whir-m1-v2',
      field: 'goldilocks',
      digestBytes: 32,
      params: {
        name: 'WHIR-M1-v2-GL3-lb10-k54-q21x15',
        field: 'goldilocks',
        extensionDegree: 3,
        hash: 'sha256',
        digestBytes: 32,
        whir: {
          m0: M0,
          logInvRate0: LB0,
          foldFactors: [K0, K1],
          domainShrink: [1],
          oodSamples: [1],
          queries: [Q0, Q1],
          caps: [0, 0],
          powBits: {
            fold: PROD_CFG.foldPow,
            ood: [0],
            query: PROD_CFG.queryPow,
            combine: [0],
          },
          multifoldConservative: false,
        },
        outerAir: {
          name: 'M1-multilinear-row-blinded',
          logRows: LOG_ROWS_BLIND,
          width: 16,
          nextCols: 8,
          constraints: 51,
          maxDegree: 4,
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
        r0_ood: '[ACFY25] Lemma 5.3 (OOD sampling uniqueness over Johnson list)',
        r0_combine: '[ACFY25] Lemma 5.5 (CRS constraint combination)',
        r1_fold_pg: '[BCIKS20] Thm 7.4 + [ACFY25] Thm 4.8 / 5.1 (Johnson-regime MCA for binary folds)',
        r1_sumcheck: '[ACFY25] Thm 5.1 (WHIR internal degree-2 sumcheck)',
        r1_query: '[ACFY25] Thm 5.1 / 5.6 (Johnson-regime query soundness)',
        final_sumcheck: 'Sumcheck (Lund et al., explicit final polynomial, L = 1)',
        digest: '[BGKTTZ] Cor. 5',
      },
      transcriptOrder: [
        'init(SHA256(domainHeader))',
        'observe(0x00 || ROOT || NF || CTX)',
        'observe(rt0)',
        'observe(h_zc) -> squeeze(alpha_air, tau[0..10], rho_zc)',
        'outer-zerocheck(11 rounds deg-5)',
        'observe(s_eval[0..8], u_eval[0..8], sn_eval[0..8], v_g_zc)',
        'observe(h_sh) -> squeeze(beta_sh, rho_sh)',
        'outer-shift-sumcheck(11 rounds deg-2)',
        'observe(sigma_shift, v_g_sh) -> squeeze(gamma_col, eta)',
        'whir-r0-sumcheck(5 rounds deg-2 + 22-bit PoW each)',
        'observe(rt1) -> squeeze(z_ood) -> observe(y_ood)',
        'pow(26-bit) -> squeeze_queries(Q0=21) -> squeeze(gamma1)',
        'whir-r1-sumcheck(4 rounds deg-2 + 23-bit PoW each)',
        'observe(a_final[0..128])',
        'whir-final-sumcheck(7 rounds deg-2)',
        'pow(26-bit) -> squeeze_queries(Q1=15)',
      ],
    },
  };
}

function buildArgumentMd(prog, wasmBytes) {
  return `# WHIR-M1 v2 (\`whir-m1-v2\`) — Open-System BCH-2026 Verifier

## 1. Protocol Summary & Soundness (\`whir_bits.py\` — Calculated, Not Proved)

\`whir-m1-v2\` is a single-transaction, 6-input BCH-2026 CashVM verifier for the \`private-spend/M1\`
statement (30-level Poseidon2-Goldilocks Merkle membership + nullifier derivation + transaction output
binding \`CTX\`), using **Multilinear Zerocheck + Shift Sumcheck + Stacked-MLE WHIR** over
Goldilocks cubic extension $\\mathbb{F}_{p^3} = \\mathbb{F}_p[X]/(X^3 - 7)$ ($p = 2^{64} - 2^{32} + 1$)
with FIPS 180-4 SHA-256.

- **Committed MLE:** $M_0 = 16$ variables ($2^{16} = 65{,}536$ base-field evaluations), starting blowup
  $\\ell_0 = 10$ ($N_0 = 2^{26}$, $\\rho_0 = 2^{-10}$), two folding rounds $k = (5, 4)$ to
  $M_{\\text{final}} = 7$ ($128$ explicit extension-field monomials), domain shrink $s_{\\text{dom}} = 1$
  ($M_1 = 11$, $\\ell_1 = 14$, $N_1 = 2^{25}$, $\\rho_1 = 2^{-14}$), $1$ OOD sample, pruned SHA-256
  Merkle trees of height $21$ (cap $0$) with $q = (21, 15)$ queries.
- **Proof-of-Work:** \`foldPow = [22, 23]\` (5 rounds $\\times$ 22-bit in R0, 4 rounds $\\times$ 23-bit
  in R1) and \`queryPow = [26, 26]\` before Tree 0 and Tree 1 query sampling (all $\\le 28$-bit cap).
- **Soundness (\`whir_bits.py 0.4.0-draft\`, experimental/unreviewed):**
  - Standard Johnson regime (\`multifoldConservative: false\`): $\\lambda_{\\text{IOP}} = 128.94$ bits
    (binding round \`r1_query\`, $\\mu = [8, 5]$), $\\lambda = 128.00$ bits, strict digest $127.21$ bits.
  - Conservative multifold check (\`multifoldConservative: true\`): $\\lambda_{\\text{IOP}} = 128.11$ bits
    (binding round \`r0_query\`, $\\mu = [5, 4]$) — still $\\ge 128$ bits even under the conservative bound.
- **Outer AIR:** Exact 16-column $\\times$ 1024-row M1 Poseidon2 witness trace (analytic \`z\` elimination
  gives 51 constraints of max degree 4), extended to 2048 rows ($\\text{logRows} = 11$) by row-blinding
  variable $x_{10}$.

## 2. Zero-Knowledge & Transcript Hardening (\`B1\`–\`B3\`, \`M1\`, \`M3\`, \`m3\`)

- **B1 (Final-polynomial & OOD blinding via LSB selector \`X_0\`):** The witness/randomizer selector
  $X_0$ is placed at bit 0 (LSB) and folded in WHIR Round 0 step 0. Block-spread Libra masks occupy only
  $X_1 \\dots X_4 = 0$, leaving 15 fresh independent base-field randomizers per 16-element R0 fold block
  (240 disjoint base randomizers per coefficient of \`a_final[0..128]\`).
- **B2 (Outer evaluation blinding via row-blinding variable \`x_10\`):** Half 0 ($x_{10} = 0$) holds the
  real 1024-row M1 trace; Half 1 ($x_{10} = 1$) holds 1024 uniform random Goldilocks rows per column.
  Zerocheck gates the AIR by $(1 - x_{10}) \\cdot \\text{eq}_{10}(\\tau, x_{0..9}) \\cdot \\text{AIR}(x)$
  (degree $\\le 5$) and Shift Sumcheck uses $\\text{next}_{10}(r_{0..9}, y_{0..9}) \\cdot \\text{eq}_1(r_{10}, y_{10})$
  (degree 2), uniformly blinding all 24 outer column evaluations and \`sigma_shift\`.
- **B3 (WHIR sumcheck & Merkle hiding):** Dedicated Libra masks blind both outer sumchecks; folding
  $X_0$ at R0 step 0 supplies 32,531 fresh uniform base randomizers masking WHIR R0/R1/Final sumchecks;
  every Tree 0 and Tree 1 leaf carries a 128-bit (16 B) deterministic leaf salt derived from \`zkSeedHex\`.
- **M1 (Bias-free rejection sampling):** \`SQZ_EF\` in both Rust and CashVM performs exact rejection
  sampling over $\\mathbb{F}_{p^3}$ (rejecting any 64-bit lane $\\ge p$).
- **M3 (Domain-separated transcript):** Initial state \`SHA256(domainHeader)\` pins protocol version
  \`whir-m1-v2\`, full geometry, ZK flags, and PoW parameters; every step uses explicit 1-byte tags
  (\`0x00\` observe, \`0x01\` squeeze EF, \`0x02\` squeeze queries, \`0x03\` PoW).
- **m3 (CTX lane range & canonical residues):** CashVM introspection derives \`CTX\` directly from the
  verdict transaction's outputs as four 56-bit LE lanes ($< 2^{56}$). Every field lane in \`NF\`, outer
  sumchecks, outer evaluations, \`a_final\`, Tree 0 leaves, and Tree 1 leaves is verified strictly $< p$.

## 3. Six-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends an identical **${prog.locking.length} B bare P2S** locking script (\`code/R.hex\`) that
enforces \`TXINPUTCOUNT == ${N_INPUTS}\`, checks \`UTXOBYTECODE == ACTIVEBYTECODE\` across all 6 inputs,
pins \`SHA256(blob1)\` on Input 1's first push, defines \`blob1\` (${prog.codeBlob.length} B), and dispatches
by \`INPUTINDEX\`:

| Input | Role | Unlocking Stack (\`DEPTH\` checked) | Checks Owned |
|---|---|---|---|
| **0** | \`HEAD\` | \`[NF(32), PHEAD, PTAIL, SHARED]\` (depth 4) | \`NF < p\`; \`CTX\` output introspection; full domain-separated FS transcript; all 11 PoWs; 11-rd deg-5 Zerocheck & 11-rd deg-2 Shift SC; WHIR R0/R1/Final sumchecks; \`SHARED[0..1160]\` prefix + \`SQZ_Q_VERIFY(Q0=21, Q1=15)\`; terminal equation combining \`AUX72\` + \`PVPW0/1\` |
| **1** | \`CODE\` | \`[blob1(${prog.codeBlob.length} B), AUX72(72)]\` (depth 2) | Carries single compacted code blob; verifies \`AUX72 = F_FIN_V || AIR_V || W0_V\` via \`EVAL_FINAL_MLE\` (checking all 384 \`a_final\` lanes $< p$), \`EVAL_AIR\` (all 51 M1 Poseidon2 constraints against \`ROOT_T0\` and \`NF\`), and \`EVAL_W0\` ($M_0=16$ weight + spread Libra masks) |
| **2** | \`TREE-0p0\` | \`[PVPW0(48), L0a(2992), S0a, PAD2]\` (depth 4) | Checked zero-pad \`PAD2 == 0 (6400 - |S0a|) NUM2BIN\`; pruned SHA-256 Merkle ($h=21$) vs \`rt0\`; base-field iFFT32 fold ($< p$ checked) + \`EQ_POW11\` partial sums \`PV0 || PW0\` for queries \`0..11\` |
| **3** | \`TREE-0p1\` | \`[PVPW1(48), L0b, S0b, PAD3]\` (depth 4) | Checked zero-pad \`PAD3 == 0 (5888 - |S0b|) NUM2BIN\`; pruned SHA-256 Merkle ($h=21$) vs \`rt0\`; base-field iFFT32 fold ($< p$ checked) + \`EQ_POW11\` partial sums \`PV1 || PW1\` for queries \`11..u0\` |
| **4** | \`TREE-1p0\` | \`[L1a(3200), S1a, PAD4]\` (depth 3) | Checked zero-pad \`PAD4 == 0 (4864 - |S1a|) NUM2BIN\`; pruned SHA-256 Merkle ($h=21$) vs \`rt1\`; $k_1=4$ EF fold ($< p$ checked) checked against \`FINAL_EVAL(a_final, u)\` for queries \`0..8\` |
| **5** | \`TREE-1p1\` | \`[L1b, S1b, PAD5]\` (depth 3) | Checked zero-pad \`PAD5 == 0 (4480 - |S1b|) NUM2BIN\`; pruned SHA-256 Merkle ($h=21$) vs \`rt1\`; $k_1=4$ EF fold ($< p$ checked) checked against \`FINAL_EVAL(a_final, u)\` for queries \`8..u1\` |

## 4. Zero Malleable Pushes (\`malleablePushes: []\`)

Inputs 2–5 use a constant-total-size checked zero-pad \`PAD_i\` satisfying
\`PAD_i == OP_0 (TARGET_i - |SIBS_i|) OP_NUM2BIN\` (\`TARGET = {2: 6400, 3: 5888, 4: 4864, 5: 4480}\`).
Every target strictly exceeds the mathematical maximum pruned sibling bytes at height 21 by $\\ge 256$ B,
so every honest proof has constant unlocking sizes (for \`u0=21, u1=15\`), comfortable op-cost headroom
($\\le 97.1\\%$ worst input under patched BCHN \`OP_DEFINE\` accounting), and **0 malleable bytes**: any bit
flip, length change, or extra stack item on \`PAD_i\` is rejected by Script.

## 5. Deterministic WASI Prover

\`prover/prover.wasm\` (${wasmBytes.length.toLocaleString()} B, zero-dependency pure Rust compiled for
\`wasm32-wasip1\`) implements \`prove\`, \`verify\`, and \`defects\` (3 consistent-transcript defects:
\`witness\`, \`pow\`, \`tree1-final\`) with 100% deterministic execution from
\`(treeId, noteIndex, ctxHex, zkSeedHex)\` and zero reliance on OS time or randomness.
`;
}

function main() {
  const {outDir, wasmPath} = parseCli(process.argv.slice(2));

  console.log(`Compiling 6-input single-blob BCH-2026 P2S program for WHIR-M1 v2 (pow=${JSON.stringify(PROD_CFG)})...`);
  const prog = buildProgram(T0_ROOT, PROD_CFG);
  console.log(`  R     : ${prog.locking.length} B (<= 201 B)`);
  console.log(`  blob1 : ${prog.codeBlob.length} B (raw ${prog.rawCodeLen} B, ${prog.compactStats?.outlinesAdded ?? 0} outlines; In1 unlock=${prog.codeBlob.length + 76} B <= 10,000 B)`);

  if (prog.codeBlob.length + 76 > 10_000) {
    throw new Error(`Input 1 unlocking ${prog.codeBlob.length + 76} B > 10,000 B standard limit`);
  }

  fs.mkdirSync(path.join(outDir, 'code'), {recursive: true});
  fs.mkdirSync(path.join(outDir, 'prover'), {recursive: true});

  const targetWasm = path.join(outDir, 'prover', 'prover.wasm');
  if (wasmPath) {
    fs.copyFileSync(wasmPath, targetWasm);
    console.log(`  prover.wasm copied from ${wasmPath}`);
  } else {
    console.log(`Compiling ${PROVER_SRC} -> ${targetWasm} (wasm32-wasip1)...`);
    execFileSync('rustc', [
      '--target', 'wasm32-wasip1',
      '--edition', '2021',
      '-O',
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
  let total = 0;
  console.log(`\nExported entry to ${outDir}:`);
  for (const f of files) {
    const buf = fs.readFileSync(path.join(outDir, f));
    total += buf.length;
    console.log(`  ${f.padEnd(20)} ${String(buf.length).padStart(9)} B  sha256=${sha256Hex(buf).slice(0, 16)}…`);
  }
  console.log(`  TOTAL: ${files.length} files, ${total.toLocaleString()} B (limits: <= 64 files, <= 8,000,000 B)`);
}

main();
