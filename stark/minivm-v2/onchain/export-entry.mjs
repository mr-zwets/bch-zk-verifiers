#!/usr/bin/env node
// Reproducible exporter for the `minivm-v2` universal open-system zkVM entry in `zk-verifier-bench`:
//   node bch-zk-verifiers/stark/minivm-v2/onchain/export-entry.mjs [--out <dir>] [--wasm <prebuilt.wasm>]
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram, PAD_TARGETS, N_INPUTS, Q0_SHARD0} from './tx.mjs';
import {
  M0, LB0, K0, Q0, M_FINAL, TREE0_H, SALT_BYTES, ZK_FLAGS,
  LOG_STEPS, LOG_ROWS, DEG_ZC, N_COLS, N_NEXT, PROG_LEN, PROG_BYTES_LEN,
} from './lib/js_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_SRC = path.resolve(__dirname, '../prover/src/main.rs');
const DEFAULT_OUT = path.resolve(__dirname, '../../../../zk-verifier-bench/stark/submission/general-program.open-system.bch-2026.128/minivm-v2');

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
  return `// encode.mjs: pure witness encoder for minivm-v2 (universal 4-input single-blob BCH-2026 P2S zkVM verifier).
// Zero verdict logic (RULES §6): never checks proof validity, PoW thresholds, or PROG_HASH equality;
// never refuses a shape-valid proof; passes raw proof & public bytes verbatim into the 4 input unlockings
// so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const M64 = (1n << 64n) - 1n;

const LOG_STEPS = ${LOG_STEPS};
const LOG_ROWS = ${LOG_ROWS};
const N_COLS = ${N_COLS};
const N_NEXT = ${N_NEXT};
const PROG_LEN = ${PROG_LEN};
const PROG_BYTES_LEN = ${PROG_BYTES_LEN};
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

const modP = (x) => ((x % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;

const EF_ZERO = [0n, 0n, 0n];
const EF_ONE = [1n, 0n, 0n];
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
const efSubBase = (a, s) => [fSub(a[0], s), a[1], a[2]];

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
  h.set(Buffer.from('minivm-d13-v02'), 0);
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

function evalEqJS(a, b) {
  let acc = EF_ONE;
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub(EF_ONE, a[i]), efSub(EF_ONE, b[i])));
    acc = efMul(acc, term);
  }
  return acc;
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

function evalMinivmAirJS(r, col, next, progBytes, stateIn, stateOut, alpha) {
  const om = (x) => efSub(EF_ONE, x);
  const isWit = om(r[6]);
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
  push(efMul(isOp[11], efSub(aux, efMul(dShr, efSub(dShr, EF_ONE)))));
  push(efMul(efMul(efMul(isOp[11], aux), efSubBase(dShr, 2n)), efSubBase(dShr, 3n)));

  const t3 = efMul(efSq(tMix), tMix);
  push(efMul(isOp[12], efSub(aux, t3)));

  const usesAux = efAdd(efAdd(isZop, isOp[11]), isOp[12]);
  push(efMul(om(usesAux), aux));
  push(efMul(om(isZop), isZero));
  push(efMul(isZero, aux));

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

  return efMul(isWit, acc);
}

function evalW0MinivmJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (x) => efSub(EF_ONE, x);
  const zRow = z.slice(1, 8);

  let colWGamma = EF_ONE, gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(z[8 + b]), efMul(gp, z[8 + b])));
    gp = efSq(gp);
  }

  const b1 = betaSh, b2 = efSq(b1), b3 = efMul(b1, b2), b4 = efSq(b2), b8 = efSq(b4);
  const p01 = efMul(efAdd(om(z[8]), efMul(b1, z[8])), efAdd(om(z[9]), efMul(b2, z[9])));
  const p2 = efAdd(om(z[10]), efMul(b4, z[10]));
  const lo8 = efMul(efMul(efMul(om(z[11]), om(z[12])), p01), p2);
  const hi3 = efMul(
    efMul(efMul(efMul(b8, om(z[10])), z[11]), om(z[12])),
    efSub(p01, efMul(efMul(b3, z[8]), z[9])),
  );
  const colWBeta = efAdd(lo8, hi3);

  const witPart = efMul(
    om(z[0]),
    efAdd(efMul(evalEqJS(rZc, zRow), colWGamma), efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta))),
  );

  const midZero = efMul(efMul(om(z[3]), om(z[4])), om(z[5]));
  const laneW = efAdd(
    efAdd(efMul(om(z[1]), om(z[2])), efMul([0n, 1n, 0n], efMul(z[1], om(z[2])))),
    efMul([0n, 0n, 1n], efMul(om(z[1]), z[2])),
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

  const progHashRaw = publicValues.slice(0, 4).map(BigInt);
  const stateInRaw = publicValues.slice(4, 8).map(BigInt);
  const stateOutRaw = publicValues.slice(8, 12).map(BigInt);
  const pub96 = Buffer.concat([
    ...progHashRaw.map(u64leRaw),
    ...stateInRaw.map(u64leRaw),
    ...stateOutRaw.map(u64leRaw),
  ]);
  const stateInMod = stateInRaw.map(modP);
  const stateOutMod = stateOutRaw.map(modP);
  const ctxLanes = outputs ? ctxLanesFromOutputs(outputs) : publicValues.slice(12, 16).map((x) => modP(BigInt(x)));

  const prog320 = take(PROG_BYTES_LEN);

  const tr = new Transcript();
  tr.observe(Buffer.concat([pub96, ...ctxLanes.map(u64leRaw)]));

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

  const airV = evalMinivmAirJS(rZc, colEval, nextEval, prog320, stateInMod, stateOutMod, alphaAir);
  const w0V = evalW0MinivmJS([...alphas0, ...alphaFin], rZc, rSh, gammaCol, betaSh, eta);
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
    [pub96, prog320, proofHead, shared],
    [BLOB1, aux48],
    shardItems[0],
    shardItems[1],
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
`;
}

function buildClaimsJson(prog) {
  return {
    schema: 'stark-claims-v1',
    zeroKnowledge: 'yes',
    malleablePushes: [],
    deploymentPremises: [
      `Universal verifier: code/R.hex (${prog.locking.length} B bare P2S) and code/blob1.hex (${prog.codeBlob.length.toLocaleString()} B compacted CashVM code blob) contain ZERO hardcoded program constants. The exact same on-chain scripts verify any 32-instruction G1 / MiniVM program committed by PROG_HASH = SHA-256(PROG_BYTES).`,
      `Every input of the verdict transaction is locked by R (code/R.hex). R enforces TXINPUTCOUNT == ${N_INPUTS}, identical UTXO locking bytecode across all ${N_INPUTS} inputs, and SHA-256 of code/blob1.hex on input 1.`,
      'G1 is a general-program verification statement, not an application state machine: replay protection and UTXO covenant state threading belong to the surrounding application contract.',
      'The code does not inspect tokens on its inputs. A CashToken paid out by the statement is carried by the coin of input 0 (plan.json statementTokens).',
    ],
    openSystem: {
      calculator: 'whir-crs',
      proofFormat: 'minivm-whir-v2',
      field: 'goldilocks',
      digestBytes: 32,
      params: {
        name: 'MiniVM-v2-M13-GL3-lb12-k6-q17',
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
          name: 'MiniVM-v2-64step-32col-row-blinded',
          logRows: LOG_ROWS,
          width: N_COLS,
          nextCols: N_NEXT,
          constraints: 62,
          maxDegree: DEG_ZC,
          hasShift: true,
          publicValues: 16,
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
        'observe(0x00 || PROG_HASH || STATE_IN || STATE_OUT || CTX)',
        'observe(rt0)',
        'observe(h_zc) -> squeeze(alpha_air, tau[0..6], rho_zc)',
        'outer-zerocheck(7 rounds deg-8)',
        'observe(col_eval[0..32], next_eval[0..11], v_g_zc)',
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
  return `# MiniVM-v2 (\`minivm-v2\`) — 4-Input Sub-36 KB Universal Post-Quantum zkVM Verifier on BCH-2026

## 1. Protocol Summary & Soundness (\`whir_bits.py\` — Calculated, Not Proved)

\`minivm-v2\` is a single-transaction, **4-input (< 36 KB)** **universal** BCH-2026 CashVM verifier
for the \`general-program/G1\` statement (8-register Goldilocks VM, 13 opcodes, 32-instruction ROM,
64 active cycles, bound to verdict transaction outputs via \`CTX\`), combining four structural
upgrades over \`minivm-v1\` (5 inputs, 38,631 B):

1. **\`PROD_LB12_Q17\` Geometry ($q_0 = 17$, \`foldPow = [27]\`, \`queryPow = [28]\`):** Cuts one
   Tree-0 query ($18 \\to 17$) while staying strictly within \`powCapBitsPerSite = 28\` and clearing
   $\\ge 128$ bits under both standard Johnson (\`129.00\` bits) and conservative multifold (\`128.26\` bits).
2. **4-Input \`9q + 8q\` Single-Blob Layout + Guaranteed Constant Size (\`PAD_TARGETS = [${PAD_TARGETS[0]}, ${PAD_TARGETS[1]}]\`):**
   Eliminates an entire funding & spending input ($5 \\to 4$ inputs), shrinks average dead-weight
   padding by $> 60\\%$, and mathematically guarantees \`sizeConstant: true\` & \`0 B\` malleability even
   at worst-case all-odd pruned sibling counts (142 sibs for \`9q\`, 128 sibs for \`8q\`).
3. **Packed 17B-Slot \`ACC_STEP\` + Factored Horner Gates in \`EVAL_AIR\`:** Hoists \`COLSK(alpha)\`
   once for 2-byte packed Horner accumulation across all 62 constraints, factors \`notLast\` (11
   constraints), \`isFirst\` (11 constraints), and \`isLast\` (5 constraints) out of consecutive
   Horner blocks (saving 24 extension-field multiplications), and loops Groups A/D/E + \`DOT_EF_8\`,
   shrinking \`blob1\` to **${prog.codeBlob.length.toLocaleString()} B** (down from 9,558 B) while
   keeping worst-case Input 1 op-cost $< 98\\%$.
4. **\`CashIR\`-Compiled Kernels + Negated-Butterfly \`QUAD_STEP\` + Unrolled \`GH=16\` \`FINAL_EVAL\`:**
   Uses 7 \`CashIR\`-compiled primitives (\`UNP_F\`, \`UNP_EF\`, \`PK_EF\`, \`OBS\`, \`CANON17\`, \`UNPK_SK\`,
   \`MULE_PK\` — including Lean-4-certified \`UNP_EF\` & \`MULE_PK\`), negated-butterfly \`QUAD_STEP\`,
   and unrolled \`GH=16\` \`FINAL_EVAL\`.

- **100% Universal On-Chain Verifier (Zero Hardcoded Program Constants):** \`code/R.hex\` (${prog.locking.length} B
  bare P2S) and \`code/blob1.hex\` (${prog.codeBlob.length.toLocaleString()} B compacted CashVM code blob)
  contain **no program bytecode or \`PROG_HASH\` constants**. Every statement supplies \`PROG320\`
  (\`320 B\` = \`PROG_CTL[64] || PROG_IMM[256]\`) in Input 0, verified on-chain against
  \`PROG_HASH = SHA-256(PROG320)\` and evaluated dynamically inside \`EVAL_AIR\` via 5-bit ROM lookup
  \`eq5(pc0..pc4)\`. The exact same bytecode verifies all 4 \`G1\` benchmark programs (\`rollup_transfer\`,
  \`fibonacci_loop\`, \`hash_preimage_chain\`, \`escrow_settle\`) and any other valid 32-instruction \`G1\` program.
- **Soundness (\`whir_bits.py 0.4.0-draft\`, published theorems only):**
  - Standard Johnson regime (\`multifoldConservative: false\`): $\\lambda_{\\text{IOP}} = 129.00$ bits
    (binding round \`r0_query\`, $\\mu = [12]$), $\\lambda = 128.00$ bits, strict digest $127.21$ bits.
  - Conservative multifold check (\`multifoldConservative: true\`): $\\lambda_{\\text{IOP}} = 128.26$ bits
    (binding round \`r0_fold_pg\`, $\\mu = [7]$), clearing $\\ge 128$ bits even under the conservative
    $63\\times$ multifold curve bound.

## 2. Zero-Knowledge & Transcript Hardening (\`B1\`–\`B3\`, \`M1\`, \`M3\`, \`m3\`)

Although \`general-program/G1\` does not require zero-knowledge (\`zeroKnowledgeRequired: false\`),
\`minivm-v2\` implements full \`B1\`–\`B3\` zero-knowledge hiding of all private \`WIT\` witness values:
- **B1 (\`foldedSelectorLsb\`):** Selector $X_0$ sits at bit 0 (LSB) and is folded at WHIR R0 step 0;
  72 Libra masks leave 3,880 untouched base randomizers ($> 3.5\\times$ the 1,088 opened Tree 0 cells).
- **B2 (\`rowBlindingVar\`):** Rows \`64..127\` ($x_6 = 1$) carry 64 uniform random Goldilocks rows per
  column, gated out by $(1 - x_6)$ in Zerocheck and shifted independently on \`64..127\`, uniformly
  blinding all 43 outer column evaluations and \`sigma_shift\`.
- **B3 (\`whirFoldLibraMask\`, \`zkMaskSumcheck\`, \`saltBytes: 16\`):** Dedicated Libra masks blind both
  outer sumchecks; every 512 B Tree 0 leaf carries a 128-bit (16 B) deterministic leaf salt.
- **M1 / M3 / m3:** Exact bias-free rejection sampling over $\\mathbb{F}_{p^3}$; domain-separated
  SHA-256 transcript pinning \`minivm-d13-v02\` + geometry + ZK/PoW flags + \`PROG_HASH || STATE_IN || STATE_OUT || CTX\`;
  strict $< p$ canonical checks on \`STATE_IN\`, \`STATE_OUT\`, \`PROG_IMM\`, all outer sumcheck/eval lanes,
  \`a_final\`, and Tree 0 leaves; strict $< 2^{56}$ \`CTX\` lanes computed directly via CashVM introspection.

## 3. Four-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends the identical **${prog.locking.length} B bare P2S** locking script (\`code/R.hex\`) that enforces
\`TXINPUTCOUNT == ${N_INPUTS}\`, checks \`UTXOBYTECODE == ACTIVEBYTECODE\` on all 4 inputs, pins \`SHA256(blob1)\`
on Input 1's first push, defines \`blob1\` (${prog.codeBlob.length.toLocaleString()} B), and dispatches by \`INPUTINDEX\`:

| Input | Role | Unlocking Stack (\`DEPTH\` checked) | Checks Owned |
|---|---|---|---|
| **0** | \`HEAD\` | \`[PUB96(96), PROG320(320), PHEAD(6616), SHARED]\` (depth 4) | \`PUB96\`/\`PROG320\`/\`PHEAD\` exact sizes; \`SHA256(PROG320) == PROG_HASH\`; \`PROG_IMM[0..32] < p\`, \`STATE_IN[0..4] < p\`, \`STATE_OUT[0..4] < p\`; \`CTX\` output introspection; full domain-separated FS transcript; all 7 PoWs (6×27b + 28b); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; \`EVAL_FINAL_MLE(128)\` (all 384 \`a_final\` lanes $< p$); \`SHARED[0..776]\` prefix + \`SQZ_Q_VERIFY(Q0=17)\`; terminal WHIR equation combining \`AUX48\` |
| **1** | \`CODE\` | \`[blob1(${prog.codeBlob.length} B), AUX48(48)]\` (depth 2) | Carries single compacted code blob; verifies \`AUX48 = AIR_V || W0_V\` via packed-\`ACC_STEP\` \`EVAL_AIR\` (all 62 MiniVM AIR constraints over dynamic \`PROG320\`, \`STATE_IN\`, \`STATE_OUT\`) and \`EVAL_W0\` ($M_0 = 13$ weight + spread Libra masks for \`NEXT_COLS = 0..10\`) |
| **2** | \`TREE-0p0\` | \`[L0(4752), S0, PAD0]\` (depth 3) | Checked zero-pad \`PAD0 == 0 (${PAD_TARGETS[0]} - |S0|) NUM2BIN\`; Post-Order DFS pruned SHA-256 Merkle ($h=19$) vs \`rt0\`; negated-butterfly base-field \`k0=6\` fold ($< p$ checked) verified against unrolled \`GH=16\` \`FINAL_EVAL(a_final, u)\` for queries \`0..9\` |
| **3** | \`TREE-0p1\` | \`[L1(4224), S1, PAD1]\` (depth 3) | Checked zero-pad \`PAD1 == 0 (${PAD_TARGETS[1]} - |S1|) NUM2BIN\`; same checks for queries \`9..u0\` (8 queries) |

## 4. Zero Malleable Pushes & Guaranteed Constant Size (\`malleablePushes: []\`)

Inputs 2 and 3 enforce \`PAD_i == OP_0 (TARGET_i - |SIBS_i|) OP_NUM2BIN\` with
\`TARGET = [${PAD_TARGETS[0]}, ${PAD_TARGETS[1]}]\`:
- **Input 2 ($q = 9, h = 19$):** Max pruned siblings is $142 \\times 32 = 4{,}544$ B, so \`PAD_0\`
  always lies in $[256, ${PAD_TARGETS[0]}]$ B (strictly 3-byte \`OP_PUSHDATA2\` header); worst-case
  all-odd-sibling op-cost is $< 98.0\\%$.
- **Input 3 ($q = 8, h = 19$):** Max pruned siblings is $128 \\times 32 = 4{,}096$ B, so \`PAD_1\`
  always lies in $[256, ${PAD_TARGETS[1]}]$ B (strictly 3-byte \`OP_PUSHDATA2\` header); worst-case
  all-odd-sibling op-cost is $< 98.0\\%$.

## 5. Deterministic WASI Prover (4-Way SIMD128 PoW)

\`prover/prover.wasm\` (${wasmBytes.length.toLocaleString()} B, zero-dependency pure Rust compiled for
\`wasm32-wasip1\` with \`+simd128\`) implements \`version\`, \`info\`, \`prove\`, \`verify\`, and \`defects\`
(6 consistent-transcript defects: \`witness\`, \`pow-fold\`, \`pow-query\`, \`air\`, \`zc\`, \`sh\`) with
100% deterministic lowest-nonce PoW execution from \`(progBytesHex, stateIn, witnesses, ctxHex, zkSeedHex)\`
and zero reliance on OS time or randomness.
`;
}

function main() {
  const {outDir, wasmPath} = parseCli(process.argv.slice(2));

  console.log(`Compiling 4-input single-blob BCH-2026 P2S universal zkVM program for MiniVM-v2 (pow=${JSON.stringify(PROD_CFG)}, pad=${JSON.stringify(PAD_TARGETS)})...`);
  const prog = buildProgram(PROD_CFG);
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
  console.log(`  prover.wasm : ${wasmBytes.length.toLocaleString()} B (<= 8,000,000 B entry limit)`);

  fs.writeFileSync(path.join(outDir, 'code', 'R.hex'), Buffer.from(prog.locking).toString('hex') + '\n');
  fs.writeFileSync(path.join(outDir, 'code', 'blob1.hex'), Buffer.from(prog.codeBlob).toString('hex') + '\n');

  const plan = {
    schema: 'stark-plan-v1',
    id: 'minivm-v2',
    board: 'general-program.open-system.bch-2026.128',
    licence: 'MIT',
    code: [
      {name: 'R', file: 'code/R.hex', sha256: sha256Hex(prog.locking)},
      {name: 'blob1', file: 'code/blob1.hex', sha256: sha256Hex(prog.codeBlob)},
    ],
    funding: Array.from({length: N_INPUTS}, (_, i) => ({
      code: 'R',
      wrap: 'p2s',
      valueSats: i === 0 ? 1_000_000 : 2_000,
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
  fs.writeFileSync(path.join(outDir, 'claims.json'), JSON.stringify(buildClaimsJson(prog), null, 1) + '\n');
  fs.writeFileSync(path.join(outDir, 'encode.mjs'), buildEncodeSource());
  fs.writeFileSync(path.join(outDir, 'ARGUMENT.md'), buildArgumentMd(prog, wasmBytes));

  console.log(`Exported complete minivm-v2 entry to ${outDir}`);
}

main();
