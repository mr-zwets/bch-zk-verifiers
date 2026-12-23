#!/usr/bin/env node
// Reproducible exporter for the `minivm-v3` universal open-system zkVM entry in `zk-verifier-bench`:
//   node bch-zk-verifiers/stark/minivm-v3/onchain/export-entry.mjs [--out <dir>] [--wasm <prebuilt.wasm>]
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram, PAD_TARGETS, N_INPUTS, Q0_SHARD0} from './tx.mjs';
import {
  M0, LB0, K0, Q0, M_FINAL, TREE0_H, SALT_BYTES, ZK_FLAGS,
  LOG_STEPS, LOG_ROWS, DEG_ZC, N_MAIN, N_DIG, N_COLS, N_NEXT, PROG_LEN, PROG_BYTES_LEN, POW7_22, SHR_WB,
  evalMinivmAirJS, evalN11JS, evalW0MinivmJS,
} from './lib/js_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_SRC = path.resolve(__dirname, '../prover/src/main.rs');
const DEFAULT_OUT = path.resolve(__dirname, '../../../../zk-verifier-bench/stark/submission/general-program.open-system.bch-2026.128/minivm-v3');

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
  return `// encode.mjs: pure witness encoder for minivm-v3 (universal 4-input single-blob BCH-2026 P2S zkVM verifier).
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
const N_MAIN = ${N_MAIN};
const N_DIG = ${N_DIG};
const N_COLS = ${N_COLS};
const POW7_22 = ${POW7_22}n;
const SHR_WB = ${SHR_WB}n;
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
  h.set(Buffer.from('minivm-d13-v03'), 0);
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

${evalMinivmAirJS}

${evalN11JS}

${evalW0MinivmJS}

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
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEFMod(outEvals, 24 * i));
  const colEval = Array.from({length: N_COLS}, (_, i) => readEFMod(outEvals, 24 * (N_NEXT + 1 + i)));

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
      proofFormat: 'minivm-whir-v3',
      field: 'goldilocks',
      digestBytes: 32,
      params: {
        name: 'MiniVM-v3-M13-GL3-lb12-k6-q17',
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
          name: 'MiniVM-v3-64step-54col-row-blinded',
          logRows: LOG_ROWS,
          width: N_COLS,
          nextCols: N_NEXT,
          constraints: 84, // 62 in EVAL_AIR + 22 digit checks in HEAD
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
        'observe(next_eval[0..11], v_g_zc, col_eval[0..54])',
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
  const n = (x) => x.toLocaleString('en-US');
  return `# minivm-v3

One transaction, ${N_INPUTS} inputs, one fixed script for every 32-instruction \`G1\` program. Unreviewed prototype.

\`minivm-v3\` replaces \`minivm-v2\`. In v2 the \`SHR2\` constraints fix \`src - 4*res\` to \`{0,1,2,3}\` modulo
\`p\` only, so \`res\` has no owner for its range: \`SPEC.md\` section 3 asks for \`res = floor(src / 4)\`, and v2
enforces that only for programs that bound the value in another way. v3 enforces it on every \`SHR2\` row of
every program. v3 also checks every control word of the program on chain, which v2 did not. The program
format, the public values and the statement are unchanged. Section 5 lists all changes from v2.

## 1. The SHR2 constraints

\`p = 2^64 - 2^32 + 1\`, \`Q = (p - 1) / 4 = 4611686017353646080\`, \`d = src - 4*res\`. Each row has ${N_DIG} new
digit columns \`x_0 .. x_${N_DIG - 1}\`; the \`is_zero\` bit \`b\` is reused on \`SHR2\` rows.

| Constraint | What it fixes |
|---|---|
| \`x_i (x_i^2 - 1)(x_i^2 - 4)(x_i^2 - 9) = 0\`, every active row | \`x_i\` is in \`{-3 .. 3}\` |
| \`b (b - 1) = 0\` (already in v2) | \`b\` is a bit |
| \`SHR2\`: \`6 aux + (d - 1)(d - 2)(d - 3) = 0\` and \`aux d = 0\` | \`d = 0\` with \`aux = 1\`, or \`d\` in \`{1, 2, 3}\` with \`aux = 0\` |
| \`SHR2\`: \`res = sum 7^i (x_i + 3) + b (W + aux)\` | \`res\` is in \`0 .. Q - 1\`, or in \`0 .. Q\` when \`d = 0\` |

\`W = Q - 7^${N_DIG} = ${SHR_WB}\`, so the largest value of the right side is \`Q - 1 + aux\` and nothing wraps modulo \`p\`.
Hence \`4*res + d <= p - 1\` as an integer and \`res = floor(src / 4)\`. The value \`res = Q\` is needed: it is
the correct quotient of \`src = p - 1\`, which a bound \`res < Q\` on its own would make unprovable.

The \`is_zero\` rule is now \`(1 - op7 - op8 - op11) * b = 0\`. The v2 rule \`is_zero * aux = 0\` is dropped: it
only fixed the value of \`aux\` on \`EQZ\`/\`JNZ\` rows with a zero source, where nothing reads \`aux\`.

The Lean file \`formal/air/Air/MiniVmG1V3.lean\` states these constraints over the base field and proves that a
trace that satisfies them on all 64 rows is a \`G1\` run with exact floor division, for every valid program. That
file is a hand-written mirror of the constraints. It is **not** a proof about the bytes in \`code/blob1.hex\`,
and the bytecode gate in \`formal/gate\` does not cover this entry.

### The program check

\`SPEC.md\` section 3 allows only control words below 1024 with an opcode (low 4 bits) of at most 12. The
constraints see only the slots that execute, so input 0 checks all 32 words, before anything else uses them.
With \`E = sum 2^(16 i)\` for \`i = 0 .. 31\`, a product \`c E\` holds \`c\` in every word, and the check is

    t = ctl & (0xfc0f E)        (t + 3 E) & (0xfc10 E) = 0

This is the rule word by word:

- A word of \`t\` is at most \`0xfc0f\`, and \`0xfc0f + 3 < 2^16\`, so the addition has no carry between words.
- In one word, bits 4 to 9 of \`t\` are 0 and the low 4 bits are the opcode \`o\`. \`o + 3 <= 18\`, so the addition
  changes only bits 0 to 4: bit 4 becomes 1 exactly when \`o >= 13\`, and bits 10 to 15 stay those of the word.
- The mask \`0xfc10\` keeps bit 4 and bits 10 to 15. They are all 0 exactly when \`o <= 12\` and the word is below 1024.

The script appends a zero byte to the 64 bytes, so bit 15 of the last word is not read as the sign of the
number. The immediates are checked \`< p\` one by one.

The Lean theorems assume a valid program (\`G1ProgValid\`: opcode at most 12, both register numbers below 8).
This check discharges that premise: a word below 1024 is \`op + 16 dst + 128 src\` with \`dst, src < 8\`. The step
from the bytes to the Lean program is argued here, not proved in Lean.

## 2. Soundness and hiding

- Calculated with \`stark/calc/whir_bits.py\` from \`claims.json\` (54 opened columns, 84 constraints, degree
  ${DEG_ZC}); \`score.json\` holds the result. The WHIR geometry, proof of work and query count are those of v2.
- \`G1\` does not require zero knowledge. The prover keeps the hiding measures of v2: 64 random rows per column
  (digit columns included), Libra masks on both outer sumchecks, a folded selector and a 16-byte leaf salt. All
  cells that hold no witness value are random. The prover command \`hiding-check\` compares the rank of the
  revealed linear forms on the random cells with the rank on all cells; it is a numerical check on sample
  query sets, not a zero-knowledge proof.

## 3. Who checks what

All inputs are locked by \`code/R.hex\` (${prog.locking.length} B). R checks the input count, that all inputs have
the same locking script, and the SHA-256 of \`code/blob1.hex\` (${n(prog.codeBlob.length)} B) on input 1.

| Value | Checked in |
|---|---|
| program bytes | input 0: length 320, \`SHA256(PROG) = PROG_HASH\`, all 32 control words \`< 1024\` with opcode \`<= 12\`, all 32 immediates \`< p\` |
| state in, state out, output context | input 0: \`< p\`; context recomputed from the outputs |
| transcript, proof of work, both outer sumchecks, WHIR sumchecks, final polynomial | input 0 |
| all 66 evaluations: 11 next-row, \`v_g\`, 32 main columns, 22 digit columns | input 0: every lane \`< p\`, absorbed in the transcript, bound to the commitment by the \`gamma\` batch |
| challenges, query indices and root that inputs 1 to 3 read (\`SHARED\`) | input 0: compared with the transcript |
| 22 digit checks and the factor \`1 - r6\` | input 0, continuing the \`alpha\` Horner sum from \`AIR_V\` |
| \`AIR_V\` (first 62 constraints, without \`1 - r6\`) and \`W0_V\` | input 1 recomputes both and compares with its own push; input 0 reads that push |
| Merkle openings, folding, value of the final polynomial | inputs 2 and 3 (9 and 8 queries) |

There are no pushes with a free value. Inputs 2 and 3 fill the pruned Merkle paths with checked zero bytes to
${n(PAD_TARGETS[0])} and ${n(PAD_TARGETS[1])} bytes, above the worst case of ${n(142 * 32)} and ${n(128 * 32)} bytes, so the size does not depend on the proof.

## 4. Prover

\`prover/prover.wasm\` (${n(wasmBytes.length)} B, \`wasm32-wasip1\`) is deterministic: all randomness comes from
\`zkSeedHex\`. Besides the six defects of v2 it has \`digit-range\` (one digit set to 4) and \`shr2-link\` (one
digit of a \`SHR2\` row moved by one), both with a consistent transcript.

It refuses a program with an invalid control word or immediate, and its verifier rejects one.

## 5. All changes from minivm-v2

| Part | Change |
|---|---|
| constraints | the \`SHR2\` rules, the \`is_zero\` rule and the digit checks of section 1; 84 instead of 62 |
| program check | the control words, section 1; new in input 0 |
| committed vector, \`z0 = 0\` | the 32 main columns: row in \`z1..z6\`, column in \`z7..z11\`, \`z12 = 1\` for the random rows. In v2 the row used \`z1..z7\` and the column \`z8..z12\` |
| committed vector, \`z0 = 1\` | all random in v2. Now \`z1 = 0\` holds the digit columns (row bits 1 to 5 in \`z2..z6\`, row bit 0 in \`z7\`, column in \`z8..z12\`; columns 22 to 31 are random) and \`z1 = 1\` is random |
| Libra masks | at \`z0 = z1 = 1\`, \`z4 = z5 = 0\`, lane in \`z2, z3\`. In v2 at \`z0 = 1\`, \`z3 = z4 = z5 = 0\`, lane in \`z1, z2\` |
| order of the evaluations | next-row (11), \`v_g\`, main (32), digits (22). In v2: main, next-row, \`v_g\` |
| domain tag | \`minivm-d13-v03\` |
| \`EVAL_EQ\`, \`EVAL_SHIFT_T\` | same functions, rewritten with packed \`F_p^3\` arithmetic (three lanes in one number) |
| \`EVAL_W0\` | new weight for the new layout, also packed; the helper \`N11\` computes the 11-column sum for the shifted and the digit columns |
| zerocheck end check | input 0 now computes \`eq(tau, r) (1 - r6) acc + rho v_g\`, where \`acc\` continues the \`alpha\` sum from \`AIR_V\` over the 22 digit checks. In v2 the factor \`1 - r6\` was inside \`AIR_V\` |
| column batch | the range check of the 54 column evaluations leaves them packed for the \`gamma\` sum, so they are unpacked once |

Unchanged: the WHIR parameters, the Merkle, fold and final-polynomial code of inputs 2 and 3, and the sumcheck code.

Source: \`bch-zk-verifiers/stark/minivm-v3\`.
`;
}

function main() {
  const {outDir, wasmPath} = parseCli(process.argv.slice(2));

  console.log(`Compiling 4-input single-blob BCH-2026 P2S universal zkVM program for MiniVM-v3 (pow=${JSON.stringify(PROD_CFG)}, pad=${JSON.stringify(PAD_TARGETS)})...`);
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
    id: 'minivm-v3',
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

  console.log(`Exported complete minivm-v3 entry to ${outDir}`);
}

main();
