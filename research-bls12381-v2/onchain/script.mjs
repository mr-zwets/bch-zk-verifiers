// BLS12-381 SI-GLS v2 (compact, zero-duplication hybrid l/t, 100% sound) on bch-2026, 4 inputs:
//   - Unified 19-item STATE so SETUP, WORK, WSTART, DSTEP, BND, LOOP are 100% SHARED across ALL 4 roles
//     even in hybrid mode (in 't' mode, C0/C1 hold Y0/Y1 and L0/L1 are 0, untouched by AFFDBL_T/AFFADD_T!)
//   - Mode 'l': c-recursion affine B walk (96 B slope l, exact X*(2*nx+X) - 2*l*c == 0)
//   - Mode 't': s-form inverse-norm affine B walk (48 B t = 1/(2 N(Y)), exact 2*(Y0*s0 - Y1*s1) - 1 == 0)
//   - Optional Input-0 challenge broadcast BC (18 words: Scp, Scm, 16 GLS base evals) with R[k][i]+Rconst in K0
//   - Packed nibbles NB (64 B), compact ZR (64 B), looped ROLE3 terminal, OP_LSHIFTNUM/RSHIFTNUM, P2SH32 or Bare P2S
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {Asm, Kernel, OP, pushNum, pushData} from './asm.mjs';
import {p, r, ETA, GAMMA1, AX, NE, VKC} from './math.mjs';
import {
  TAG, NIN, ROLES, PLACE, MODES, USE_BC, USE_P2S, pushesOf, offsetOf, hdrLen,
  STMT, STMT_SIZE, ZR_SIZE, BC_SIZE, K0_VK_SIZE, NQ_MAX, N_MIN, K_IDS, K_HASH, isBoundary, isAdd, blobParts,
} from './protocol.mjs';

const ITERS = Number(process.env.SCHED_ITERS ?? 10000);
const sha256 = (b) => createHash('sha256').update(b).digest();

// ---------------- kernels ----------------
const kit = () => {
  const k = new Kernel();
  return {k, I: (n, s) => k.in(n, s), E: (n) => k.env(n), m: (x) => k.mod(x), mul: (a, b) => k.mul(a, b), add: (a, b) => k.add(a, b), sub: (a, b) => k.sub(a, b)};
};
const kar = (k, a0, a1, b0, b1) => {
  const u0 = k.mul(a0, b0), u1 = k.mul(a1, b1), u2 = k.mul(k.add(a0, a1), k.add(b0, b1));
  return [k.sub(u0, u1), k.sub(k.sub(u2, u0), u1)];
};

export function kAffDblCRec() {
  const {k, I, E, m, mul, add, sub} = kit();
  const [x0, x1, pc0, pc1, pl0, pl1, l0, l1] = ['X0', 'X1', 'C0', 'C1', 'L0', 'L1', 'l0', 'l1'].map((n) => I(n));
  const ls = add(l0, l1), xs = add(x0, x1);
  const a0 = add(pl0, l0), a1 = add(pl1, l1);
  const u0 = mul(a0, x0), u1 = mul(a1, x1), u2 = mul(add(a0, a1), xs);
  const c0 = m(sub(sub(u0, u1), pc0)), c1 = m(sub(sub(sub(u2, u0), u1), pc1));
  const nx0 = m(sub(mul(ls, sub(l0, l1)), k.small(x0, 2)));
  const nx1 = m(sub(k.small(mul(l0, l1), 2), k.small(x1, 2)));
  const b0 = add(k.small(nx0, 2), x0), b1 = add(k.small(nx1, 2), x1);
  const v0 = mul(b0, x0), v1 = mul(b1, x1), v2 = mul(add(b0, b1), xs);
  const w0 = mul(l0, c0), w1 = mul(l1, c1), w2 = mul(ls, add(c0, c1));
  const d0 = m(sub(sub(v0, v1), k.small(sub(w0, w1), 2)));
  const d1 = m(sub(sub(sub(v2, v0), v1), k.small(sub(sub(w2, w0), w1), 2)));
  const e = m(k.sum(c0, mul(E('t'), c1), k.neg(mul(E('xz2'), l0)), k.neg(mul(E('xz2t'), l1))));
  const Fp = I('Fp'), Fm = I('Fm');
  k.output(nx0, nx1, c0, c1, l0, l1, m(mul(mul(Fp, Fp), add(e, E('oP')))), m(mul(mul(Fm, Fm), sub(e, E('oP')))), d0, d1);
  return k;
}

export function kAffAddCRec() {
  const {k, I, E, m, mul, add, sub} = kit();
  const [x0, x1, pc0, pc1, pl0, pl1, l0, l1] = ['X0', 'X1', 'C0', 'C1', 'L0', 'L1', 'l0', 'l1'].map((n) => I(n));
  const [xq0, xq1, yq0, yq1] = ['xB0', 'xB1', 'yB0', 'yB1'].map(E);
  const ex0 = m(sub(xq0, x0)), ex1 = m(sub(xq1, x1));
  const ls = add(l0, l1);
  const a0 = add(pl0, l0), a1 = add(pl1, l1);
  const [u0, u1] = kar(k, a0, a1, x0, x1);
  const c0 = m(sub(u0, pc0)), c1 = m(sub(u1, pc1));
  const [w0, w1] = kar(k, l0, l1, xq0, xq1);
  const d0 = m(sub(sub(w0, yq0), c0)), d1 = m(sub(sub(w1, yq1), c1));
  const nx0 = m(sub(sub(mul(ls, sub(l0, l1)), x0), xq0));
  const nx1 = m(sub(sub(k.small(mul(l0, l1), 2), x1), xq1));
  const e = m(k.sum(c0, mul(E('t'), c1), k.neg(mul(E('xz2'), l0)), k.neg(mul(E('xz2t'), l1))));
  k.output(nx0, nx1, c0, c1, l0, l1, m(mul(mul(I('Fp'), add(e, E('oP'))), E('Scm'))), m(mul(mul(I('Fm'), sub(e, E('oP'))), E('Scp'))), d0, d1, ex0, ex1);
  return k;
}

export function kRecoverY() {
  const {k, I, E, m, sub} = kit();
  const [c0, c1, l0, l1] = ['C0', 'C1', 'L0', 'L1'].map((n) => I(n));
  const [x0, x1] = ['X0', 'X1'].map(E);
  const [u0, u1] = kar(k, l0, l1, x0, x1);
  k.output(m(sub(c0, u0)), m(sub(c1, u1)));
  return k;
}

// Note: in 't' mode, stack slots C0/C1 hold Y0/Y1 directly (and L0/L1 stay 0 so kRecoverY returns C - 0*X = Y automatically!)
export function kADblNS() {
  const {k, I, E, m, mul, add, sub} = kit();
  const [x0, x1, y0, y1, tv] = ['X0', 'X1', 'C0', 'C1', 'tv'].map((n) => I(n));
  const s0 = m(mul(y0, tv)), s1 = m(mul(k.neg(y1), tv));
  const chk = m(sub(k.small(sub(mul(y0, s0), mul(y1, s1)), 2), k.c(1n)));
  const A0 = m(k.small(mul(add(x0, x1), sub(x0, x1)), 3));
  const A1 = m(k.small(mul(x0, x1), 6));
  const [al0, al1] = kar(k, A0, A1, s0, s1);
  const l0 = m(al0), l1 = m(al1);
  const ls = add(l0, l1);
  const nx0 = m(sub(mul(ls, sub(l0, l1)), k.small(x0, 2)));
  const nx1 = m(sub(k.small(mul(l0, l1), 2), k.small(x1, 2)));
  const u0 = mul(l0, x0), u1 = mul(l1, x1), u2 = mul(ls, add(x0, x1));
  const c0 = sub(sub(u0, u1), y0), c1 = sub(sub(sub(u2, u0), u1), y1);
  const v0 = mul(l0, nx0), v1 = mul(l1, nx1), v2 = mul(ls, add(nx0, nx1));
  const ny0 = m(sub(c0, sub(v0, v1))), ny1 = m(sub(c1, sub(sub(v2, v0), v1)));
  const e = m(k.sum(c0, mul(E('t'), c1), k.neg(mul(E('xz2'), l0)), k.neg(mul(E('xz2t'), l1))));
  const Fp = I('Fp'), Fm = I('Fm');
  k.output(nx0, nx1, ny0, ny1, m(mul(mul(Fp, Fp), add(e, E('oP')))), m(mul(mul(Fm, Fm), sub(e, E('oP')))), chk);
  return k;
}

export function kAAddNS() {
  const {k, I, E, m, mul, add, sub} = kit();
  const [x0, x1, y0, y1, tv] = ['X0', 'X1', 'C0', 'C1', 'tv'].map((n) => I(n));
  const [xq0, xq1, yq0, yq1] = ['xB0', 'xB1', 'yB0', 'yB1'].map(E);
  const ex0 = sub(xq0, x0), ex1 = sub(xq1, x1);
  const ey0 = sub(yq0, y0), ey1 = sub(yq1, y1);
  const s0 = m(mul(ex0, tv)), s1 = m(mul(k.neg(ex1), tv));
  const chk = m(sub(sub(mul(ex0, s0), mul(ex1, s1)), k.c(1n)));
  const [al0, al1] = kar(k, ey0, ey1, s0, s1);
  const l0 = m(al0), l1 = m(al1);
  const ls = add(l0, l1);
  const nx0 = m(sub(sub(mul(ls, sub(l0, l1)), x0), xq0));
  const nx1 = m(sub(sub(k.small(mul(l0, l1), 2), x1), xq1));
  const u0 = mul(l0, x0), u1 = mul(l1, x1), u2 = mul(ls, add(x0, x1));
  const c0 = sub(sub(u0, u1), y0), c1 = sub(sub(sub(u2, u0), u1), y1);
  const v0 = mul(l0, nx0), v1 = mul(l1, nx1), v2 = mul(ls, add(nx0, nx1));
  const ny0 = m(sub(c0, sub(v0, v1))), ny1 = m(sub(c1, sub(sub(v2, v0), v1)));
  const e = m(k.sum(c0, mul(E('t'), c1), k.neg(mul(E('xz2'), l0)), k.neg(mul(E('xz2t'), l1))));
  k.output(nx0, nx1, ny0, ny1, m(mul(mul(I('Fp'), add(e, E('oP'))), E('Scm'))), m(mul(mul(I('Fm'), sub(e, E('oP'))), E('Scp'))), chk);
  return k;
}

export function kDStep() {
  const {k, I, E, m, mul, add, sub} = kit();
  const [x0, x1, c0, c1, l0, l1, n0, n1, s0, s1] = ['dx0', 'dx1', 'dc0', 'dc1', 'dl0', 'dl1', 'n0', 'n1', 's0', 's1'].map((n) => I(n));
  const [u0, u1] = kar(k, add(l0, n0), add(l1, n1), x0, x1);
  const nc0 = m(sub(u0, c0)), nc1 = m(sub(u1, c1));
  const e = m(k.sum(nc0, mul(E('t'), nc1), k.neg(mul(E('cz2'), n0)), k.neg(mul(E('cz2t'), n1))));
  const nx0 = m(sub(sub(mul(add(n0, n1), sub(n0, n1)), x0), s0));
  const nx1 = m(sub(sub(k.small(mul(n0, n1), 2), x1), s1));
  k.output(nx0, nx1, nc0, nc1, n0, n1, m(mul(I('Fp'), add(e, E('oC')))), m(mul(I('Fm'), sub(e, E('oC')))));
  return k;
}

function kEval() {
  const k = new Kernel(); const s = [0, 1, 2, 3, 4, 5].map((i) => k.in('in' + i)); const x = [6, 7, 8, 9, 10, 11].map((i) => k.in('in' + i));
  const ev = k.mod(k.sum(s[0], k.mul(s[2], x[1]), k.mul(s[4], x[3]), x[5]));
  const od = k.mod(k.sum(k.mul(s[1], x[0]), k.mul(s[3], x[2]), k.mul(s[5], x[4])));
  return k.output(k.add(ev, od), k.sub(ev, od));
}

function kTable(mult) {
  const k = new Kernel(); const v = [0, 1, 2, 3].map((i) => k.in('in' + i)); const T = [k.c(mult ? 1n : 0n)];
  for (let n = 1; n < 16; n++) { const lo = n & -n, b = Math.log2(lo); T[n] = n === lo ? v[b] : mult ? k.mod(k.mul(T[n ^ lo], v[b])) : k.add(T[n ^ lo], v[b]); }
  return k.output(...T.slice().reverse());
}

export const FLAGS = Array.from({length: NE}, (_, e) => (isAdd(e) ? 1 : 0) | (isBoundary(e) ? 2 : 0));
const ZP = ['z', 'z2', 'z3', 'z4', 'z5', 'z6'], EZP = ['ez', 'ez2', 'ez3', 'ez4', 'ez5', 'z6'];
const ZP_TOP = ['CL', 'rho', 'z', 'z2', 'z3', 'z4', 'z5', 'z6'];
const HOT = ['xd0', 'xd1', 'xB0', 'xB1', 'yB0', 'yB1', 'Scp', 'Scm', 'oC', 'cz2', 'cz2t', 'oP', 'xz2', 'xz2t', 't', 'p'];
const ALL_T = MODES.every((m) => m === 't');
const HAS_L = MODES.some((m) => m === 'l');
const HAS_T = MODES.some((m) => m === 't');
const HYBRID = HAS_L && HAS_T;
const STATE = ALL_T
  ? ['NB', 'SCH', 'SL', 'X0', 'X1', 'C0', 'C1', 'D', 'dx0', 'dx1', 'dc0', 'dc1', 'dl0', 'dl1', 'Fp', 'Fm', 'f']
  : ['NB', 'SCH', 'SL', 'X0', 'X1', 'C0', 'C1', 'L0', 'L1', 'D', 'dx0', 'dx1', 'dc0', 'dc1', 'dl0', 'dl1', 'Fp', 'Fm', 'f'];
const BC_NAMES = ['Scp', 'Scm', 'p0_0', 'p0_1', 'p0_2', 'p0_3', 'm0_0', 'm0_1', 'm0_2', 'm0_3', 'p1_0', 'p1_1', 'p1_2', 'p1_3', 'm1_0', 'm1_1', 'm1_2', 'm1_3'];
const FRAME = [
  'CL', 'D', 'dx0', 'dx1', 'dc0', 'dc1', 'dl0', 'dl1',
  'z', 'rho', 'xA', 'yA', 'xB0', 'xB1', 'yB0', 'yB1', 'xC', 'yC',
  'sc0', 'sc1', 'sc2', 'sc3', 'sc4', 'sc5',
  ...(USE_BC ? BC_NAMES : []),
  'NB', 'Rp',
  ...(ALL_T ? ['X0', 'X1', 'C0', 'C1'] : ['X0', 'X1', 'C0', 'C1', 'L0', 'L1']),
  'ST', 'SL', 'SCH', 'f',
];

export function buildR({parts, hash}) {
  const rd = parts.flatMap(({carrier, off, len}, j) => [
    ...pushNum(carrier), OP.INPUTBYTECODE, ...pushNum(off), OP.SPLIT, OP.NIP,
    ...(USE_P2S ? [] : [...pushNum(len), OP.SPLIT, OP.DROP]),
    ...(j ? [OP.CAT] : []),
  ]);
  return Uint8Array.from([
    OP.TXINPUTCOUNT, OP.DUP, ...pushNum(NIN), OP.NUMEQUALVERIFY,
    OP.BEGIN, OP.SUB1, OP.DUP, OP.UTXOBYTECODE, OP.INPUTINDEX, OP.UTXOBYTECODE, OP.EQUALVERIFY, OP.DUP, OP.NOT, OP.UNTIL,
    ...rd, OP.DUP, OP.SHA256, ...pushData(hash), OP.EQUALVERIFY, OP.OVER, OP.DEFINE, OP.INVOKE,
  ]);
}

export function buildProgram() {
  let L0 = null, blobLen = 5800;
  const lensOf = (n) => [...PLACE.blobLens, n - PLACE.blobLens.reduce((a, b) => a + b, 0)];
  for (let attempt = 0; attempt < 20; attempt++) {
    let out;
    try { out = gen(L0, lensOf(blobLen)); } catch (e) { if (e.retryL0) { L0 = e.retryL0; continue; } throw e; }
    if (out.blob.length !== blobLen) { blobLen = out.blob.length; continue; }
    return out;
  }
  throw new Error('program layout did not converge');
}

function gen(L0guess, BLOB_LENS) {
  const ctx = {funcs: new Map(), nextId: 1 + NIN, defs: []};
  const info = {roles: [], marks: []};
  const U = (a, x) => a.pushBytes([0x00]).op(OP.CAT, 2, x + '#c').op(OP.BIN2NUM, 1, x);
  const top = new Asm([], ctx);

  // ---- compact local helpers ----
  top.defLocal('P', 0, 1, (s) => s.push(p, 'p'));
  top.defLocal('RSLICE', 3, 1, (s) => {
    s.roll('in0').op(OP.INPUTBYTECODE, 1, 'u').roll('in1').op(OP.SPLIT, 2, 'x', 'u').drop('x').roll('in2').op(OP.SPLIT, 2, 'out', 'x').drop('x');
  });
  top.defLocal('RD', 1, 2, (s) => {
    s.push(48).op(OP.SPLIT, 2, 'w', 'rest').roll('w'); U(s, 'v');
    s.pick('v').invoke('P', ['p']).op(OP.LESSTHAN, 2, 'ok').op(OP.VERIFY, 1).roll('rest');
  });
  for (const k of [2, 6]) top.defLocal('RD' + k, 1, k + 1, (s) => {
    for (let j = 0; j < k; j++) { s.push(48).op(OP.SPLIT, 2, 'w', 'rest').roll('w'); U(s, 'v' + j); s.roll('rest'); }
    s.pick('v0', 'm'); for (let j = 1; j < k; j++) s.pick('v' + j, 'x').op(OP.MAX, 2, 'm');
    s.invoke('P', ['p']).op(OP.LESSTHAN, 2, 'ok').op(OP.VERIFY, 1);
  });
  const rdk = (a, names, blob) => {
    for (let o = 0; o < names.length;) {
      const g = names.length - o >= 6 ? 6 : names.length - o >= 2 ? 2 : 1;
      a.invoke(g === 1 ? 'RD' : 'RD' + g, [...names.slice(o, o + g), blob]);
      o += g;
    }
  };
  if (USE_BC) {
    top.defLocal('RD6U', 1, 7, (s) => {
      for (let j = 0; j < 6; j++) { s.push(48).op(OP.SPLIT, 2, 'w', 'rest').roll('w').op(OP.BIN2NUM, 1, 'v' + j).roll('rest'); }
    });
    top.defLocal('C48CHK', 2, 1, (s) => {
      s.roll('in1').push(48).op(OP.SPLIT, 2, 'w', 'rest').roll('in0').invoke('C48', ['c']).roll('w').op(OP.EQUALVERIFY, 2);
    });
  }
  top.defLocal('EV', 12, 2, (s) => s.kernel(kEval(), ['vp', 'vm'], {iters: ITERS}));
  top.defLocal('TM', 4, 16, (s) => s.kernel(kTable(true), Array.from({length: 16}, (_, i) => 'T' + (15 - i)), {iters: ITERS}));
  top.defLocal('TA', 4, 16, (s) => s.kernel(kTable(false), Array.from({length: 16}, (_, i) => 'T' + (15 - i)), {iters: ITERS}));
  top.defLocal('G1C', 2, 0, (s) => {
    const k = new Kernel(); const x = k.in('in0'), y = k.in('in1');
    k.output(k.mod(k.sub(k.mul(y, y), k.add(k.mul(k.mul(x, x), x), k.c(4n)))));
    s.kernel(k, ['d'], {iters: 200}); s.op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1);
  });
  top.defLocal('C48', 1, 1, (s) => {
    s.rename('in0', 'x').invoke('P', ['p']).roll('x').pick('p').op(OP.MOD, 2, 'r');
    s.pick('r', 'rc').push(0).op(OP.LESSTHAN, 2, 'neg').ifElse((t) => { t.pick('p').op(OP.ADD, 2, 'r'); });
    s.drop('p').push(48).op(OP.NUM2BIN, 2, 'w');
  });
  top.defLocal('F2MUL', 5, 2, (s) => {
    s.rename('in0', 'a0').rename('in1', 'a1').rename('in2', 'b0').rename('in3', 'b1').rename('in4', 'p');
    const {k, I, m} = kit();
    const [u0, u1] = kar(k, I('a0'), I('a1'), I('b0'), I('b1'));
    k.output(m(u0), m(u1));
    s.kernel(k, ['c0', 'c1'], {iters: 400});
    s.drop('p');
  });
  // CVAL: [g0, g1, t, p] -> [(g0 + g1*t) mod p] (7 B)
  top.defLocal('CVAL', 4, 1, (s) => {
    s.roll('in1').roll('in2').op(OP.MUL, 2, 'gt').roll('in0').op(OP.ADD, 2, 's').roll('in3').op(OP.MOD, 2, 'c');
  });
  // ZMOD: [x, p] -> [] verifying x % p == 0 (4 B!)
  top.defLocal('ZMOD', 2, 0, (s) => {
    s.roll('in0').roll('in1').op(OP.MOD, 2, 'd').op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1);
  });
  // RD4K: [K, K_HASH] -> [D, dx0, dx1, dc0, dc1] (verifies SHA256(K) == K_HASH, unpacks 4 hash-pinned 48B coords < p < 2^381)
  top.defLocal('RD4K', 2, 5, (s) => {
    s.pick('in0', 'kc').op(OP.SHA256, 1, 'kh').roll('in1').op(OP.EQUALVERIFY, 2);
    s.roll('in0').push(192).op(OP.SPLIT, 2, 'ks', 'D').roll('ks');
    for (const n of ['dx0', 'dx1', 'dc0', 'dc1']) s.push(48).op(OP.SPLIT, 2, 'w', 'ks').roll('w').op(OP.BIN2NUM, 1, n).roll('ks');
    s.drop('ks');
  });
  // GSTEP: [g0, g1, g10, g11, t, p] -> [ng0, ng1, c] = (g * g1 mod p, (ng0 + ng1*t) mod p)
  top.defLocal('GSTEP', 6, 3, (s) => {
    ['g0', 'g1', 'g10', 'g11', 't', 'p'].forEach((n, i) => s.rename('in' + i, n));
    s.roll('g0').roll('g1').roll('g10').roll('g11').pick('p').invoke('F2MUL', ['ng0', 'ng1']);
    s.pick('ng0').pick('ng1').roll('t').roll('p').invoke('CVAL', ['c']);
  });
  // CLEAN: drops entire main stack cleanly and leaves TRUE (replaces repeated DROP10 calls in FINW + ROLE3)
  top.defLocal('CLEAN', 0, 0, (s) => {
    s.emit(
      OP.BEGIN, OP.DEPTH, ...pushNum(10), OP.GREATERTHAN, OP.IF,
      OP.TWODROP, OP.TWODROP, OP.TWODROP, OP.TWODROP, OP.TWODROP, 0,
      OP.ELSE, OP.TRUE, OP.ENDIF, OP.UNTIL,
      OP.BEGIN, OP.DEPTH, OP.IF, OP.DROP, 0, OP.ELSE, OP.TRUE, OP.ENDIF, OP.UNTIL, OP.TRUE,
    );
  });

  top.defLocal('READ0', 0, 17 + (USE_BC ? 18 : 0), (s) => {
    const oZR = offsetOf(0, 'ZR'), oG = offsetOf(0, 'G');
    const endOff = USE_BC ? offsetOf(0, 'BC') + BC_SIZE : oG + STMT_SIZE;
    s.push(0).push(oZR).push(endOff - oZR).invoke('RSLICE', ['u']);
    s.push(32).op(OP.SPLIT, 2, 'zw', 'u').roll('zw'); U(s, 'z');
    s.roll('u').push(32).op(OP.SPLIT, 2, 'rw', 'u').roll('rw'); U(s, 'rho');
    s.roll('u').push(oG - oZR - ZR_SIZE).op(OP.SPLIT, 2, 'x', 'u').drop('x');
    rdk(s, ['xA', 'yA', 'xB0', 'xB1', 'yB0', 'yB1', 'xC', 'yC'], 'u');
    s.push(64).op(OP.SPLIT, 2, 'x', 'u').drop('x').push(64).op(OP.SPLIT, 2, 'NB', 'u');
    rdk(s, ['sc0', 'sc1', 'sc2', 'sc3', 'sc4', 'sc5'], 'u');
    if (USE_BC) {
      const oBC = offsetOf(0, 'BC');
      s.push(oBC - (oG + STMT_SIZE)).op(OP.SPLIT, 2, 'x', 'u').drop('x');
      rdk(s, BC_NAMES, 'u');
    }
    s.op(OP.SIZE, 1, 'u', 'n').op(OP.NOT, 1, 'e').op(OP.VERIFY, 1).drop('u');
  });

  if (!USE_BC) {
    top.defLocal('TBL', 23, 32, (a, ins) => {
      const nm = [...['R0', 'R1'].flatMap((r) => [0, 1, 2, 3, 4, 5].map((j) => `${r}_${j}`)), ...ZP, ...EZP.slice(0, 5)];
      ins.forEach((x, i) => a.rename(x, nm[i]));
      for (const i of [0, 1, 2, 3]) {
        for (let j = 0; j < 6; j++) (i < 2 ? a.pick.bind(a) : a.roll.bind(a))(`R${i % 2}_${j}`);
        for (const n of i < 2 ? ZP : EZP) (i === 3 ? a.roll.bind(a) : a.pick.bind(a))(n);
        a.invoke('EV', [`vp${i}`, `vm${i}`]);
      }
      for (const n of ZP.slice(0, 5)) a.drop(n);
      a.arrange(['vp0', 'vm1', 'vp2', 'vm3']).invoke('TM', Array.from({length: 16}, (_, n) => `TP_${15 - n}`));
      a.arrange(['vm0', 'vp1', 'vm2', 'vp3']).invoke('TM', Array.from({length: 16}, (_, n) => `TM_${15 - n}`));
    });
  } else {
    top.defLocal('EV2K', 12, 9, (a, ins) => {
      const nm = ['vk', ...ZP, ...EZP.slice(0, 5)];
      ins.forEach((x, i) => a.rename(x, nm[i]));
      a.roll('vk').invoke('RD6U', ['R0_0', 'R0_1', 'R0_2', 'R0_3', 'R0_4', 'R0_5', 'vk']);
      a.roll('vk').invoke('RD6U', ['R1_0', 'R1_1', 'R1_2', 'R1_3', 'R1_4', 'R1_5', 'vk']);
      for (const i of [0, 1, 2, 3]) {
        for (let j = 0; j < 6; j++) (i < 2 ? a.pick.bind(a) : a.roll.bind(a))(`R${i % 2}_${j}`);
        for (const n of i < 2 ? ZP : EZP) (i === 3 ? a.roll.bind(a) : a.pick.bind(a))(n);
        a.invoke('EV', [`vp${i}`, `vm${i}`]);
      }
      for (const n of ZP.slice(0, 5)) a.drop(n);
      a.arrange(['vp0', 'vm1', 'vp2', 'vm3', 'vm0', 'vp1', 'vm2', 'vp3', 'vk']);
    });
  }

  const lookup = (s, tbl, idx, out) => {
    assert.equal(s.top(), idx); s.st.pop();
    const d0 = s.depth(`${tbl}_0`);
    for (let n = 1; n < 16; n++) assert.equal(s.depth(`${tbl}_${n}`), d0 + n, `table layout ${tbl}_${n}`);
    s.emit(...pushNum(d0), OP.ADD, OP.PICK);
    s.st.push(out);
  };

  // ---- ONE SHARED SETUP, WSTART, DSTEP, BND, LOOP, FINW, WORK ACROSS ALL 4 INPUTS! ----
  const winStep = HOT.length + STATE.length;
  const winBnd = ZP_TOP.length + winStep;
  const tHasAdd = ROLES.some((ro) => ro.mode === 't' && ro.events.some(isAdd));
  const lHasAdd = ROLES.some((ro) => ro.mode === 'l' && ro.events.some(isAdd));

  top.defTop('SETUP', FRAME.length, (a) => {
    a.invoke('P', ['p']);
    {
      const k = new Kernel(); const z = k.env('z'); const m = (x) => k.mod(x), mul = (x, y) => k.mul(x, y);
      const z2 = m(mul(z, z)), z3 = m(mul(z2, z)), z4 = m(mul(z2, z2)), z5 = m(mul(z4, z)), z6 = m(mul(z3, z3));
      if (USE_BC) {
        k.output(z2, z3, z4, z5, z6, k.sub(z6, k.c(1n)));
        a.kernel(k, ['z2', 'z3', 'z4', 'z5', 'z6', 't'], {iters: 1000});
      } else {
        const eta = k.c(ETA), eta2 = k.sub(eta, k.c(1n));
        k.output(z2, z3, z4, z5, z6, k.sub(z6, k.c(1n)), m(mul(eta, z)), m(mul(eta2, z2)), k.neg(z3), k.neg(m(mul(eta, z4))), k.neg(m(mul(eta2, z5))));
        a.kernel(k, ['z2', 'z3', 'z4', 'z5', 'z6', 't', 'ez', 'ez2', 'ez3', 'ez4', 'ez5'], {iters: 1500});
      }
    }
    if (USE_BC) {
      for (const kk of [0, 1]) {
        a.arrange([`p${kk}_0`, `p${kk}_1`, `p${kk}_2`, `p${kk}_3`]).invoke('TM', Array.from({length: 16}, (_, n) => `TP${kk}_${15 - n}`));
        a.arrange([`m${kk}_0`, `m${kk}_1`, `m${kk}_2`, `m${kk}_3`]).invoke('TM', Array.from({length: 16}, (_, n) => `TM${kk}_${15 - n}`));
      }
    } else {
      for (let j = 0; j < 6; j++) a.pick('sc' + j); for (const n of ZP) a.pick(n); a.invoke('EV', ['Scp', 'Scm']);
      for (const kk of [0, 1]) {
        for (const i of [0, 1]) for (let j = 0; j < 6; j++) a.push(VKC.R[kk][i][j], `R${i}_${j}`);
        for (const n of [...ZP, ...EZP.slice(0, 5)]) a.pick(n);
        a.invoke('TBL', [...Array.from({length: 16}, (_, n) => `TP${kk}_${15 - n}`), ...Array.from({length: 16}, (_, n) => `TM${kk}_${15 - n}`)]);
      }
      for (const n of EZP.slice(0, 5)) a.drop(n);
    }
    {
      const k = new Kernel(); const m = (x) => k.mod(x), mul = (x, y) => k.mul(x, y);
      const t = k.env('t'), z2 = k.env('z2'), z3 = k.env('z3');
      const xz2 = m(mul(k.in('xA'), z2)), oP = m(mul(k.neg(k.in('yA')), z3)), cz2 = m(mul(k.in('xC'), z2));
      k.output(xz2, m(mul(xz2, t)), oP, cz2, m(mul(cz2, t)), m(mul(k.in('yC'), z3)));
      a.kernel(k, ['xz2', 'xz2t', 'oP', 'cz2', 'cz2t', 'oC'], {iters: 500});
    }
    a.push(VKC.deltaAff.x.c0, 'xd0').push(VKC.deltaAff.x.c1, 'xd1');
  });

  top.defBound('WSTART', (a) => {
    a.roll('dx0').roll('dx1').roll('NB');
    a.roll('ST').push(288).op(OP.SPLIT, 2, 'S', 'ST');
    a.roll('S'); rdk(a, ['s0', 's1', 's2', 's3', 's4', 's5'], 'S'); a.drop('S');
    for (const n of ZP) a.pick(n); a.invoke('EV', ['Fp', 'Fm']);
  });

  top.defTop('DSTEP', winStep + 2, (s) => {
    s.roll('D').push(96).op(OP.SPLIT, 2, 'lb', 'D').roll('lb').push(48).op(OP.SPLIT, 2, 'w0', 'w1');
    s.op(OP.BIN2NUM, 1, 'n1').roll('w0').op(OP.BIN2NUM, 1, 'n0');
    s.kernel(kDStep(), ['dx0', 'dx1', 'dc0', 'dc1', 'dl0', 'dl1', 'Fp', 'Fm'], {iters: ITERS});
  });

  const slopeL = (s) => { s.roll('SL').push(96).op(OP.SPLIT, 2, 'lw', 'SL').roll('lw'); rdk(s, ['l0', 'l1'], 'lw'); s.drop('lw'); };
  const slopeT = (s) => { s.roll('SL').invoke('RD', ['tv', 'SL']); };

  if (HAS_L) {
    top.defTop('AFFDBL_L', winStep, (t) => {
      slopeL(t);
      t.kernel(kAffDblCRec(), ['X0', 'X1', 'C0', 'C1', 'L0', 'L1', 'Fp', 'Fm', 'd0', 'd1'], {iters: ITERS});
      t.op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1).op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1);
    });
    if (lHasAdd) {
      // Compact AFFADD_L (called only 5 times!): uses F2MUL for c = (L+l)*X - C and w = l*xB (saves ~140 B!)
      top.defTop('AFFADD_L', winStep, (u) => {
        slopeL(u);
        // ex = (xB - X) mod p, check ex0 || ex1 != 0
        u.pick('xB0').pick('X0').op(OP.SUB, 2, 'ex0').pick('p').op(OP.MOD, 2, 'ex0');
        u.pick('xB1').pick('X1').op(OP.SUB, 2, 'ex1').pick('p').op(OP.MOD, 2, 'ex1');
        u.op(OP.BOOLOR, 2, 'nz').op(OP.VERIFY, 1);
        // c = ((L + l) * X - C) mod p via F2MUL
        u.roll('L0').pick('l0').op(OP.ADD, 2, 'a0').roll('L1').pick('l1').op(OP.ADD, 2, 'a1')
          .pick('X0').pick('X1').pick('p').invoke('F2MUL', ['u0', 'u1']);
        u.roll('u0').roll('C0').op(OP.SUB, 2, 'C0').pick('p').op(OP.MOD, 2, 'C0');
        u.roll('u1').roll('C1').op(OP.SUB, 2, 'C1').pick('p').op(OP.MOD, 2, 'C1');
        // d = (l * xB - yB - C) mod p == 0 via F2MUL
        u.pick('l0').pick('l1').pick('xB0').pick('xB1').pick('p').invoke('F2MUL', ['w0', 'w1']);
        u.roll('w0').pick('yB0').op(OP.SUB, 2, 'd0').pick('C0').op(OP.SUB, 2, 'd0').pick('p').invoke('ZMOD', []);
        u.roll('w1').pick('yB1').op(OP.SUB, 2, 'd1').pick('C1').op(OP.SUB, 2, 'd1').pick('p').invoke('ZMOD', []);
        // nx = l^2 - X - xB, e = C0 + t*C1 - xz2*l0 - xz2t*l1, Fp *= (e+oP)*Scm, Fm *= (e-oP)*Scp
        const {k, I, E, m, mul, add, sub} = kit();
        const [x0, x1, c0, c1, l0, l1] = ['X0', 'X1', 'C0', 'C1', 'l0', 'l1'].map((n) => I(n));
        const nx0 = m(sub(sub(mul(add(l0, l1), sub(l0, l1)), x0), E('xB0')));
        const nx1 = m(sub(sub(k.small(mul(l0, l1), 2), x1), E('xB1')));
        const e = m(k.sum(c0, mul(E('t'), c1), k.neg(mul(E('xz2'), l0)), k.neg(mul(E('xz2t'), l1))));
        k.output(nx0, nx1, c0, c1, l0, l1, m(mul(mul(I('Fp'), add(e, E('oP'))), E('Scm'))), m(mul(mul(I('Fm'), sub(e, E('oP'))), E('Scp'))));
        u.kernel(k, ['X0', 'X1', 'C0', 'C1', 'L0', 'L1', 'Fp', 'Fm'], {iters: 2000});
        u.pick('xd0', 's0').pick('xd1', 's1').invoke('DSTEP', undefined, {arrange: true});
      });
    }
  }
  if (HAS_T) {
    top.defTop('AFFDBL_T', winStep, (t) => {
      slopeT(t);
      t.kernel(kADblNS(), ['X0', 'X1', 'C0', 'C1', 'Fp', 'Fm', 'chk'], {iters: ITERS});
      t.op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1);
    });
    if (tHasAdd) {
      top.defTop('AFFADD_T', winStep, (u) => {
        slopeT(u);
        u.kernel(kAAddNS(), ['X0', 'X1', 'C0', 'C1', 'Fp', 'Fm', 'chk'], {iters: ITERS});
        u.op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1);
        u.pick('xd0', 's0').pick('xd1', 's1').invoke('DSTEP', undefined, {arrange: true});
      });
    }
  }

  top.defTop('BND', winBnd, (t) => {
    t.fromAlt('R').fromAlt('ST').push(288).op(OP.SPLIT, 2, 'S', 'ST').toAlt('ST');
    rdk(t, ['s0', 's1', 's2', 's3', 's4', 's5'], 'S');
    t.drop('S');
    const k = new Kernel(); const R = k.in('R'); const sv = [0, 1, 2, 3, 4, 5].map((j) => k.in('s' + j)); const zp = ZP.map((n) => k.env(n));
    const ev = k.mod(k.sum(sv[0], k.mul(sv[2], zp[1]), k.mul(sv[4], zp[3]), zp[5]));
    const od = k.mod(k.sum(k.mul(sv[1], zp[0]), k.mul(sv[3], zp[2]), k.mul(sv[5], zp[4])));
    const Sp = k.add(ev, od), Sm = k.sub(ev, od);
    k.output(Sp, Sm, k.mod(k.sub(k.add(k.mul(R, k.env('rho')), k.mul(k.in('Fp'), Sm)), k.mul(k.in('Fm'), Sp))));
    t.kernel(k, ['Fp', 'Fm', 'R'], {iters: 1500}); t.toAlt('R');
  });

  // ONE SHARED LOOP (including toLoop entry + ENDLOOP empty checks + kRecoverY exit!) for all 4 inputs!
  // Flag byte f = 16 | isAdd | (isBnd << 1) | (useT << 2)
  top.defBound('LOOP', (a) => {
    a.toAlt('ST').roll('Rp').rename('Rp', 'R').toAlt();
    const moved = new Set([...ZP_TOP, ...HOT, ...STATE]);
    a.arrangeAll(L0guess ?? [...a.st.filter((x) => !moved.has(x)), ...ZP_TOP, ...HOT, ...STATE]);
    const L0 = a.st.slice();
    a.loop((s) => {
      if (HYBRID) {
        s.pick('f').push(2).op(OP.RSHIFTNUM, 2, 'ft').push(2).op(OP.MOD, 2, 'ist')
          .ifElse((t) => t.invoke('AFFDBL_T', undefined, {arrange: true}), (t) => t.invoke('AFFDBL_L', undefined, {arrange: true}));
      } else {
        s.invoke(ALL_T ? 'AFFDBL_T' : 'AFFDBL_L');
      }
      s.pick('dx0', 's0').pick('dx1', 's1').invoke('DSTEP', undefined, {arrange: HYBRID});
      s.pick('f').push(2).op(OP.MOD, 2, 'odd').ifElse((t) => {
        if (HYBRID && tHasAdd && lHasAdd) {
          t.pick('f').push(2).op(OP.RSHIFTNUM, 2, 'ft').push(2).op(OP.MOD, 2, 'ist')
            .ifElse((u) => u.invoke('AFFADD_T', undefined, {arrange: true}), (u) => u.invoke('AFFADD_L', undefined, {arrange: true}));
        } else {
          t.invoke(tHasAdd ? 'AFFADD_T' : 'AFFADD_L', undefined, {arrange: HYBRID});
        }
      });
      s.roll('f').push(1).op(OP.RSHIFTNUM, 2, 'f2').push(2).op(OP.MOD, 2, 'bnd');
      s.roll('SCH').push(1).op(OP.SPLIT, 2, 'f', 'SCH').roll('f');
      s.roll('NB').push(1).op(OP.SPLIT, 2, 'nb', 'NB').roll('nb'); U(s, 'bv');
      s.pick('bv').push(16).op(OP.MOD, 2, 'i0').roll('bv').push(4).op(OP.RSHIFTNUM, 2, 'i1');
      for (const [F, T] of [['Fp', 'TP'], ['Fm', 'TM']]) {
        s.pick('i0', 'x'); lookup(s, T + '0', 'x', 'u');
        s.pick('i1', 'x'); lookup(s, T + '1', 'x', 'v');
        s.op(OP.MUL, 2, 'uv').roll(F).op(OP.MUL, 2, 'w').pick('p').op(OP.MOD, 2, F);
      }
      s.drop('i0').drop('i1');
      s.roll('bnd').ifElse((t) => t.invoke('BND', undefined, {arrange: HYBRID}));
      s.roll('SCH').emit(OP.SIZE); s.st.push('m'); s.op(OP.NOT, 1, 'last');
    }, {onExit: (nat) => { if (nat.join() !== L0.join()) throw {retryL0: nat}; }});
    a.fromAlt('R').fromAlt('ST');
    for (const n of ['ST', 'NB', 'SL', 'D']) a.roll(n).op(OP.SIZE, 1, n, 'n').op(OP.NOT, 1, 'e').op(OP.VERIFY, 1).drop(n);
    if (!ALL_T) a.kernel(kRecoverY(), ['Y0', 'Y1'], {iters: 800});
    else a.rename('C0', 'Y0').rename('C1', 'Y1');
  });

  const clean = (a) => {
    assert.equal(a.alt.length, 0, 'altstack not empty');
    a.invoke('CLEAN', []);
    a.st = ['ok'];
  };

  // ONE SHARED FINW (for Inputs 0, 1, 2!)
  top.defBound('FINW', (a) => {
    a.roll('R').invoke('C48', ['cw']);
    for (const n of ['X0', 'X1', 'Y0', 'Y1']) a.roll(n).invoke('C48', ['w']).op(OP.CAT, 2, 'cw');
    a.roll('CL').op(OP.EQUALVERIFY, 2);
    clean(a);
  });

  // ONE SHARED WORK (for Inputs 1, 2, 3!)
  top.defBound('WORK', (a) => {
    a.invoke('READ0', ['z', 'rho', 'xA', 'yA', 'xB0', 'xB1', 'yB0', 'yB1', 'xC', 'yC', 'NB', 'sc0', 'sc1', 'sc2', 'sc3', 'sc4', 'sc5', ...(USE_BC ? BC_NAMES : [])]);
    a.roll('NB').roll('pE0').op(OP.SPLIT, 2, 'x', 'NB').drop('x').roll('NB').roll('pNE').op(OP.SPLIT, 2, 'NB', 'x').drop('x');
    a.roll('pH').op(OP.INPUTBYTECODE, 1, 'u').roll('pOS').op(OP.SPLIT, 2, 'x', 'u').drop('x').push(288).op(OP.SPLIT, 2, 'S0', 'u')
      .roll('pOT').op(OP.SPLIT, 2, 'x', 'u').drop('x').push(240).op(OP.SPLIT, 2, 'Tt', 'x').drop('x');
    a.roll('Tt'); rdk(a, ['Rp', 'X0', 'X1', 'C0', 'C1'], 'Tt'); a.drop('Tt');
    if (!ALL_T) a.push(0, 'L0').push(0, 'L1');
    a.roll('G').roll('pNS').op(OP.SPLIT, 2, 'STo', 'SL');
    a.roll('S0').roll('STo').op(OP.CAT, 2, 'ST');
    a.arrangeAll(FRAME); assert.equal(a.alt.length, 0);
    a.invoke('SETUP');
    a.invoke('WSTART');
    a.invoke('LOOP');
  });

  // ---- role bodies ----
  const roleCode = [];
  const stats = {};
  for (const i of [1, 2, 3, 0]) {
    const ro = ROLES[i]; const ps = pushesOf(i); const tBit = ro.mode === 't' ? 4 : 0;
    const a = new Asm(ps.map((x) => x.name), ctx);
    let mark = 0; const sect = (name) => { stats[`${i}:${name}`] = a.code.length - mark; mark = a.code.length; a.mark(`r${i}:end:${name}`); };
    a.emit(OP.DEPTH, ...pushNum(ps.length), OP.NUMEQUALVERIFY);
    for (const x of ps) {
      if (x.name === 'WQ') continue;
      a.roll(x.name).emit(OP.SIZE); a.st.push('sz');
      a.push(x.size ?? BLOB_LENS[x.part]).op(OP.NUMEQUALVERIFY, 2);
    }
    for (const x of ps) if (x.name === 'PAD') a.roll('PAD').push(0).push(x.size).op(OP.NUM2BIN, 2, 'z').op(OP.EQUALVERIFY, 2);
    for (const x of ps) if (x.name === 'BLOB' || (x.role !== undefined && x.role !== i)) a.drop(x.name);

    PLACE.K[i].forEach(([h, len], j) => {
      const nm = `K${i}_${j}`;
      if (h === i) a.roll(nm);
      else a.push(h).push(offsetOf(h, nm)).push(len).invoke('RSLICE', [nm]);
      if (j > 0) a.op(OP.CAT, 2, `K${i}_${j}`);
      a.rename(`K${i}_${j}`, 'K');
    });
    if (i === 0) {
      a.pick('K', 'Kc').op(OP.SHA256, 1, 'kh').pushBytes(K_HASH[i]).op(OP.EQUALVERIFY, 2);
      if (USE_BC) a.roll('K').push(K0_VK_SIZE).op(OP.SPLIT, 2, 'VK0', 'D');
      else a.rename('K', 'D');
      a.push(0, 'dx0').push(0, 'dx1').push(VKC.deltaAff.y.c0, 'dc0').push(VKC.deltaAff.y.c1, 'dc1');
    } else {
      a.roll('K').pushBytes(K_HASH[i]).invoke('RD4K', ['D', 'dx0', 'dx1', 'dc0', 'dc1']);
    }
    a.push(0, 'dl0').push(0, 'dl1');
    sect('pin+K');

    if (i === 0) {
      head(a, U, lookup);
      a.push(0, 'Rp');
      a.pushBytes(Buffer.from([...FLAGS.slice(ro.e0 + 1, ro.e1 + 1).map((x) => x | 16 | tBit), 16]), 'SCH').push(FLAGS[ro.e0] | 16 | tBit, 'f');
      if (USE_BC) {
        a.invoke('P', ['p']);
        {
          const k = new Kernel(); const z = k.env('z'); const m = (x) => k.mod(x), mul = (x, y) => k.mul(x, y);
          const z2 = m(mul(z, z)), z3 = m(mul(z2, z)), z4 = m(mul(z2, z2)), z5 = m(mul(z4, z)), z6 = m(mul(z3, z3));
          const eta = k.c(ETA), eta2 = k.sub(eta, k.c(1n));
          k.output(z2, z3, z4, z5, z6, m(mul(eta, z)), m(mul(eta2, z2)), k.neg(z3), k.neg(m(mul(eta, z4))), k.neg(m(mul(eta2, z5))));
          a.kernel(k, ['z2', 'z3', 'z4', 'z5', 'z6', 'ez', 'ez2', 'ez3', 'ez4', 'ez5'], {iters: 1200});
        }
        for (let j = 0; j < 6; j++) a.pick('sc' + j); for (const n of ZP) a.pick(n); a.invoke('EV', ['Scp', 'Scm']);
        for (const kk of [0, 1]) {
          a.roll('VK0'); for (const n of [...ZP, ...EZP.slice(0, 5)]) a.pick(n);
          a.invoke('EV2K', [`p${kk}_0`, `p${kk}_1`, `p${kk}_2`, `p${kk}_3`, `m${kk}_0`, `m${kk}_1`, `m${kk}_2`, `m${kk}_3`, 'VK0']);
        }
        for (const n of ['z2', 'z3', 'z4', 'z5', 'z6', 'ez', 'ez2', 'ez3', 'ez4', 'ez5', 'p']) a.drop(n);
        for (const n of BC_NAMES) a.pick(n, 'bw').roll('BC').invoke('C48CHK', ['BC']);
        a.op(OP.SIZE, 1, 'BC', 'bcs').op(OP.NOT, 1, 'bcok').op(OP.VERIFY, 1).drop('BC');
        a.arrangeAll(['VK0', ...FRAME]);
      } else {
        a.arrangeAll(FRAME);
      }
      assert.equal(a.alt.length, 0);
      a.invoke('SETUP');
      a.drop('dx0').drop('dx1').pick('xd0', 'dx0').pick('xd1', 'dx1');
      sect('setup');
      if (USE_BC) {
        a.roll('VK0').invoke('RD6U', ['rc0', 'rc1', 'rc2', 'rc3', 'rc4', 'rc5', 'VK0']);
        a.op(OP.SIZE, 1, 'VK0', 'vks').op(OP.NOT, 1, 'vkok').op(OP.VERIFY, 1).drop('VK0');
      } else {
        for (let j = 0; j < 6; j++) a.push(VKC.Rconst[j]);
      }
      for (const n of ZP) a.pick(n); a.invoke('EV', ['rcp', 'rcm']);
      a.roll('NB').push(1).op(OP.SPLIT, 2, 'nb', 'NB').roll('nb'); U(a, 'bv');
      a.pick('bv').push(16).op(OP.MOD, 2, 'i0').roll('bv').push(4).op(OP.RSHIFTNUM, 2, 'i1');
      for (const [F, T, S, Rc] of [['Fp', 'TP', 'Scm', 'rcp'], ['Fm', 'TM', 'Scp', 'rcm']]) {
        a.pick('i0', 'x'); lookup(a, T + '0', 'x', 'u');
        a.pick('i1', 'x'); lookup(a, T + '1', 'x', 'v');
        a.op(OP.MUL, 2, 'uv').pick('p').op(OP.MOD, 2, 'uv').pick(S, 'sv').roll(Rc).op(OP.MUL, 2, 'sr').op(OP.MUL, 2, 'w').pick('p').op(OP.MOD, 2, F);
      }
      a.drop('i0').drop('i1');
      a.roll('ST').roll('Fp').roll('Fm');
      sect('start');
      a.invoke('LOOP', undefined, {arrange: true});
      sect('loop');
      a.invoke('FINW');
    } else {
      const h = i - 1, ph = ROLES[h];
      const oS = offsetOf(h, 'G') + (h === 0 ? STMT_SIZE : 0) + 288 * (ph.states.length - 1), oT = offsetOf(h, 'CL');
      assert.ok(oT > oS + 288);
      a.push(ro.e0 + 1, 'pE0').push(ro.e1 - ro.e0 + 1, 'pNE').push(h, 'pH').push(oS, 'pOS').push(oT - oS - 288, 'pOT').push(288 * ro.states.length, 'pNS');
      a.pushBytes(Buffer.from([...FLAGS.slice(ro.e0 + 1, ro.e1 + 1).map((x) => x | 16 | tBit), 16]), 'SCH').push(FLAGS[ro.e0] | 16 | tBit, 'f');
      a.arrangeAll(['CL', 'D', 'dx0', 'dx1', 'dc0', 'dc1', 'dl0', 'dl1', 'G', 'pE0', 'pNE', 'pH', 'pOS', 'pOT', 'pNS', 'SCH', 'f']);
      sect('params');
      a.invoke('WORK');
      sect('work');
      if (i < NIN - 1) a.invoke('FINW');
      else { terminal(a); clean(a); }
    }
    sect('fin');
    roleCode[i] = Uint8Array.from(a.code);
    info.marks.push(...a.marks.map((m) => ({...m, role: i})));
  }

  function head(a, U, lookup) {
    const ro = ROLES[0];
    let mark = a.code.length; const sect = (name) => { stats[`0:${name}`] = a.code.length - mark; mark = a.code.length; a.mark(`r0:end:${name}`); };
    a.roll('WQ').emit(OP.SIZE); a.st.push('qsz');
    a.pick('qsz').push(48).op(OP.MOD, 2, 'qm').op(OP.NOT, 1, 'qok').op(OP.VERIFY, 1);
    a.pick('qsz').push(48 * N_MIN).push(48 * NQ_MAX + 1).op(OP.WITHIN, 3, 'qin').op(OP.VERIFY, 1);
    a.push(48 * N_MIN).op(OP.NUMEQUAL, 2, 'qfloor');
    a.pick('WQ', 'WQs').push(48).op(OP.SPLIT, 2, 'q0', 'qr').drop('qr'); U(a, 'q0'); a.op(OP.ZERONOTEQUAL, 1, 'nz').op(OP.BOOLOR, 2, 'canon').op(OP.VERIFY, 1);
    for (let h = 1; h < NIN; h++) {
      const oG = offsetOf(h, 'G'), oC = offsetOf(h, 'CL'), gs = ROLES[h].regionSize;
      if (h === NIN - 1) {
        a.push(h).push(oG).push(oC + 48 - oG).invoke('RSLICE', ['u']);
        a.push(gs).op(OP.SPLIT, 2, 'g', 'u').push(oC - oG - gs).op(OP.SPLIT, 2, 'x', 'u').drop('x').rename('u', 'Rw');
      } else {
        a.push(h).push(oG).push(gs).invoke('RSLICE', ['g']);
      }
      a.roll('g').op(OP.SHA256, 1, 'H' + h);
    }
    a.pick('G', 'gc').op(OP.SHA256, 1, 'H0');
    a.pushBytes(TAG, 'tag'); for (let h = 0; h < NIN; h++) a.roll('H' + h).op(OP.CAT, 2, 'tag');
    a.op(OP.SHA256, 1, 'h0');
    a.pick('h0').pushBytes(Buffer.from('rho')).op(OP.CAT, 2, 'hr').op(OP.SHA256, 1, 'rhoRaw');
    a.roll('h0').pick('rhoRaw').op(OP.CAT, 2, 'hh').pick('WQ', 'WQc').op(OP.CAT, 2, 'hq').op(OP.SHA256, 1, 'zRaw');
    a.pick('zRaw', 'zr0').pick('rhoRaw', 'zr1').op(OP.CAT, 2, 'zr').roll('ZR').op(OP.EQUALVERIFY, 2);
    a.roll('zRaw'); U(a, 'z'); a.pick('z').op(OP.ZERONOTEQUAL, 1, 'znz').op(OP.VERIFY, 1);
    a.roll('rhoRaw'); U(a, 'rho');
    sect('transcript');
    a.roll('G').push(STMT_SIZE).op(OP.SPLIT, 2, 'u', 'Gr');
    a.roll('u'); rdk(a, ['xA', 'yA', 'xB0', 'xB1', 'yB0', 'yB1', 'xC', 'yC'], 'u');
    a.push(r, 'r');
    for (const n of ['n0', 'n1']) { a.roll('u').push(32).op(OP.SPLIT, 2, 'w', 'u').roll('w'); U(a, n); a.pick(n).pick('r').op(OP.LESSTHAN, 2, 'ok').op(OP.VERIFY, 1); }
    a.drop('r');
    a.roll('u').push(64).op(OP.SPLIT, 2, 'NB', 'u');
    a.roll('u'); rdk(a, ['sc0', 'sc1', 'sc2', 'sc3', 'sc4', 'sc5'], 'u');
    a.op(OP.SIZE, 1, 'u', 'n').op(OP.NOT, 1, 'e').op(OP.VERIFY, 1).drop('u');
    a.roll('Gr').push(288 * ro.states.length).op(OP.SPLIT, 2, 'ST', 'SL');
    a.pick('xA').pick('yA').invoke('G1C', []); a.pick('xC').pick('yC').invoke('G1C', []);
    // Compact twist check yB^2 == xB^3 + 4(1+u) using F2MUL (called once; saves ~70 B!)
    a.invoke('P', ['p']);
    a.pick('xB0').pick('xB1').pick('xB0').pick('xB1').pick('p').invoke('F2MUL', ['xx0', 'xx1']);
    a.roll('xx0').roll('xx1').pick('xB0').pick('xB1').pick('p').invoke('F2MUL', ['c0', 'c1']);
    a.pick('yB0').pick('yB1').pick('yB0').pick('yB1').pick('p').invoke('F2MUL', ['yy0', 'yy1']);
    a.roll('yy0').roll('c0').op(OP.SUB, 2, 'd').push(4).op(OP.SUB, 2, 'd').pick('p').invoke('ZMOD', []);
    a.roll('yy1').roll('c1').op(OP.SUB, 2, 'd').push(4).op(OP.SUB, 2, 'd').roll('p').invoke('ZMOD', []);
    sect('statement');
    a.push(1, 'T0').push(AX, 'T1').op(OP.DUP, 1, 'T1', 'T1c').op(OP.DUP, 1, 'T1c', 'T1d').op(OP.MUL, 2, 'T2').op(OP.DUP, 1, 'T2', 'T2c').pick('T1', 'T1e').op(OP.MUL, 2, 'T3')
      .invoke('TA', Array.from({length: 16}, (_, n) => `TB_${15 - n}`));
    a.pick('NB', 'Nb').push(0, 'acc0').push(0, 'acc1');
    a.loop((s) => {
      s.roll('Nb').push(1).op(OP.SPLIT, 2, 'b', 'Nb').roll('b'); U(s, 'bv');
      s.pick('bv').push(16).op(OP.MOD, 2, 'x0'); lookup(s, 'TB', 'x0', 'tb0');
      s.roll('acc0').push(1).op(OP.LSHIFTNUM, 2, 'a02').op(OP.ADD, 2, 'acc0');
      s.roll('bv').push(4).op(OP.RSHIFTNUM, 2, 'x1'); lookup(s, 'TB', 'x1', 'tb1');
      s.roll('acc1').push(1).op(OP.LSHIFTNUM, 2, 'a12').op(OP.ADD, 2, 'acc1');
      s.roll('Nb').emit(OP.SIZE); s.st.push('m'); s.op(OP.NOT, 1, 'done');
    });
    a.drop('Nb'); a.roll('acc0').roll('n0').op(OP.NUMEQUALVERIFY, 2); a.roll('acc1').roll('n1').op(OP.NUMEQUALVERIFY, 2);
    for (let k = 0; k < 8; k++) { a.emit(OP.TWODROP); a.st.length -= 2; }
    sect('binding');
    a.push(0).push(144).op(OP.NUM2BIN, 2, 'zeros').push(192).pick('WQ').op(OP.SIZE, 1, 'WQ_', 'qs').op(OP.NIP, 2, 'qs').push(192).op(OP.MOD, 2, 'qr').op(OP.SUB, 2, 'pad')
      .push(192).op(OP.MOD, 2, 'pad').op(OP.SPLIT, 2, 'zp', 'zr').drop('zr').roll('WQ').op(OP.CAT, 2, 'WQ');
    {
      const k = new Kernel(); const z = k.env('z'); const m = (x) => k.mod(x), mul = (x, y) => k.mul(x, y);
      const z2 = m(mul(z, z)), z4 = m(mul(z2, z2)), z6 = m(mul(z4, z2));
      k.output(z2, z4, z6, m(mul(z4, z4)), m(k.add(k.sub(mul(z6, z6), k.small(z6, 2)), k.c(2n))));
      a.kernel(k, ['hz2', 'hz4', 'hz6', 'hz8', 'Mz'], {iters: 100});
    }
    a.invoke('P', ['p']);
    a.push(0, 'acc');
    a.loop((s) => {
      s.roll('WQ').push(192).op(OP.SPLIT, 2, 'Q4', 'WQ').roll('Q4');
      rdk(s, ['q0', 'q1', 'q2', 'q3'], 'Q4');
      s.drop('Q4');
      const k = new Kernel(); const I = (n) => k.in(n), E = (n) => k.env(n);
      k.output(k.mod(k.sum(k.mul(I('acc'), E('hz8')), k.mul(I('q0'), E('hz6')), k.mul(I('q1'), E('hz4')), k.mul(I('q2'), E('hz2')), I('q3'))));
      s.kernel(k, ['acc'], {iters: 300});
      s.roll('WQ').emit(OP.SIZE); s.st.push('qs'); s.op(OP.NOT, 1, 'done');
    });
    a.drop('WQ');
    a.roll('Rw'); a.invoke('RD', ['Rt', 'e']); a.op(OP.SIZE, 1, 'e', 'n').op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1).drop('e');
    {
      const k = new Kernel(); const m = (x) => k.mod(x);
      k.output(m(k.sub(k.in('Rt'), k.mul(m(k.mul(k.env('z'), k.in('acc'))), k.in('Mz')))));
      a.kernel(k, ['fin'], {iters: 300});
    }
    a.op(OP.NOT, 1, 'ok').op(OP.VERIFY, 1);
    for (const n of ['hz2', 'hz4', 'hz6', 'hz8', 'p']) a.drop(n);
    sect('quotient+final');
    a.roll('NB').push(ro.e1 + 2).op(OP.SPLIT, 2, 'NB', 'x').drop('x');
    a.pick('xB0', 'X0').pick('xB1', 'X1').pick('yB0', 'C0').pick('yB1', 'C1');
    if (!ALL_T) a.push(0, 'L0').push(0, 'L1');
  }

  function terminal(a) {
    a.push(GAMMA1.c0, 'g10').push(GAMMA1.c1, 'g11');
    a.pick('g10').pick('g11').pick('t').pick('p').invoke('CVAL', ['c1']);
    a.pick('g10').pick('g11').pick('g10').pick('g11').pick('t').pick('p').invoke('GSTEP', ['g20', 'g21', 'c2']);
    a.pick('g20').pick('g21').pick('g10').pick('g11').pick('t').pick('p').invoke('GSTEP', ['g30', 'g31', 'c3']);
    a.pick('g30').pick('g31').pick('g10').pick('g11').pick('t').pick('p').invoke('GSTEP', ['g40', 'g41', 'c4']);
    a.roll('g40').roll('g41').roll('g10').roll('g11').pick('t').pick('p').invoke('GSTEP', ['g50', 'g51', 'c5']);
    a.drop('g50').drop('g51');
    a.roll('X0').roll('X1').roll('g20').roll('g21').pick('p').invoke('F2MUL', ['u0', 'u1']);
    a.roll('u0').roll('xB0').op(OP.SUB, 2, 'd').pick('p').invoke('ZMOD', []);
    a.roll('u1').roll('xB1').op(OP.ADD, 2, 'd').pick('p').invoke('ZMOD', []);
    a.roll('Y0').roll('Y1').roll('g30').roll('g31').pick('p').invoke('F2MUL', ['w0', 'w1']);
    a.roll('w0').roll('yB0').op(OP.ADD, 2, 'd').pick('p').invoke('ZMOD', []);
    a.roll('w1').roll('yB1').op(OP.SUB, 2, 'd').pick('p').invoke('ZMOD', []);
    a.roll('sc0').push(2).op(OP.ADD, 2, 'w0').pick('z6').push(1).op(OP.LSHIFTNUM, 2, 'z62').op(OP.SUB, 2, 'w0');
    for (let j = 1; j <= 5; j++) a.roll('sc' + j).roll('c' + j).op(OP.MUL, 2, 'mj').pick('p').op(OP.MOD, 2, 'w' + j);
    for (const n of ZP) a.pick(n);
    a.invoke('EV', ['Wp', 'Wm']);
    {
      const k = new Kernel(); const I = (n) => k.in(n), E = (n) => k.env(n), m = (x) => k.mod(x), mul = (x, y) => k.mul(x, y);
      k.output(m(k.sub(k.add(mul(I('R'), E('rho')), mul(I('Fp'), I('Wm'))), mul(I('Fm'), I('Wp')))));
      a.kernel(k, ['R'], {iters: 400});
    }
    a.roll('R').invoke('C48', ['cw']).roll('CL').op(OP.EQUALVERIFY, 2);
  }

  const defs = [...ctx.defs].sort((x, y) => x.id - y.id);
  const pro = [];
  for (const f of defs) pro.push(...pushData(f.code), ...pushNum(f.id), OP.DEFINE);
  for (let i = 0; i < NIN; i++) pro.push(...pushData(roleCode[i]), ...pushNum(1 + i), OP.DEFINE);
  const blob = Uint8Array.from([...pro, OP.INPUTINDEX, OP.ADD1, OP.INVOKE]);
  info.funcs = Object.fromEntries(defs.map((f) => [[...ctx.funcs].find(([, g]) => g === f)[0], f.code.length]));
  info.roles = roleCode.map((c) => c.length);
  info.sections = stats;
  info.prologue = pro.length;
  info.ctx = ctx;
  info.roleCode = roleCode;
  return {blob, info, L0: L0guess};
}

export function buildAll() {
  const prog = buildProgram();
  const blob = prog.blob; const pieces = blobParts(blob);
  const parts = PLACE.blob.map((carrier, j) => {
    let off = 0;
    for (const x of pushesOf(carrier)) {
      if (x.name === 'BLOB') { off += hdrLen(pieces[j].length); break; }
      off += hdrLen(x.size) + x.size;
    }
    return {carrier, off, len: pieces[j].length};
  });
  const R = buildR({parts, hash: sha256(blob)});
  return {...prog, R, parts};
}
