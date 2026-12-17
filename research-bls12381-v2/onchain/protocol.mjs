// BLS12-381 SI-GLS v2 on current BCH (bch-2026), 4 inputs:
//   - c-recursion affine B walk ('l' mode, 96 B slope) and/or s-form inverse-norm B walk ('t' mode, 48 B t) per role
//   - packed nibbles NB (64 B: N0[j] | (N1[j] << 4)), compact ZR (64 B: z32 || rho32)
//   - optional Input-0 challenge broadcast BC (18 words = 864 B: Scp, Scm, 16 GLS base evals)
//   - R[k][i] (1,152 B) + Rconst (288 B) moved out of BLOB into hash-pinned K0 -> single-carrier BLOB (R = 66 B)
//   - P2SH32 or Bare P2S locking (<= 201 B)
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {
  p, r, mod, F2, F12, f2, AXPOW, BITS, NE, ADD_EVENTS, LAMBDA, N6R, B_TWIST, GAMMA2, GAMMA3, ETA, conj2, VKC, VK_ENCODING,
  glsFactor, glsDigits, lineAffPoly, frob1Monic, fromPoly, monicRep, pmul, psub, pneg, peval, pdivM, isZero, M,
} from './math.mjs';

export const sha = (...parts) => createHash('sha256').update(Buffer.concat(parts)).digest();

// ---------------- schedule and chunks ----------------
export const TAG = sha(Buffer.from('SIGLS-BLS-V2/1'), VK_ENCODING); // 32 B domain-separated VK tag
assert.equal(TAG.length, 32);

export const LAYOUT = [1, 2, 1, 2, 1, ...Array.from({length: 28}, () => 2)];
assert.equal(LAYOUT.reduce((a, b) => a + b, 0), NE);
export const CHUNK_END = LAYOUT.map((_, k) => LAYOUT.slice(0, k + 1).reduce((a, b) => a + b, 0) - 1);
export const CHUNK_START = CHUNK_END.map((e, k) => e - LAYOUT[k] + 1);
export const BOUNDS = CHUNK_END.slice(0, -1);
export const NSTATES = BOUNDS.length, K_IDS = NSTATES + 1;
assert.equal(NSTATES, 32);
export const isBoundary = (e) => BOUNDS.includes(e);
export const isAdd = (e) => BITS[e] === 1;
export const W = 48;

// ---------------- degree bookkeeping ----------------
export const eventDeg = (e, bits) => 8 + 8 + (isAdd(e) ? 8 + 8 + 6 : 0) + 6 * bits;
export const chunkDegP = (k, bitsOf) => { let d = k === 0 ? 12 + 6 * bitsOf(-1) : 6; for (let e = CHUNK_START[k]; e <= CHUNK_END[k]; e++) d = 2 * d + eventDeg(e, bitsOf(e)); return d; };
const nqOfDegD = (dD) => { const odd = dD % 2 ? dD : dD - 1; return (odd - 12 + 1) / 2; };
export const degDBound = (k, bitsOf) => chunkDegP(k, bitsOf) + (k === K_IDS - 1 ? 11 : 6);
export const nqFor = (bitsOf) => Math.max(...Array.from({length: K_IDS}, (_, k) => nqOfDegD(degDBound(k, bitsOf))));
export const NQ_MAX = nqFor(() => 8);
export const N_MIN = nqFor(() => 0);
assert.equal(NQ_MAX, 116); assert.equal(N_MIN, 44);

// statement block (head, at start of region 0):
//   0..383:   8 coords (xA, yA, xB0, xB1, yB0, yB1, xC, yC), 48B LE each
//   384..415: n0 (32B LE, < r)
//   416..447: n1 (32B LE, < r)
//   448..511: NB (64B packed nibbles: NB[j] = N0[j] | (N1[j] << 4))
//   512..799: s^c (6 words, 288B)
export const STMT = {xA: 0, n0: 384, n1: 416, NB: 448, sc: 512};
export const STMT_SIZE = 800;
export const ZR_SIZE = 64;     // z (32B LE) || rho (32B LE)
export const BC_WORDS = 18;    // Scp, Scm, then for k=0,1: vp0, vm1, vp2, vm3, vm0, vp1, vm2, vp3
export const BC_SIZE = BC_WORDS * W; // 864 B
// ---------------- configuration (layout.json + env overrides) ----------------
export const NIN = 4;
export const LAYOUT_FILE = JSON.parse(readFileSync(new URL('./layout.json', import.meta.url), 'utf8'));
export const USE_BC = process.env.USE_BC !== undefined ? process.env.USE_BC === '1' : (LAYOUT_FILE.bc ?? false);
export const USE_P2S = process.env.USE_P2S !== undefined ? process.env.USE_P2S === '1' : (LAYOUT_FILE.p2s ?? false);
export const K0_VK_SIZE = USE_BC ? 5 * 6 * W : 0; // 1,440 B when BC enabled (R[0..1][0..1], Rconst), 0 when !USE_BC
export const MODES = (process.env.NATIVE_MODES ? process.env.NATIVE_MODES.split(',') : (LAYOUT_FILE.modes ?? ['l', 'l', 'l', 'l']));
assert.equal(MODES.length, NIN);
MODES.forEach((m) => assert.ok(m === 'l' || m === 't', 'mode must be l or t'));
export const CUTS = process.env.NATIVE_CUTS ? process.env.NATIVE_CUTS.split(',').map(Number) : LAYOUT_FILE.cuts;
assert.equal(CUTS.length, NIN + 1); assert.equal(CUTS[0], 0); assert.equal(CUTS[NIN], K_IDS);

export const ROLES = Array.from({length: NIN}, (_, i) => {
  const c0 = CUTS[i], c1 = CUTS[i + 1];
  const e0 = CHUNK_START[c0], e1 = CHUNK_END[c1 - 1];
  const events = Array.from({length: e1 - e0 + 1}, (_, k) => e0 + k);
  const states = [];
  for (let k = c0; k < c1; k++) if (k < NSTATES) states.push(k);
  const nslopes = events.reduce((s, e) => s + 1 + (isAdd(e) ? 1 : 0), 0);
  const dstep0 = Array.from({length: e0}, (_, e) => 1 + (isAdd(e) ? 1 : 0)).reduce((a, b) => a + b, 0);
  const mode = MODES[i];
  const bStepBytes = mode === 't' ? 48 : 96;
  return {
    i, c0, c1, e0, e1, events, states, nslopes, dstep0, mode, bStepBytes, last: i === NIN - 1,
    regionSize: (i === 0 ? STMT_SIZE : 0) + 288 * states.length + bStepBytes * nslopes,
    claimSize: i === NIN - 1 ? W : W + 4 * W,
    kSize: (i === 0 ? K0_VK_SIZE : 192) + 96 * nslopes,
  };
});

// ---------------- placement of movable bytes ----------------
export const PLACE = (() => {
  const dflt = {blob: [3], blobLens: [], K: ROLES.map((ro) => [[ro.i, ro.kSize]]), fill: [0, 0, 0, 0]};
  const pl = process.env.NATIVE_PLACE ? JSON.parse(process.env.NATIVE_PLACE)
    : (process.env.NATIVE_CUTS || process.env.NATIVE_MODES) ? dflt
    : structuredClone(LAYOUT_FILE.place);
  if (!pl.K) pl.K = dflt.K;
  pl.K = pl.K.map((pcs, i) => {
    const tot = pcs.reduce((s, [, l]) => s + l, 0);
    const fixed = pcs.map(([h, l]) => [h, l]);
    if (tot !== ROLES[i].kSize) {
      assert.ok(process.env.NATIVE_PLACE || process.env.NATIVE_CUTS || process.env.NATIVE_MODES, `layout.json: K${i} pieces sum to ${tot}, not ${ROLES[i].kSize}`);
      const lastLen = fixed.at(-1)[1] + ROLES[i].kSize - tot;
      assert.ok(lastLen >= 48, 'K piece');
      fixed.at(-1)[1] = lastLen;
    }
    return fixed;
  });
  if (!Array.isArray(pl.blob)) pl.blob = [pl.blob];
  pl.blobLens = pl.blobLens ?? [];
  assert.equal(pl.blobLens.length, pl.blob.length - 1);
  assert.equal(new Set(pl.blob).size, pl.blob.length);
  pl.blob.forEach((c) => assert.ok(c > 0 && c < NIN, 'a carrier is not input 0'));
  pl.K.forEach((pcs) => pcs.forEach(([h, l]) => assert.ok(h >= 0 && h < NIN && l >= 48)));
  return pl;
})();

export const hdrLen = (n) => (n < 76 ? 1 : n < 256 ? 2 : 3);

export const pushesOf = (h) => {
  const out = [];
  if (h === 0) out.push({name: 'ZR', size: ZR_SIZE});
  out.push({name: 'G', size: ROLES[h].regionSize});
  out.push({name: 'CL', size: ROLES[h].claimSize});
  if (h === 0 && USE_BC) out.push({name: 'BC', size: BC_SIZE});
  PLACE.K.forEach((pcs, i) => pcs.forEach(([host, len], j) => {
    if (host === h) out.push({name: `K${i}_${j}`, size: len, role: i, piece: j});
  }));
  if (PLACE.fill?.[h]) out.push({name: 'PAD', size: PLACE.fill[h]});
  if (h === 0) out.push({name: 'WQ', size: null});
  if (PLACE.blob.includes(h)) out.push({name: 'BLOB', size: null, part: PLACE.blob.indexOf(h)});
  return out;
};

export const offsetOf = (h, name) => {
  let o = 0;
  for (const ps of pushesOf(h)) {
    if (ps.name === name) return o + hdrLen(ps.size);
    assert.ok(ps.size !== null, 'offset after a variable push');
    o += hdrLen(ps.size) + ps.size;
  }
  throw new Error(`no push ${name} in input ${h}`);
};

export const fixedPrefixSize = (h) => pushesOf(h).filter((x) => x.size !== null).reduce((s, x) => s + hdrLen(x.size) + x.size, 0);

// ---------------- encodings ----------------
export const leN = (x, n) => { assert.ok(x >= 0n && x < 1n << BigInt(8 * n), 'leN range'); const b = Buffer.alloc(n); let v = x; for (let i = 0; i < n; i++) { b[i] = Number(v & 255n); v >>= 8n; } return b; };
export const W48 = (x) => leN(mod(x), 48);
export const rdle = (b, o = 0, n = 48) => { let v = 0n; for (let i = n - 1; i >= 0; i--) v = v * 256n + BigInt(b[o + i]); return v; };
export const toCh = (h) => rdle(h, 0, 32);
const three = f2(3n, 0n);

const minvModP = (a) => {
  let [x, y] = [mod(a), p], [s0, s1] = [1n, 0n];
  while (y) { const q = x / y; [x, y] = [y, x - q * y]; [s0, s1] = [s1, s0 - q * s1]; }
  assert.equal(x, 1n, 'non-invertible mod p');
  return mod(s0);
};

// ---------------- delta + K0 VK constant blocks ----------------
export const DELTA = (() => {
  const d = VKC.deltaAff; let x = d.x, c = d.y, l = F2.ZERO; const states = [];
  for (let e = 0, j = 0; e < NE; e++) for (const add of isAdd(e) ? [false, true] : [false]) {
    states[j] = {x, c, l}; const lj = VKC.lams[j]; const cj = F2.sub(F2.mul(F2.add(l, lj), x), c);
    x = F2.sub(F2.sub(F2.sqr(lj), x), add ? d.x : x); c = cj; l = lj; j++;
  }
  return {states};
})();

export const kBlock = (i) => {
  const ro = ROLES[i];
  const s = DELTA.states[ro.dstep0];
  const y = F2.sub(s.c, F2.mul(s.l, s.x));
  const head = i === 0
    ? (USE_BC ? [...VKC.R[0][0].slice(0, 6), ...VKC.R[0][1].slice(0, 6), ...VKC.R[1][0].slice(0, 6), ...VKC.R[1][1].slice(0, 6), ...VKC.Rconst.slice(0, 6)].map(W48) : [])
    : [s.x.c0, s.x.c1, y.c0, y.c1].map(W48);
  const b = Buffer.concat([...head, ...VKC.lams.slice(ro.dstep0, ro.dstep0 + ro.nslopes).flatMap((l) => [W48(l.c0), W48(l.c1)])]);
  assert.equal(b.length, ro.kSize);
  return b;
};
export const K_BLOCKS = ROLES.map((_, i) => kBlock(i));
export const K_HASH = K_BLOCKS.map((b) => sha(b));

// ---------------- schedule as polynomials ----------------
// bWit: per-step witness (either slope {c0,c1} for 'l' steps, or bigint t for 't' steps), or null (prover computes both)
export function factorSchedule(st, bWit = null) {
  const {xA, yA, xB, yB, xC, yC, N} = st;
  const xP = xA, yP = mod(-yA);
  const out = {events: [], slopes: [], invNorms: [], pts: [], ok: true};
  const fail = (why) => ({ok: false, why});
  const tbl = (k, n) => { let poly = [1n]; for (let i = 0; i < 4; i++) if ((n >> i) & 1) poly = pmul(poly, glsFactor(k, i)); return poly; };
  const gls = (j) => pmul(tbl(0, N[0][j]), tbl(1, N[1][j]));
  let dx = VKC.deltaAff.x, dc = VKC.deltaAff.y, dl = F2.ZERO, j = 0; const lam = VKC.lams;
  const dstep = (add) => {
    const cj = F2.sub(F2.mul(F2.add(dl, lam[j]), dx), dc);
    const line = lineAffPoly(xC, yC, lam[j], cj);
    const s = add ? VKC.deltaAff.x : dx;
    dx = F2.sub(F2.sub(F2.sqr(lam[j]), dx), s); dc = cj; dl = lam[j]; j++;
    return line;
  };
  let aff = {x: xB, y: yB}, si = 0;
  for (let e = 0; e < NE; e++) {
    const fs = [];
    {
      const ny2 = mod(2n * (aff.y.c0 * aff.y.c0 + aff.y.c1 * aff.y.c1));
      let l, tv;
      if (bWit === null) {
        if (ny2 === 0n) return fail('affine doubling y = 0');
        tv = minvModP(ny2);
        l = F2.div(F2.mul(three, F2.sqr(aff.x)), F2.add(aff.y, aff.y));
      } else {
        const wItem = bWit[si++];
        if (typeof wItem === 'bigint') {
          tv = wItem;
          if (mod(tv * ny2 - 1n) !== 0n) return fail('affine doubling inv-norm');
          const s0 = mod(aff.y.c0 * tv), s1 = mod(-aff.y.c1 * tv);
          l = F2.mul(F2.mul(three, F2.sqr(aff.x)), f2(s0, s1));
        } else {
          l = wItem;
          tv = ny2 === 0n ? 0n : minvModP(ny2);
          if (!F2.is0(F2.sub(F2.mul(F2.add(aff.y, aff.y), l), F2.mul(three, F2.sqr(aff.x))))) return fail('affine doubling slope');
        }
      }
      out.slopes.push(l); out.invNorms.push(tv);
      fs.push(lineAffPoly(xP, yP, l, F2.sub(F2.mul(l, aff.x), aff.y)));
      const x3 = F2.sub(F2.sqr(l), F2.add(aff.x, aff.x));
      aff = {x: x3, y: F2.sub(F2.mul(l, F2.sub(aff.x, x3)), aff.y)};
    }
    fs.push(dstep(false));
    if (isAdd(e)) {
      const ex = F2.sub(xB, aff.x);
      const nex = mod(ex.c0 * ex.c0 + ex.c1 * ex.c1);
      let l, tv;
      if (bWit === null) {
        if (F2.eql(aff.x, xB)) return fail('affine addition x = xB');
        tv = minvModP(nex);
        l = F2.div(F2.sub(yB, aff.y), ex);
      } else {
        const wItem = bWit[si++];
        if (typeof wItem === 'bigint') {
          tv = wItem;
          if (mod(tv * nex - 1n) !== 0n) return fail('affine addition inv-norm');
          const s0 = mod(ex.c0 * tv), s1 = mod(-ex.c1 * tv);
          l = F2.mul(F2.sub(yB, aff.y), f2(s0, s1));
        } else {
          if (F2.eql(aff.x, xB)) return fail('affine addition x = xB');
          l = wItem;
          tv = nex === 0n ? 0n : minvModP(nex);
          if (!F2.is0(F2.sub(F2.mul(l, ex), F2.sub(yB, aff.y)))) return fail('affine addition slope');
        }
      }
      out.slopes.push(l); out.invNorms.push(tv);
      fs.push(lineAffPoly(xP, yP, l, F2.sub(F2.mul(l, aff.x), aff.y)));
      const x3 = F2.sub(F2.sub(F2.sqr(l), aff.x), xB);
      aff = {x: x3, y: F2.sub(F2.mul(l, F2.sub(aff.x, x3)), aff.y)};
      fs.push(dstep(true));
    }
    fs.push(gls(e + 1));
    out.events.push({fs, c: isAdd(e)}); out.pts.push(aff);
  }
  assert.equal(j, lam.length);
  if (bWit !== null && si !== bWit.length) return fail('slope count');
  out.start = [VKC.Rconst, gls(0)];
  out.endpoint = F2.eql(F2.mul(aff.x, GAMMA2), conj2(xB)) && F2.eql(F2.mul(aff.y, GAMMA3), F2.neg(conj2(yB)));
  return out;
}
const popc = (n) => [0, 1, 2, 3].filter((i) => (n >> i) & 1).length;

// ---------------- broadcast values BC (18 canonical Fp words) ----------------
export function computeBC(Sc, z) {
  const zm = mod(-z), ez = mod(ETA * z), ezm = mod(-ez);
  const mono = (s) => [...s.slice(0, 6), 1n];
  const scP = mono(Sc);
  const Scp = peval(scP, z), Scm = peval(scP, zm);
  const words = [Scp, Scm];
  for (const k of [0, 1]) {
    const r0 = mono(VKC.R[k][0]), r1 = mono(VKC.R[k][1]);
    const vp0 = peval(r0, z), vm0 = peval(r0, zm);
    const vp1 = peval(r1, z), vm1 = peval(r1, zm);
    const vp2 = peval(r0, ez), vm2 = peval(r0, ezm);
    const vp3 = peval(r1, ez), vm3 = peval(r1, ezm);
    // Exact TM input order: TP_k = [vp0, vm1, vp2, vm3], TM_k = [vm0, vp1, vm2, vp3]
    words.push(vp0, vm1, vp2, vm3, vm0, vp1, vm2, vp3);
  }
  assert.equal(words.length, BC_WORDS);
  return {words, bytes: Buffer.concat(words.map(W48))};
}

// ---------------- prover ----------------
export function prove(fx, {digits = null, forge = false, slopeOverride = null} = {}) {
  const {inputs, proof} = fx; const A = proof.a, B = proof.b, C = proof.c;
  if (!forge) { A.assertValidity(); B.assertValidity(); C.assertValidity(); }
  assert.ok(!A.is0() && !B.is0() && !C.is0(), 'the encoding has no point at infinity');
  const ns = inputs.map(BigInt); if (!forge) ns.forEach((n) => assert.ok(n >= 0n && n < r));
  const dg = digits ?? ns.map((n) => glsDigits(n));
  dg.forEach((a, k) => {
    a.forEach((v) => assert.ok(v >= 0n && v < 1n << 64n, 'digit range'));
    if (!forge) assert.equal(a.reduce((s, v, i) => s + v * AXPOW[i], 0n), ns[k], 'digits bind n');
  });
  const N = dg.map((a) => Array.from({length: 64}, (_, j) => a.reduce((s, ai, i) => s | (Number((ai >> BigInt(63 - j)) & 1n) << i), 0)));
  const NB = Buffer.from(Array.from({length: 64}, (_, j) => N[0][j] | (N[1][j] << 4)));
  const Aa = A.toAffine(), Ba = B.toAffine(), Ca = C.toAffine();
  const st = {xA: Aa.x, yA: Aa.y, xB: Ba.x, yB: Ba.y, xC: Ca.x, yC: Ca.y, N};
  const sched = factorSchedule(st, slopeOverride);
  assert.ok(sched.ok, 'schedule: ' + sched.why);
  if (!forge) assert.ok(sched.endpoint, 'B endpoint');

  let fprime = F12.ONE; for (const f of sched.start) fprime = F12.mul(fprime, fromPoly(f));
  for (const ev of sched.events) { fprime = F12.sqr(fprime); for (const f of ev.fs) fprime = F12.mul(fprime, fromPoly(f)); }
  if (!forge) assert.ok(F12.eql(F12.finalExponentiate(fprime), F12.ONE), 'Groth16 equation fails');

  const minv = (a, m) => { let [x, y] = [mod(a, m), m], [s0, s1] = [1n, 0n]; while (y) { const q = x / y; [x, y] = [y, x - q * y]; [s0, s1] = [s1, s0 - q * s1]; } assert.equal(x, 1n); return mod(s0, m); };
  const u = F12.mul(F12.conjugate(fprime), F12.inv(fprime)), t = F12.pow(u, minv(LAMBDA, N6R)), c = F12.add(F12.ONE, F12.conjugate(t));
  const Sc = monicRep(c); const ScNeg = pneg(Sc);
  let start = pmul(pmul(ScNeg, sched.start[0]), sched.start[1]);
  const evPoly = (e) => { let f = [1n]; for (const x of sched.events[e].fs) f = pmul(f, x); return sched.events[e].c ? pmul(f, ScNeg) : f; };
  const Wp = frob1Monic(Sc.slice(0, 6));
  const states = [], ids = []; let e = 0;
  for (let k = 0; k < K_IDS; k++) {
    let P = start; for (; e <= CHUNK_END[k]; e++) P = pmul(pmul(P, P), evPoly(e));
    const last = k === K_IDS - 1; const S = last ? Wp : monicRep(fromPoly(P));
    const D = psub(pmul(P, pneg(S)), pmul(pneg(P), S)); const {q, r: rem} = pdivM(D);
    if (!forge) { assert.ok(isZero(rem), `identity ${k} not divisible by M`); assert.ok(q.every((x, i) => i % 2 === 1 || x === 0n), 'quotient not odd'); }
    ids.push({P, S, D, Q: q}); if (!last) { states.push(S); start = S; }
  }
  const stmt = Buffer.concat([
    ...[Aa.x, Aa.y, Ba.x.c0, Ba.x.c1, Ba.y.c0, Ba.y.c1, Ca.x, Ca.y].map(W48),
    ...ns.map((n) => leN(mod(n, 1n << 256n), 32)),
    NB,
    ...Sc.slice(0, 6).map(W48),
  ]);
  assert.equal(stmt.length, STMT_SIZE);

  let si = 0;
  const regions = ROLES.map((ro) => {
    const parts = ro.i === 0 ? [stmt] : [];
    for (const k of ro.states) parts.push(...states[k].slice(0, 6).map(W48));
    for (let n = 0; n < ro.nslopes; n++) {
      if (ro.mode === 't') parts.push(W48(sched.invNorms[si++]));
      else { const l = sched.slopes[si++]; parts.push(W48(l.c0), W48(l.c1)); }
    }
    const g = Buffer.concat(parts);
    if (!forge || slopeOverride === null) assert.equal(g.length, ro.regionSize);
    return g;
  });
  const w = {
    regions, ns, digits: dg, N, NB, Sc, states, c, stmt,
    slopes: sched.slopes, invNorms: sched.invNorms,
    debug: {sched, ids, forge, popBound: nqFor((ev) => [0, 1].reduce((s, k) => s + popc(N[k][ev + 1]), 0))},
  };
  return finishWitness(w, regions);
}

export function finishWitness(w0, regions) {
  const {ids, forge, popBound, sched} = w0.debug;
  const {h0, rhoRaw} = transcript(regions); const rho = toCh(rhoRaw);
  const Qagg = []; ids.forEach((id, k) => { const wgt = mod(rho ** BigInt(K_IDS - 1 - k)); id.Q.forEach((x, i) => { Qagg[i] = mod((Qagg[i] ?? 0n) + wgt * x); }); });
  const qOdd = Qagg.filter((_, i) => i % 2 === 1); while (qOdd.length > 1 && qOdd.at(-1) === 0n) qOdd.pop();
  const nqTrue = qOdd.length; while (qOdd.length < N_MIN) qOdd.push(0n);
  if (!forge) { assert.ok(nqTrue <= popBound, 'n_q within structural bound'); assert.ok(qOdd.length <= NQ_MAX); }
  const WQ = Buffer.concat(qOdd.slice().reverse().map(W48));
  const z = toCh(sha(h0, rhoRaw, WQ));
  const bc = computeBC(w0.Sc, z);
  const w = {...w0, regions, WQ, nq: qOdd.length, nqTrue, z, rho, h0, bc};
  w.claims = splitClaims(w, null, sched);
  return w;
}

export function transcript(regions) {
  const h0 = sha(TAG, ...regions.map((g) => sha(g)));
  const rhoRaw = sha(h0, Buffer.from('rho'));
  return {h0, rhoRaw};
}

export function splitClaims(w, st, sched) {
  const {z, rho} = w; const zm = mod(-z); const mono = (s) => [...s.slice(0, 6), 1n];
  const scP = mono(w.Sc); const ev2 = (f, F) => [mod(F[0] * peval(f, z)), mod(F[1] * peval(f, zm))];
  const Rs = [], Ts = [];
  for (const ro of ROLES) {
    let F;
    if (ro.i === 0) { F = [peval(pneg(scP), z), peval(pneg(scP), zm)]; for (const f of sched.start) F = ev2(f, F); }
    else { const S = mono(w.states[ro.c0 - 1]); F = [peval(S, z), peval(S, zm)]; }
    let R = ro.i === 0 ? 0n : Rs[ro.i - 1];
    for (const e of ro.events) {
      const ev = sched.events[e];
      F = [mod(F[0] * F[0]), mod(F[1] * F[1])]; for (const f of ev.fs) F = ev2(f, F); if (ev.c) F = ev2(pneg(scP), F);
      const k = BOUNDS.indexOf(e);
      if (k >= 0) { const S = mono(w.states[k]); const Sp = peval(S, z), Sm = peval(S, zm); R = mod(R * rho + F[0] * Sm - F[1] * Sp); F = [Sp, Sm]; }
    }
    if (ro.last) { const Wp = frob1Monic(w.Sc.slice(0, 6)); R = mod(R * rho + F[0] * peval(Wp, zm) - F[1] * peval(Wp, z)); }
    Rs.push(R); Ts.push(sched.pts[ro.e1]);
  }
  let acc = 0n; const z2 = mod(z * z); for (let i = 0; i < w.WQ.length; i += 48) acc = mod(acc * z2 + rdle(w.WQ, i));
  const fin = mod(Rs[NIN - 1] - z * acc * peval(M, z));
  return {
    R: Rs, T: Ts, final: fin,
    bytes: ROLES.map((ro, i) => Buffer.concat([W48(Rs[i]), ...(ro.last ? [] : [Ts[i].x.c0, Ts[i].x.c1, Ts[i].y.c0, Ts[i].y.c1].map(W48))])),
  };
}

export const blobParts = (blob) => {
  const out = []; let o = 0;
  PLACE.blob.forEach((h, j) => { const n = j < PLACE.blobLens.length ? PLACE.blobLens[j] : blob.length - o; out.push(blob.subarray(o, o + n)); o += n; });
  return out;
};

export function txPushes(w, blob) {
  const parts = blobParts(blob);
  const ZR = Buffer.concat([leN(w.z, 32), leN(w.rho, 32)]);
  return Array.from({length: NIN}, (_, h) => pushesOf(h).map((ps) => {
    if (ps.name === 'ZR') return ZR;
    if (ps.name === 'G') return w.regions[h];
    if (ps.name === 'CL') return w.claims.bytes[h];
    if (ps.name === 'BC') return w.bc.bytes;
    if (ps.name === 'WQ') return w.WQ;
    if (ps.name === 'BLOB') return Buffer.from(parts[ps.part]);
    if (ps.name === 'PAD') return Buffer.alloc(ps.size);
    const pcs = PLACE.K[ps.role]; const off = pcs.slice(0, ps.piece).reduce((s, [, l]) => s + l, 0);
    return K_BLOCKS[ps.role].subarray(off, off + ps.size);
  }));
}

export function verifyValues(w) {
  const fail = (why) => ({ok: false, why});
  const {WQ} = w; const g0 = w.regions[0];
  if (WQ.length % 48 || WQ.length < 48 * N_MIN || WQ.length > 48 * NQ_MAX) return fail('WQ size');
  const qw = Array.from({length: WQ.length / 48}, (_, i) => rdle(WQ, 48 * i));
  if (WQ.length > 48 * N_MIN && qw[0] === 0n) return fail('Q leading word zero');
  if (w.regions.some((g, i) => g.length !== ROLES[i].regionSize)) return fail('region size');
  const {h0, rhoRaw} = transcript(w.regions); const rho = toCh(rhoRaw), z = toCh(sha(h0, rhoRaw, WQ));
  if (z === 0n) return fail('z = 0');
  const word = (b, o) => { const v = rdle(b, o); return v < p ? v : null; };
  const st = Array.from({length: 8}, (_, i) => word(g0, 48 * i)); if (st.some((v) => v === null)) return fail('coordinate not canonical');
  const ns = [rdle(g0, STMT.n0, 32), rdle(g0, STMT.n1, 32)]; if (ns.some((v) => v >= r)) return fail('public input not canonical');
  const nb = [...g0.subarray(STMT.NB, STMT.NB + 64)];
  const nibs = [nb.map((b) => b & 15), nb.map((b) => b >> 4)];
  const sc = Array.from({length: 6}, (_, j) => word(g0, STMT.sc + 48 * j)); if (sc.some((v) => v === null)) return fail('s^c not canonical');
  const stts = [], bw = [];
  for (const ro of ROLES) {
    const g = w.regions[ro.i]; let o = ro.i === 0 ? STMT_SIZE : 0;
    for (const k of ro.states) { const s = Array.from({length: 6}, (_, j) => word(g, o + 48 * j)); if (s.some((v) => v === null)) return fail('state not canonical'); stts[k] = s; o += 288; }
    for (let n = 0; n < ro.nslopes; n++) {
      if (ro.mode === 't') { const tv = word(g, o); if (tv === null) return fail('t not canonical'); bw.push(tv); o += 48; }
      else { const a = word(g, o), b = word(g, o + 48); if (a === null || b === null) return fail('slope not canonical'); bw.push(f2(a, b)); o += 96; }
    }
  }
  if (qw.some((v) => v >= p)) return fail('Q word not canonical');
  const [xA, yA, xB0, xB1, yB0, yB1, xC, yC] = st; const xB = f2(xB0, xB1), yB = f2(yB0, yB1);
  if (mod(yA * yA - xA ** 3n - 4n) !== 0n || mod(yC * yC - xC ** 3n - 4n) !== 0n) return fail('G1 curve');
  if (!F2.eql(F2.sqr(yB), F2.add(F2.mul(F2.sqr(xB), xB), B_TWIST))) return fail('twist curve');
  const sched = factorSchedule({xA, yA, xB, yB, xC, yC, N: nibs}, bw);
  if (!sched.ok) return fail(sched.why);
  if (!sched.endpoint) return fail('B endpoint');
  for (const kk of [0, 1]) { let acc = 0n; for (let j = 0; j < 64; j++) { acc = 2n * acc; for (let i = 0; i < 4; i++) if ((nibs[kk][j] >> i) & 1) acc += AXPOW[i]; } if (acc !== ns[kk]) return fail('GLS binding ' + kk); }
  const cl = splitClaims({z, rho, Sc: sc, states: stts, WQ}, null, sched);
  return cl.final === 0n ? {ok: true, z, rho, claims: cl} : fail('final identity');
}
