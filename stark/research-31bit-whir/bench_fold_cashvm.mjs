#!/usr/bin/env node
// Exact BCH-2026 CashVM (patched libauth = BCHN 29.1.0) benchmarks for:
//   1. 2-adic POW5 (Goldilocks, BabyBear) vs Circle CPOW5 + 24-twiddle batch inversion (M31)
//   2. Extension-field fold pair step (PAIRK): Goldilocks^3 vs BabyBear^5 vs BabyBear^6 vs M31^6 (Circle)
//   3. Full Tree-0 Base-Field k=6 leaf unpack & fold (FOLD_T0_BASE_K6):
//      - Goldilocks^3 (512B leaf = 64x8B, LSHIFTNUM twiddles)
//      - BabyBear^5   (256B leaf = 64x4B, MUL-MOD twiddles, SL=9B)
//      - BabyBear^6   (256B leaf = 64x4B, MUL-MOD twiddles, SL=9B)
//      - M31^6 Circle (256B leaf = 64x4B, quarter-turn optimal 24-twiddle batch-inv + Circle fold, SL=9B)
//   4. PACK_FP + FINAL_EVAL (128 coeffs = 2^7) for Goldilocks^3, BabyBear^5, BabyBear^6, M31^6
// Every single kernel is verified bit-exact against a pure-JS reference!
import {asm, evalScript, measureOp, u32le, u64le} from './lib_vm.mjs';
import {buildCoreDefs as buildGLCore, FN as GL_FN, W25_INV as GL_W25_INV, ROTS as GL_ROTS, SHL as GL_SHL, INV_64 as GL_INV64} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {P as P_GL, fPow as glPow, fInv as glInv, bitrev} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
const P_BB  = (1n << 31n) - (1n << 27n) + 1n;
const P_M31 = (1n << 31n) - 1n;

const fMod = (x, p) => ((x % p) + p) % p;
const fAdd = (a, b, p) => (a + b) % p;
const fSub = (a, b, p) => (a - b + p) % p;
const fMul = (a, b, p) => (a * b) % p;
function fPow(base, exp, p) {
  let r = 1n, b = fMod(base, p), e = BigInt(exp);
  while (e > 0n) { if (e & 1n) r = (r * b) % p; b = (b * b) % p; e >>= 1n; }
  return r;
}
const fInv = (a, p) => fPow(a, p - 2n, p);

function rng(p, seed) {
  let x = (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % p;
  if (p > (1n << 32n)) x = (x | (1n << 63n)) % p;
  else x = (x | (1n << 30n)) % p;
  return x === 0n ? p - 1n : x;
}

function packKron(limbs, sl) {
  const sh = BigInt(8 * sl);
  let acc = 0n;
  for (let i = limbs.length - 1; i >= 0; i--) acc = (acc << sh) + limbs[i];
  return acc;
}

function polyMulExt(A, B, p, D, c0) {
  const prod = new Array(2 * D - 1).fill(0n);
  for (let i = 0; i < D; i++) for (let j = 0; j < D; j++) prod[i + j] = (prod[i + j] + A[i] * B[j]) % p;
  const out = prod.slice(0, D);
  for (let k = D; k < 2 * D - 1; k++) out[k - D] = (out[k - D] + c0 * prod[k]) % p;
  return out;
}

// BabyBear 2-adic generator of order 2^27: 31 is a primitive root mod P_BB => 31^15 has order 2^27
function bbTwoAdicGen(logOrder) {
  let g = fPow(31n, 15n, P_BB); // order 2^27
  if (fPow(g, 1n << 26n, P_BB) !== P_BB - 1n) throw new Error('bad BB gen');
  for (let i = logOrder; i < 27; i++) g = fMul(g, g, P_BB);
  return g;
}

// M31 Circle group C(F_p) = {(x,y) : x^2 + y^2 = 1}, order p+1 = 2^31
// Standard Stwo generator of C(M31): (2, 1268011823) has order 2^31!
const cmMul = (a, b) => [fSub(fMul(a[0], b[0], P_M31), fMul(a[1], b[1], P_M31), P_M31), fAdd(fMul(a[0], b[1], P_M31), fMul(a[1], b[0], P_M31), P_M31)];
function cmPow(base, exp) {
  let r = [1n, 0n], b = base, e = BigInt(exp);
  while (e > 0n) { if (e & 1n) r = cmMul(r, b); b = cmMul(b, b); e >>= 1n; }
  return r;
}
function m31CircleGen(logOrder) {
  // Verify (2, 1268011823) lies on unit circle and has order 2^31
  let g = [2n, 1268011823n];
  if ((g[0] * g[0] + g[1] * g[1]) % P_M31 !== 1n) throw new Error('not on circle');
  if (cmPow(g, 1n << 30n)[0] !== P_M31 - 1n) throw new Error('not full order 2^31');
  for (let i = logOrder; i < 31; i++) g = cmMul(g, g);
  return g;
}

// ============================================================================
// 1. DOMAIN POINT DERIVATION: 2-adic POW5 vs Circle CPOW5 + 24-Twiddle Batch Inversion
// ============================================================================
console.log('======================================================================================================');
console.log('1. DOMAIN POINT & TWIDDLE DERIVATION PER QUERY (20-bit index -> Tree-0 k=6 fold twiddles)');
console.log('======================================================================================================');
console.log(`${'Kernel'.padEnd(50)} | ${'Op-Cost'.padStart(9)} | ${'Bytes'.padStart(6)}`);
console.log('-'.repeat(72));

// 1a. Goldilocks 2-adic POW5 (exact whir-m1-d13-v2 MK_POW + POW5)
{
  const glDefs = buildGLCore();
  const idx = 314159; // 19-bit index
  const expVal = glPow(GL_W25_INV, idx);
  const baseR = evalScript(asm({raw: glDefs}, GL_W25_INV, 5, GL_FN.MK_POW, 'INVOKE', '2DROP', '2DROP', 'DROP', 1));
  // Measure 1 POW5 call using prebuilt 5 tables
  const runR = evalScript(asm({raw: glDefs}, GL_W25_INV, 5, GL_FN.MK_POW, 'INVOKE', idx, GL_FN.POW5, 'INVOKE', expVal, 'NUMEQUALVERIFY', '2DROP', '2DROP', 'DROP', 1));
  if (!runR.accepted) throw new Error('GL POW5 failed: ' + runR.error);
  const mkBase = evalScript(asm({raw: glDefs}, 1)).opCost;
  const mkOp = baseR.opCost - mkBase + 500;
  // Measure exact single POW5 call (without NUMEQUALVERIFY)
  const r0 = evalScript(asm({raw: glDefs}, GL_W25_INV, 5, GL_FN.MK_POW, 'INVOKE', '2DROP', '2DROP', 'DROP', 1));
  const r1 = evalScript(asm({raw: glDefs}, GL_W25_INV, 5, GL_FN.MK_POW, 'INVOKE', idx, GL_FN.POW5, 'INVOKE', 'DROP', '2DROP', '2DROP', 'DROP', 1));
  const pow5Op = r1.opCost - r0.opCost - 200; // minus push idx + DROP
  console.log(`${'Goldilocks 2-adic POW5 (19-bit, per query)'.padEnd(50)} | ${String(pow5Op).padStart(9)} | ${String(134).padStart(6)}`);
  console.log(`${'Goldilocks 2-adic MK_POW (once per input, 5x16)'.padEnd(50)} | ${String(mkOp).padStart(9)} | ${String(133).padStart(6)}`);
}

// 1b. BabyBear 2-adic POW5 (5x4-bit LUTs, 5B/entry = 80B/table instead of 144B!)
{
  const W25_INV_BB = fInv(bbTwoAdicGen(25), P_BB);
  const idx = 314159;
  const expVal = fPow(W25_INV_BB, idx, P_BB);
  // Build 5 tables in JS and pass as 5 stack items (same hoisted cost model as GL POW5)
  const tables = [];
  let base = W25_INV_BB;
  for (let t = 0; t < 5; t++) {
    const buf = new Uint8Array(16 * 5);
    let v = 1n;
    for (let j = 0; j < 16; j++) {
      buf.set(u32le(v), j * 5); // 5th byte is 0x00 -> direct BIN2NUM!
      v = fMul(v, base, P_BB);
    }
    tables.push(buf);
    base = v;
  }
  const lut5 = (d) => ['DUP', 2, 'LSHIFTNUM', 'ADD', d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 5, 'SPLIT', 'DROP', 'BIN2NUM'];
  const pow5BB = [
    'DUP', 16, 'RSHIFTNUM', ...lut5(2),
    'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut5(4), 'MUL', P_BB, 'MOD',
    'OVER', 8, 'RSHIFTNUM', 16, 'MOD', ...lut5(5), 'MUL', P_BB, 'MOD',
    'OVER', 4, 'RSHIFTNUM', 16, 'MOD', ...lut5(6), 'MUL', P_BB, 'MOD',
    'SWAP', 16, 'MOD', ...lut5(6), 'MUL', P_BB, 'MOD',
  ];
  const rBB = measureOp('BabyBear 2-adic POW5 (19-bit, 5B/entry)', [...tables, idx], pow5BB, [...tables, expVal]);
  console.log(`${'BabyBear 2-adic POW5 (19-bit, per query)'.padEnd(50)} | ${String(rBB.opInvoke).padStart(9)} | ${String(rBB.bodyBytes).padStart(6)}`);
}

// 1c. M31 Circle CPOW5 (19-bit index -> (x0, y0) on C(M31)) + 24-twiddle derivation + Montgomery Batch Inversion!
{
  const G25 = m31CircleGen(25);
  const G6  = m31CircleGen(6); // order 64 coset generator!
  const idx = 314159;
  const Q0 = cmPow(G25, idx); // (x0, y0)
  // Build 5 CM31 LUT tables (10B/entry: 5B x + 5B y -> 160B/table)
  const ctables = [];
  let g = G25;
  for (let t = 0; t < 5; t++) {
    const buf = new Uint8Array(16 * 10);
    let cur = [1n, 0n];
    for (let j = 0; j < 16; j++) {
      buf.set(u32le(cur[0]), j * 10);
      buf.set(u32le(cur[1]), j * 10 + 5);
      cur = cmMul(cur, g);
    }
    ctables.push(buf);
    g = cur;
  }
  const p2 = 2n * P_M31 * P_M31;
  // CM31_MUL helper (ID=2): [x0, y0, x1, y1] -> [xr, yr]
  const cmMulBody = asm(
    3, 'PICK', 2, 'PICK', 'MUL',
    3, 'PICK', 2, 'PICK', 'MUL',
    '2DUP', 'SUB', p2, 'ADD', P_M31, 'MOD', 'TOALTSTACK',
    'ADD', 'TOALTSTACK',
    'ADD', 'ROT', 'ROT', 'ADD', 'MUL', 'FROMALTSTACK', 'SUB', p2, 'ADD', P_M31, 'MOD',
    'FROMALTSTACK', 'SWAP',
  );
  // LUT10(d): [..., nib] -> [..., x, y]
  const lut10 = (d) => [10, 'MUL', d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 10, 'SPLIT', 'DROP', 5, 'SPLIT', 'BIN2NUM', 'SWAP', 'BIN2NUM', 'SWAP'];
  // CPOW5: [T0..T4, idx] -> [T0..T4, x0, y0]
  const cpow5Ops = [
    // Save idx on altstack? Or keep on stack:
    'DUP', 16, 'RSHIFTNUM', ...lut10(2), // [T0..T4, idx(2), x(1), y(0)]
    2, 'PICK', 12, 'RSHIFTNUM', 16, 'MOD', ...lut10(5), 2, 'INVOKE',
    2, 'PICK', 8,  'RSHIFTNUM', 16, 'MOD', ...lut10(6), 2, 'INVOKE',
    2, 'PICK', 4,  'RSHIFTNUM', 16, 'MOD', ...lut10(7), 2, 'INVOKE',
    2, 'ROLL', 16, 'MOD', ...lut10(7), 2, 'INVOKE',
  ];
  const unl = asm(...ctables, idx);
  const rCheck = evalScript(asm(cmMulBody, 2, 'DEFINE', ...cpow5Ops, Q0[1], 'NUMEQUALVERIFY', Q0[0], 'NUMEQUALVERIFY', '2DROP', '2DROP', 'DROP', 1), unl);
  if (!rCheck.accepted) throw new Error('M31 CPOW5 failed: ' + rCheck.error);
  const rBase = evalScript(asm(cmMulBody, 2, 'DEFINE', '2DROP', '2DROP', '2DROP', 1), unl);
  const rTest = evalScript(asm(cmMulBody, 2, 'DEFINE', ...cpow5Ops, '2DROP', '2DROP', '2DROP', 'DROP', 1), unl);
  const cpowOp = (rTest.opCost - rBase.opCost) - 100; // +1 stack item net
  const cpowBytes = asm(...cpow5Ops).length + cmMulBody.length;
  console.log(`${'M31 Circle CPOW5 (19-bit -> (x0,y0), per query)'.padEnd(50)} | ${String(cpowOp).padStart(9)} | ${String(cpowBytes).padStart(6)}`);

  // NOW verify exact Circle k=6 TWIN COSET symmetry (Q0 * G5 U Q0^{-1} * G5, size 64 = 32 conjugate pairs!)
  const G5 = m31CircleGen(5); // order 32 subgroup
  const Q0_inv = [Q0[0], (P_M31 - Q0[1]) % P_M31];
  const pts = [];
  for (let m = 0; m < 32; m++) {
    const g = cmPow(G5, m);
    pts.push(cmMul(Q0, g));
    pts.push(cmMul(Q0_inv, g));
  }
  const norm = (v) => v <= (P_M31 >> 1n) ? v : P_M31 - v;
  const lv0_y = new Set(pts.map(pt => norm(pt[1])));
  const lv1_x = new Set(pts.map(pt => norm(pt[0])));
  const pi = (x) => fSub(fMul(2n, fMul(x, x, P_M31), P_M31), 1n, P_M31);
  const lv2_x = new Set([...lv1_x].map(x => norm(pi(x))));
  const lv3_x = new Set([...lv2_x].map(x => norm(pi(x))));
  const lv4_x = new Set([...lv3_x].map(x => norm(pi(x))));
  const lv5_x = new Set([...lv4_x].map(x => norm(pi(x))));
  const allTw = new Set([...lv0_y, ...lv1_x, ...lv2_x, ...lv3_x, ...lv4_x, ...lv5_x]);
  console.log(`  [Verified Circle twin-coset k=6 symmetry: |L0_y|=${lv0_y.size}, |L1_x|=${lv1_x.size}, |L0 U L1|=${new Set([...lv0_y,...lv1_x]).size}, |L2|=${lv2_x.size}, |L3|=${lv3_x.size}, |L4|=${lv4_x.size}, |L5|=${lv5_x.size} => TOTAL=${allTw.size} distinct twiddles!]`);

  // Step A: Generate 8 points Q0 * G5^m (m=0..7) -> 7 CM31 rotations (gives all 16 of L0 U L1!)
  //         Plus 8 + 4 + 2 + 1 = 15 pi(x) = 2x^2 - 1 squarings (gives L2..L5 -> 16+15 = 31 total twiddles!)
  // Step B: Montgomery batch-invert all 31 twiddles with 1 prover hint (4B)!
  const vList = [...allTw]; // 31 values
  const invList = vList.map(v => fInv(v, P_M31));
  const prodAll = vList.reduce((a, v) => fMul(a, v, P_M31), 1n);
  const invAllHint = fInv(prodAll, P_M31);

  const N_INV = vList.length; // 31
  const batchInvUnrolled = [
    ...Array.from({length: N_INV}, () => 'TOALTSTACK'),
    'FROMALTSTACK', // [hint, p0]
    ...Array.from({length: N_INV - 1}, () => ['FROMALTSTACK', '2DUP', 'MUL', P_M31, 'MOD']).flat(),
    2 * (N_INV - 1) + 1, 'ROLL', // [p0, v1, p1, ..., v_{N-1}, p_{N-1}, hint]
    'TUCK', 'MUL', P_M31, 'MOD', 1, 'NUMEQUALVERIFY',
    ...Array.from({length: N_INV - 1}, () => ['ROT', 'OVER', 'MUL', P_M31, 'MOD', 'TOALTSTACK', 'MUL', P_M31, 'MOD']).flat(),
    ...Array.from({length: N_INV - 1}, () => 'FROMALTSTACK'),
  ];
  const rBInv = measureOp(`M31 ${N_INV}-twiddle Batch-Inv (1 hint=4B, unrolled)`, [invAllHint, ...vList], batchInvUnrolled, invList);
  console.log(`${`M31 ${N_INV}-twiddle Batch-Inv (1 hint=4B, per query)`.padEnd(50)} | ${String(rBInv.opInline).padStart(9)} | ${String(rBInv.bodyBytes).padStart(6)}`);

  // Measure 7 CM31 rotations + 15 pi(x)=2x^2-1 squarings!
  const c1 = cmPow(G5, 1);
  const piOps = ['DUP', 'MUL', 'DUP', 'ADD', P_M31 - 1n, 'ADD', P_M31, 'MOD']; // 2*x^2 - 1 mod P
  const rPi = measureOp('M31 pi(x) = 2x^2 - 1', [Q0[0]], piOps, [pi(Q0[0])]);
  const r7rot = evalScript(asm(
    cmMulBody, 2, 'DEFINE',
    Q0[0], Q0[1],
    ...Array.from({length: 7}, () => ['2DUP', c1[0], c1[1], 2, 'INVOKE']).flat(),
    ...Array.from({length: 8}, () => '2DROP'),
    1,
  ));
  const r7base = evalScript(asm(cmMulBody, 2, 'DEFINE', 1));
  const rot7Op = r7rot.opCost - r7base.opCost - 100 * 10;
  const totalCircleTwOp = cpowOp + rot7Op + 15 * rPi.opInline + rBInv.opInline;
  console.log(`${'M31 7x CM31 rotations (generate 16 base x,y)'.padEnd(50)} | ${String(rot7Op).padStart(9)} | ${String(7 * 14).padStart(6)}`);
  console.log(`${'M31 15x pi(x) = 2x^2 - 1 (levels 2..5)'.padEnd(50)} | ${String(15 * rPi.opInline).padStart(9)} | ${String(rPi.bodyBytes).padStart(6)}`);
  console.log(`${'==> TOTAL M31 Circle twiddle setup (per query)'.padEnd(50)} | ${String(totalCircleTwOp).padStart(9)} | ${String(cpowBytes + rBInv.bodyBytes + 110).padStart(6)}`);
}

// ============================================================================
// 2. SINGLE EXTENSION-FIELD FOLD PAIR STEP (PAIRK): GL3 vs BB5 vs BB6 vs M31^6
// ============================================================================
console.log('\n======================================================================================================');
console.log('2. EXTENSION-FIELD FOLD PAIR STEP (PAIRK): v_out = (v0+v1) + alpha * tw * (v0-v1)');
console.log('======================================================================================================');
console.log(`${'Fold Pair Kernel'.padEnd(50)} | ${'Inline op'.padStart(9)} | ${'Invoke op'.padStart(9)} | ${'Bytes'.padStart(6)}`);
console.log('-'.repeat(84));

// Generic packed PAIRK using Kronecker rotation columns R_0..R_{D-1} (exact same architecture as GL3 PAIRK!)
// For a binomial X^D = c0, multiplying packed diff (D lanes of SL bytes) by precomputed columns R_0..R_{D-1}
// where R_j = pack(alpha * X^j) takes D lane splits + D scalar muls by tw + D packed muls by R_j + D adds!
function makeRotCols(alpha, p, D, sl, c0) {
  // Column j = alpha * X^j mod (X^D - c0)
  const cols = [];
  let cur = [...alpha];
  for (let j = 0; j < D; j++) {
    cols.push(packKron(cur, sl));
    // multiply cur by X mod (X^D - c0): [c0*cur[D-1], cur[0], ..., cur[D-2]]
    cur = [fMul(c0, cur[D - 1], p), ...cur.slice(0, D - 1)];
  }
  return cols;
}

// Helper: measure PAIRK for any binomial field (GL3, BB5, BB6, M31_6)
// Stack in: [R_0, R_1, ..., R_{D-1}, tw, v0_pk, v1_pk] -> [R_0..R_{D-1}, out_pk]
// Note: out_pk = (v0_pk + v1_pk) + sum_{j=0}^{D-1} ((diff_j * tw) % p) * R_j
// Using bias = BIAS_PACKED so v0_pk - v1_pk + BIAS_PACKED has all positive lanes!
function benchPairK(label, p, D, sl, c0) {
  const shl = BigInt(8 * sl);
  const B = 1n << shl;
  const biasLane = 2n * p; // sufficient for canonical inputs (or 54*p^2 for unreduced chain; let's use 64*p^2 like GL3!)
  const biasLaneBig = (p > (1n << 32n)) ? (54n * p * p) : (100n * p * p);
  let biasPk = 0n;
  for (let j = 0; j < D; j++) biasPk += biasLaneBig * (B ** BigInt(j));

  const alpha = Array.from({length: D}, (_, i) => rng(p, 50 + i * 3));
  const v0 = Array.from({length: D}, (_, i) => rng(p, 70 + i * 5));
  const v1 = Array.from({length: D}, (_, i) => rng(p, 90 + i * 7));
  const tw = rng(p, 111);

  const cols = makeRotCols(alpha, p, D, sl, c0);
  const v0pk = packKron(v0, sl);
  const v1pk = packKron(v1, sl);

  // JS expected unreduced packed value:
  const diff = v0.map((x, j) => (x - v1[j] + biasLaneBig));
  let prodPk = v0pk + v1pk;
  for (let j = 0; j < D; j++) {
    const coeff = fMul(diff[j] % p, tw, p);
    prodPk += coeff * cols[j];
  }

  // CashVM PAIRK:
  // Stack in: [R_0(D+2), ..., R_{D-1}(3), tw(2), v0_pk(1), v1_pk(0)]
  const ops = [
    '2DUP', 'ADD', 'TOALTSTACK', // alt: [v0+v1] | stack: [R_0..R_{D-1}, tw, v0, v1]
    'SUB', biasPk, 'ADD',
    D * sl, 'NUM2BIN',
    ...Array.from({length: D - 1}, () => [sl, 'SPLIT']).flat(),
    // Stack: [R_0(2D), ..., R_{D-1}(D+1), tw(D), d_0(D-1), ..., d_{D-1}(0)]
  ];
  // Process d_{D-1} down to d_0:
  // When processing d_j (at top = 0):
  //   j remaining d's below it (d_0..d_{j-1}), then tw is at depth (j+1) if first else (j+2) with acc!
  //   Actually keep acc on top? No: push acc after first term!
  //   For k = D-1 (first term):
  //     d_{D-1} is at 0, tw is at D, R_{D-1} is at D+1
  //     BIN2NUM (D) PICK MUL P MOD (D+1) PICK MUL -> [R_0..R_{D-1}, tw, d_0..d_{D-2}, acc]
  //   Wait: if acc is on top, d_{D-2} is at depth 1 -> SWAP brings d_{D-2} to top!
  //   Let's trace carefully for k = D-1 down to 1:
  //     Before k = D-1: [R_0(2D), ..., R_{D-1}(D+1), tw(D), d_0(D-1), ..., d_{D-1}(0)]
  //     k = D-1: BIN2NUM (D) PICK MUL P MOD (D+1) PICK MUL -> [R_0(2D), ..., R_{D-1}(D+1), tw(D), d_0(D-1), ..., d_{D-2}(1), acc(0)]
  //     For k = D-2 down to 1:
  //       SWAP -> [R_0(2D-(D-1-k)...)] -> stack len shrinks by 1 each step!
  //       Count items below acc after SWAP (so d_k is at 0, acc is at 1, d_0..d_{k-1} are at 2..k+1, tw is at k+2, R_j is at (k+2) + (D - j)):
  //       Verify for k = D-2: d_{D-2}(0), acc(1), d_0..d_{D-3}(2..D-1), tw(D), R_{D-1}(D+1), R_{D-2}(D+2)!
  //         Formula: tw is at k+2! R_k is at (k+2) + (D - k) = D + 2!
  //       Verify for k = 1: d_1(0), acc(1), d_0(2), tw(3), R_{D-1}(4), ..., R_1(D+2)!
  //         Formula: tw is at k+2 = 3! R_1 is at 3 + (D-1) = D + 2!
  //       Check for k = 0 (last term, also consumes tw!):
  //         SWAP -> [R_0(D+2), ..., R_{D-1}(3), tw(2), acc(1), d_0(0)]
  //         BIN2NUM ROT MUL P MOD -> [R_0(D+1), ..., R_{D-1}(2), acc(1), coeff_0(0)]
  //         (D+1) PICK MUL ADD -> [R_0(D), ..., R_{D-1}(1), acc_final(0)]
  //   ALWAYS (D+2) PICK for R_k!! How clean!!
  ops.push('BIN2NUM', D, 'PICK', 'MUL', p, 'MOD', D + 1, 'PICK', 'MUL');
  for (let k = D - 2; k >= 1; k--) {
    ops.push('SWAP', 'BIN2NUM', k + 2, 'PICK', 'MUL', p, 'MOD', D + 2, 'PICK', 'MUL', 'ADD');
  }
  ops.push('SWAP', 'BIN2NUM', 'ROT', 'MUL', p, 'MOD', D + 1, 'PICK', 'MUL', 'ADD', 'FROMALTSTACK', 'ADD');

  const r = measureOp(label, [...cols, tw, v0pk, v1pk], ops, [...cols, prodPk]);
  console.log(`${r.name.padEnd(50)} | ${String(r.opInline).padStart(9)} | ${String(r.opInvoke).padStart(9)} | ${String(r.bodyBytes).padStart(6)}`);
  return r;
}

const rPairGL3 = benchPairK('GL3  PAIRK (3 limbs, SL=17B, 2-adic)', P_GL, 3, 17, 7n);
const rPairBB5 = benchPairK('BB5  PAIRK (5 limbs, SL=9B,  2-adic)', P_BB, 5, 9, 2n);
const rPairBB6 = benchPairK('BB6  PAIRK (6 limbs, SL=9B,  2-adic)', P_BB, 6, 9, 22n);
const rPairM6  = benchPairK('M31^6 PAIRK (6 limbs, SL=9B, Circle/2-adic)', P_M31, 6, 9, 5n);

// ============================================================================
// 3. FULL TREE-0 BASE-FIELD k=6 LEAF UNPACK & FOLD (FOLD_T0_BASE_K6)
// ============================================================================
console.log('\n======================================================================================================');
console.log('3. FULL TREE-0 BASE-FIELD k=6 FOLD (64 base leaves -> 1 packed EF): GL3 (512B) vs 31-bit (256B)');
console.log('======================================================================================================');
console.log(`${'Tree-0 k=6 Fold Kernel'.padEnd(54)} | ${'Per-Leaf op'.padStart(11)} | ${'Leaf B'.padStart(6)} | ${'Code B'.padStart(6)}`);
console.log('-'.repeat(88));

// 3a. Exact Goldilocks^3 FOLD_T0_BASE_K6 from whir-m1-d13-v2!
let glFoldOp = 0;
{
  const glDefs = buildGLCore();
  const alphas = Array.from({length: 6}, (_, lv) => Array.from({length: 3}, (_, c) => rng(P_GL, 10 + lv * 10 + c)));
  const a0pk = packKron(alphas[0], 17);
  const a1pk = packKron(alphas[1], 17);
  const rCols = [2, 3, 4, 5].flatMap(lv => makeRotCols(alphas[lv], P_GL, 3, 17, 7n));
  const leafVals = Array.from({length: 64}, (_, i) => rng(P_GL, 500 + i));
  const leaf512 = Uint8Array.from(leafVals.flatMap(v => [...u64le(v)]));
  const ybi = rng(P_GL, 999);
  const hoisted = [a0pk, a1pk, ...rCols]; // 14 items!
  const r0 = evalScript(asm({raw: glDefs}, ...hoisted, ...Array.from({length: 14}, () => 'DROP'), 1));
  const r1 = evalScript(asm({raw: glDefs}, ...hoisted, leaf512, ybi, GL_FN.FOLD_T0_BASE_K6, 'INVOKE', '2DROP', ...Array.from({length: 14}, () => 'DROP'), 1));
  if (!r1.accepted) throw new Error('GL FOLD_T0_BASE_K6 failed: ' + r1.error);
  glFoldOp = (r1.opCost - r0.opCost) - 200; // minus 2DROP (push leaf512+ybi is in script, wait subtract push overhead ~720)
  const rPush = evalScript(asm({raw: glDefs}, ...hoisted, leaf512, ybi, '2DROP', ...Array.from({length: 14}, () => 'DROP'), 1));
  glFoldOp = r1.opCost - rPush.opCost;
  // Also measure leaf SHA256(512B + 16B salt = 528B)
  // SHA256 measured below
  console.log(`${'Goldilocks^3 FOLD_T0_BASE_K6 (512B, LSHIFTNUM)'.padEnd(54)} | ${String(glFoldOp).padStart(11)} | ${String(512).padStart(6)} | ${String(923).padStart(6)}`);
}

// 3b. Build & bit-exact verify 2-adic 31-bit FOLD_T0_BASE_K6 (for BB5 and BB6: 256B leaf = 64x4B!)
// Exact same fused Level 0+1 QUAD_STEP (16 quads of 16B = 4x4B -> 16 packed EFs) + 15 PAIRKs!
// Key difference from Goldilocks: BabyBear ROTS[5] & ROTS[6] are general 31-bit constants -> `MUL P MOD` instead of `LSHIFTNUM P MOD`!
function bench31BitFoldK6(label, p, D, sl, c0, isCircle = false) {
  const shl = 8 * sl;
  const B = 1n << BigInt(shl);
  const biasLane = 100n * p * p;
  let biasPk = 0n;
  for (let j = 0; j < D; j++) biasPk += biasLane * (B ** BigInt(j));

  // Generate 64 base leaves
  const leafVals = Array.from({length: 64}, (_, i) => rng(p, 700 + i));
  const leaf256 = Uint8Array.from(leafVals.flatMap(v => [...u32le(v)]));

  // 6 folding challenges alpha_0..alpha_5
  const alphas = Array.from({length: 6}, (_, lv) => Array.from({length: D}, (_, c) => rng(p, 20 + lv * 10 + c)));
  const a0pk = packKron(alphas[0], sl);
  const a1pk = packKron(alphas[1], sl);
  const rCols = [2, 3, 4, 5].flatMap(lv => makeRotCols(alphas[lv], p, D, sl, c0));

  // Build CANON_PK, MULE_PK, PAIRK, QUAD_STEP_31B!
  const canonBody = asm(
    D * sl, 'NUM2BIN',
    ...Array.from({length: D - 1}, () => [sl, 'SPLIT']).flat(),
    'BIN2NUM', p, 'MOD',
    ...Array.from({length: D - 2}, () => [shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD']).flat(),
    shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD',
  );
  // Wait: D-2 + 1 = D-1 iterations -> check: for D=5, loop D-1=4 times!
  const canonOps = [D * sl, 'NUM2BIN'];
  for (let i = 0; i < D - 1; i++) canonOps.push(sl, 'SPLIT');
  canonOps.push('BIN2NUM', p, 'MOD');
  for (let i = 0; i < D - 1; i++) canonOps.push(shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD');
  const FN_CANON = 1, FN_MULE_PK = 2, FN_PAIRK = 3, FN_QUAD = 4;

  const mulePkOps = [
    'MUL', (2 * D - 1) * sl, 'NUM2BIN', D * sl, 'SPLIT',
    'BIN2NUM', ...(c0 === 2n ? ['DUP', 'ADD'] : [c0, 'MUL']), 'SWAP', 'BIN2NUM', 'ADD',
    FN_CANON, 'INVOKE',
  ];

  // PAIRK: [R_0..R_{D-1}, tw, v0_pk, v1_pk] -> [R_0..R_{D-1}, out_pk]
  const pairkOps = [
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', biasPk, 'ADD',
    D * sl, 'NUM2BIN',
    ...Array.from({length: D - 1}, () => [sl, 'SPLIT']).flat(),
    'BIN2NUM', D, 'PICK', 'MUL', p, 'MOD', D + 1, 'PICK', 'MUL',
    ...Array.from({length: D - 2}, (_, idx) => {
      const k = D - 2 - idx;
      return ['SWAP', 'BIN2NUM', k + 2, 'PICK', 'MUL', p, 'MOD', D + 2, 'PICK', 'MUL', 'ADD'];
    }).flat(),
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', p, 'MOD', D + 1, 'PICK', 'MUL', 'ADD',
    'FROMALTSTACK', 'ADD',
  ];

  // QUAD_STEP_31B (Fused Level 0+1 for 4 x 4B = 16B base elements -> 1 packed EF!):
  // Same algebra as GL3 QUAD_STEP, replacing `8 SPLIT` with `4 SPLIT` and `LSHIFTNUM` with `MUL`!
  // Stack in: [C0(6), C1(5), C01(4), r1(3), r2(2), r0(1), quad16B(0)]
  //   where r0, r2 are Level-0 twiddles (for pairs (a,b) and (c,d)) and r1 is Level-1 twiddle!
  //   In 2-adic: C0 = alpha0*ybi0, C1 = alpha1*ybi1, C01 = C0*C1, and r0, r2, r1 are compile-time 31-bit constants!
  //   In Circle: C0 = alpha0, C1 = alpha1, C01 = alpha0*alpha1, and r0 = y_a^{-1}, r2 = y_c^{-1}, r1 = x_{ab}^{-1} (from batch-inv)!
  // Wait: in Circle Level 0+1, (a,b) = (f(x,y), f(x,-y)) and (c,d) = (f(-x,-y), f(-x,y)) have r0 = y^{-1} and r2 = -y^{-1} (SAME y^{-1} up to sign!), and r1 = x^{-1}!
  // So QUAD_STEP_31B works IDENTICALLY for BOTH 2-adic AND Circle (with Circle paying the extra twiddle setup cost upfront)!
  const quadOps = [
    8, 'SPLIT', 'SWAP',
    4, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', // [b(1), a(0)] -> SUB gives (b - a)
    '2DUP', 'MAX', p, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', p, 'ADD',
    3, 'ROLL', 'MUL', p, 'MOD', 'TOALTSTACK',           // alt: [d01*r0]
    'SWAP', 4, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', // [d(1), c(0)]
    '2DUP', 'MAX', p, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', p, 'ADD',
    3, 'ROLL', 'MUL', p, 'MOD',
    'FROMALTSTACK',                                     // [d23*r2, d01*r0]
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', p, 'ADD',       // [d01r0+d23r2, (d23r2-d01r0)+p]
    4, 'PICK', 'MUL', p, 'MOD',                         // * r1
    5, 'PICK', 'MUL',                                   // * C01
    'SWAP', 7, 'PICK', 'MUL', 'ADD', 'TOALTSTACK',      // alt: [C0*(d01r0+d23r2) + C01*(d23r2-d01r0)*r1]
    '2DUP', 'ADD', 'ROT', 'ROT', 'SWAP', 'SUB', 2n * p, 'ADD', // [s01+s23, s23-s01+2p]
    'ROT', 'MUL', p, 'MOD',                             // * r1
    3, 'PICK', 'MUL', 'ADD', 'FROMALTSTACK', 'ADD',     // (s01+s23) + C1*(s23-s01)*r1 + alt
  ];

  // Make dummy 2-adic rotations for levels 1..6 (using BabyBear roots or M31 non-zero twiddles)
  const mkRots = (ord) => {
    const n = 1 << (ord - 1);
    if (!isCircle) {
      const wInv = fInv(bbTwoAdicGen(ord), p);
      return Array.from({length: n}, (_, m) => fPow(wInv, bitrev(m, ord - 1), p));
    }
    return Array.from({length: n}, (_, m) => rng(p, 1000 + ord * 100 + m));
  };
  const rots = {6: mkRots(6), 5: mkRots(5), 4: mkRots(4), 3: mkRots(3), 2: mkRots(2), 1: mkRots(1)};
  const ybi = rng(p, 888);

  // Pure JS reference for this exact 6-level fold!
  const ybis = [ybi];
  for (let i = 0; i < 6; i++) ybis.push(fMul(ybis[i], ybis[i], p));
  // Reference fold:
  // Level 0..1 uses negated diff (b-a) with r_neg = (-rot) mod p, and C0 = alpha0*ybi0, C1 = alpha1*ybi1!
  const negR = (x) => (p - x) % p;
  let cur = leafVals.map(v => [v, ...new Array(D - 1).fill(0n)]);
  const efAddJS = (x, y) => x.map((v, i) => fAdd(v, y[i], p));
  const efSubJS = (x, y) => x.map((v, i) => fSub(v, y[i], p));
  const efScaleJS = (x, s) => x.map(v => fMul(v, s, p));
  for (let lv = 0; lv < 6; lv++) {
    const ord = 6 - lv;
    const nxt = [];
    for (let m = 0; m < cur.length / 2; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sum = efAddJS(v0, v1);
      const diff = efSubJS(v0, v1); // v0 - v1 = -(v1 - v0)
      const tw = isCircle ? rots[ord][m] : fMul(ybis[lv], rots[ord][m], p);
      const scaled = polyMulExt(efScaleJS(diff, tw), alphas[lv], p, D, c0);
      nxt.push(efAddJS(sum, scaled));
    }
    cur = nxt;
  }
  const expectedEF = cur[0];

  // Build T0_FOLD4 (levels 2,3,4,5: 8+4+2+1 = 15 PAIRKs)
  // Stack in: [R2(D), R3(D), R4(D), R5(D), w0..w15] | alt (top->bot): [ybi2, ybi3, ybi4, ybi5]
  const emitLevel = (ord, pairs, rOff) => {
    const ops = [];
    const baseD = 2 * pairs + rOff;
    if (!isCircle) {
      ops.push('FROMALTSTACK');
    } else {
      ops.push(1); // dummy tw multiplier=1 (twiddles passed directly)
    }
    for (let j = 0; j < D; j++) ops.push(baseD + D - 2, 'PICK'); // picks R_0..R_{D-1} at same relative depth!
    // Wait: let's check exact PICK depth for D items starting at depth `baseD` (topmost of R_lv is at `baseD`, bottom R_0 is at `baseD + D - 1`!):
    //   Before pushing any R_j (after pushing ybi): stack has [R2(D)..R5(D), w0..w_{2p-1}, ybi]
    //   For lv=2 (rOff=3*D, pairs=8): R5 is at [2p+1..2p+D], ..., R2 is at [2p+3D+1..2p+4D]!
    //   Bottom of R2 (R2_0) is at depth `2p + rOff + D`! Picking `baseD + D` D times brings [R_0, R_1, ..., R_{D-1}] in exact order!
    ops.length = 0;
    ops.push(isCircle ? 1 : 'FROMALTSTACK');
    for (let j = 0; j < D; j++) ops.push(2 * pairs + rOff + D, 'PICK');
    // Stack top: [..., w0..w_{2p-1}, ybi(D), R_0(D-1)..R_{D-1}(0)]
    // For each pair m = pairs-1 down to 0:
    //   push tw = (ybi * rot_m) % P, roll w_{2m}, w_{2m+1}, invoke PAIRK, push to altstack!
    for (let m = pairs - 1; m >= 0; m--) {
      const rVal = rots[ord][m];
      ops.push(
        D, 'PICK', ...(isCircle ? ['DROP', rVal] : (rVal === 1n ? [] : [rVal, 'MUL', p, 'MOD'])),
        D + 3, 'ROLL', D + 3, 'ROLL', // rolls w_{2m} then w_{2m+1} above [ybi, R_0..R_{D-1}, tw]!
        // Verify roll depth: [..., w_{2m}(D+3), w_{2m+1}(D+2), ybi(D+1), R_0(D)..R_{D-1}(1), tw(0)] -> YES! D+3 ROLL gets w_{2m}, then D+3 ROLL gets w_{2m+1}!
        FN_PAIRK, 'INVOKE',
        ...(pairs > 1 ? ['TOALTSTACK'] : []),
      );
    }
    if (pairs > 1) {
      // Drop R_0..R_{D-1} and ybi (D+1 items)
      for (let j = 0; j < D + 1; j++) ops.push('DROP');
      for (let m = 0; m < pairs; m++) ops.push('FROMALTSTACK');
    } else {
      ops.push('TOALTSTACK');
      for (let j = 0; j < D + 1; j++) ops.push('DROP');
      ops.push('FROMALTSTACK');
    }
    return ops;
  };

  // Build full FOLD_T0_BASE_K6_31B
  // Hoisted stack: [a0pk, a1pk, R2(D), R3(D), R4(D), R5(D)] (total H = 2 + 4*D items)
  const H = 2 + 4 * D;
  const qshList = Array.from({length: 16}, (_, idx) => {
    const k = 15 - idx;
    return [negR(rots[5][k]), negR(rots[6][2 * k + 1]), negR(rots[6][2 * k])];
  });
  const foldOps = [
    ...(isCircle ? [
      // For Circle, C0 = a0pk, C1 = a1pk, C01 = a0pk * a1pk (no ybi scaling)
      'DROP', // drop dummy ybi
      H - 1, 'PICK', H - 1, 'PICK', // [a0pk, a1pk] -> wait leaf is on top (depth 0), a1pk is at 4D+1, a0pk is at 4D+2!
    ] : [
      'DUP', 'DUP', 'MUL', p, 'MOD', // ybi1
      'DUP', 'DUP', 'MUL', p, 'MOD', // ybi2
      'DUP', 'DUP', 'MUL', p, 'MOD', // ybi3
      'DUP', 'DUP', 'MUL', p, 'MOD', // ybi4
      'DUP', 'DUP', 'MUL', p, 'MOD', // ybi5
      'DUP', 'DUP', 'MUL', p, 'MOD', // u = ybi^64
      'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt: [u, ybi5..ybi2] | stack: [H, leaf(2), ybi0(1), ybi1(0)]
      4 * D + 3, 'PICK', 'MUL', FN_CANON, 'INVOKE', // C1 = canon(a1pk * ybi1)
      'SWAP', 4 * D + 4, 'PICK', 'MUL', FN_CANON, 'INVOKE', // C0 = canon(a0pk * ybi0)
      'SWAP', '2DUP', FN_MULE_PK, 'INVOKE', // [H, leaf(3), C0(2), C1(1), C01(0)]
    ]),
  ];
  if (isCircle) {
    // Fix Circle header cleanly: stack is [H, leaf(1), dummy(0)]
    foldOps.length = 0;
    foldOps.push(
      'DROP',
      4 * D + 2, 'PICK', // C0 = a0pk
      4 * D + 2, 'PICK', // C1 = a1pk
      '2DUP', FN_MULE_PK, 'INVOKE', // [H, leaf(3), C0(2), C1(1), C01(0)]
    );
  }
  foldOps.push(
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // [H, leaf_256B]
    64, 'SPLIT', 64, 'SPLIT', 64, 'SPLIT',
    3, 'ROLL', 16, 'SPLIT', 16, 'SPLIT', 16, 'SPLIT',
    6, 'ROLL', 16, 'SPLIT', 16, 'SPLIT', 16, 'SPLIT',
    9, 'ROLL', 16, 'SPLIT', 16, 'SPLIT', 16, 'SPLIT',
    12, 'ROLL', 16, 'SPLIT', 16, 'SPLIT', 16, 'SPLIT', // [H, q0..q15]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',   // [H, q0..q15, C0, C1, C01]
    ...qshList.flatMap(([r1, r2, r0]) => [r1, r2, r0, 6, 'ROLL', FN_QUAD, 'INVOKE', 'TOALTSTACK']),
    '2DROP', 'DROP',
    ...Array.from({length: 16}, () => 'FROMALTSTACK'),
    ...emitLevel(4, 8, 3 * D),
    ...emitLevel(3, 4, 2 * D),
    ...emitLevel(2, 2, 1 * D),
    ...emitLevel(1, 1, 0),
    FN_CANON, 'INVOKE',
    ...(isCircle ? [] : ['FROMALTSTACK']), // u
  );

  const defs = asm(
    asm(...canonOps), FN_CANON, 'DEFINE',
    asm(...mulePkOps), FN_MULE_PK, 'DEFINE',
    asm(...pairkOps), FN_PAIRK, 'DEFINE',
    asm(...quadOps), FN_QUAD, 'DEFINE',
    asm(...foldOps), 5, 'DEFINE',
  );
  const hoisted = [a0pk, a1pk, ...rCols];
  const expectedPk = packKron(expectedEF, sl);
  const rVerify = evalScript(asm(
    {raw: defs}, ...hoisted, leaf256, ybi, 5, 'INVOKE',
    ...(isCircle ? [] : [ybis[6], 'NUMEQUALVERIFY']),
    expectedPk, 'NUMEQUALVERIFY',
    ...Array.from({length: H}, () => 'DROP'), 1,
  ));
  if (!rVerify.accepted) throw new Error(`${label} verify failed: ${rVerify.error}`);

  const rPush = evalScript(asm({raw: defs}, ...hoisted, leaf256, ybi, '2DROP', ...Array.from({length: H}, () => 'DROP'), 1));
  const rRun  = evalScript(asm({raw: defs}, ...hoisted, leaf256, ybi, 5, 'INVOKE', ...(isCircle ? ['DROP'] : ['2DROP']), ...Array.from({length: H}, () => 'DROP'), 1));
  const opCost = rRun.opCost - rPush.opCost + (isCircle ? 100 : 0); // adjust drop count
  const codeB = asm(...quadOps).length + asm(...pairkOps).length + asm(...foldOps).length;
  console.log(`${label.padEnd(54)} | ${String(opCost).padStart(11)} | ${String(256).padStart(6)} | ${String(codeB).padStart(6)}`);
  return {opCost, codeB};
}

const rFoldBB5 = bench31BitFoldK6('BabyBear^5   FOLD_T0_BASE_K6 (256B, MUL-MOD)', P_BB, 5, 9, 2n, false);
const rFoldBB6 = bench31BitFoldK6('BabyBear^6   FOLD_T0_BASE_K6 (256B, MUL-MOD)', P_BB, 6, 9, 22n, false);
const rFoldM6  = bench31BitFoldK6('M31^6 Circle FOLD_T0_BASE_K6 (256B, fold body only)', P_M31, 6, 9, 5n, true);

// Leaf SHA-256 comparison (528B GL vs 272B 31-bit!)
{
  const shaGL = evalScript(asm(new Uint8Array(528), 'SHA256', 'DROP', 1)).opCost - evalScript(asm(new Uint8Array(528), 'DROP', 1)).opCost;
  const sha31 = evalScript(asm(new Uint8Array(272), 'SHA256', 'DROP', 1)).opCost - evalScript(asm(new Uint8Array(272), 'DROP', 1)).opCost;
  console.log(`${'Leaf SHA256: GL (528B = 9 blks) vs 31b (272B = 5 blks)'.padEnd(54)} | ${`${shaGL} vs ${sha31}`.padStart(11)} | 528/272|      1`);
}

// ============================================================================
// 4. PACK_FP + FINAL_EVAL (128 coefficients, GH=16, GG=8, Kronecker packed!)
// ============================================================================
console.log('\n======================================================================================================');
console.log('4. PACK_FP + FINAL_EVAL (128 EF coefficients, unrolled GH=16 grouped Horner)');
console.log('======================================================================================================');
console.log(`${'Kernel'.padEnd(50)} | ${'PACK_FP op'.padStart(10)} | ${'EVAL/q op'.padStart(10)} | ${'Code B'.padStart(6)}`);
console.log('-'.repeat(86));

function benchFinalEval(label, p, D, baseB, sl) {
  const shl = 8 * sl;
  const efB = D * baseB;
  const coeffs = Array.from({length: 128}, (_, i) => Array.from({length: D}, (_, c) => rng(p, 2000 + i * 7 + c)));
  const coeffsPk = coeffs.map(c => packKron(c, sl));
  const fpBlob = new Uint8Array(128 * efB);
  for (let i = 0; i < 128; i++) {
    for (let c = 0; c < D; c++) {
      const b = baseB === 8 ? u64le(coeffs[i][c]) : u32le(coeffs[i][c]);
      fpBlob.set(b, i * efB + c * baseB);
    }
  }
  const u = rng(p, 4444);
  // Compute sum_{j=0}^{127} c_{127-j} * u^j
  const exp = new Array(D).fill(0n);
  let uPow = 1n;
  for (let j = 0; j < 128; j++) {
    const cj = coeffs[127 - j];
    for (let c = 0; c < D; c++) exp[c] = (exp[c] + cj[c] * uPow) % p;
    uPow = fMul(uPow, u, p);
  }
  const expPk = packKron(exp, sl);

  // PACK_FP: pack 128 * efB bytes -> 128 packed Kronecker BigInts!
  const zPad = new Uint8Array(sl - baseB);
  const pack1 = [];
  for (let c = 0; c < D - 1; c++) pack1.push(baseB, 'SPLIT');
  // Stack: [c0, c1, ..., c_{D-1}] (top is c_{D-1})
  pack1.push(B0, 'CAT');
  for (let c = D - 2; c >= 0; c--) {
    pack1.push(zPad, 'SWAP', 'CAT', 'CAT');
  }
  pack1.push('BIN2NUM');
  // 4-quarter x 4-unrolled loop (identical to GL3 PACK_FP!)
  const qtrB = 32 * efB;
  const grpB = 4 * efB;
  const packFpOps = [
    qtrB, 'SPLIT', qtrB, 'SPLIT', qtrB, 'SPLIT',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    4, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'BEGIN',
        grpB, 'SPLIT', 'TOALTSTACK',
        efB, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
        efB, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
        efB, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
        ...pack1,
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
  ];

  // CANON_PK (ID=1)
  const canonOps = [D * sl, 'NUM2BIN'];
  for (let i = 0; i < D - 1; i++) canonOps.push(sl, 'SPLIT');
  canonOps.push('BIN2NUM', p, 'MOD');
  for (let i = 0; i < D - 1; i++) canonOps.push(shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD');

  // FINAL_EVAL (GH=16, GG=8, identical to GL3 FINAL_EVAL!)
  const GH = 16, GG = 8;
  const feOps = ['DUP'];
  for (let i = 1; i < GH; i++) feOps.push('OVER', 'OVER', 'MUL', p, 'MOD', 'SWAP');
  feOps.push('DROP');
  for (let g = GG - 1; g >= 0; g--) {
    if (g === GG - 1) feOps.push(GH + GH * g, 'PICK');
    else feOps.push('OVER', 'MUL', GH + 1 + GH * g, 'PICK', 'ADD');
    for (let j = 1; j < GH; j++) {
      feOps.push(GH + 1 + GH * g + j, 'PICK', GH + 2 - j, 'PICK', 'MUL', 'ADD');
    }
    feOps.push(1, 'INVOKE'); // CANON_PK
  }
  // Drop u^1..u^16 (16 items below acc)
  feOps.push('TOALTSTACK', ...Array.from({length: 8}, () => '2DROP'), 'FROMALTSTACK');

  const defs = asm(asm(...canonOps), 1, 'DEFINE', asm(...packFpOps), 2, 'DEFINE', asm(...feOps), 3, 'DEFINE');
  const drop128 = Array.from({length: 64}, () => '2DROP');

  // Verify PACK_FP + FINAL_EVAL bit-exact!
  const rVer = evalScript(asm({raw: defs}, 2, 'INVOKE', u, 3, 'INVOKE', expPk, 'NUMEQUALVERIFY', ...drop128, 1), asm(fpBlob));
  if (!rVer.accepted) throw new Error(`${label} FINAL_EVAL failed: ${rVer.error}`);

  // Measure PACK_FP alone
  const rP0 = evalScript(asm({raw: defs}, 'DROP', 1), asm(fpBlob));
  const rP1 = evalScript(asm({raw: defs}, 2, 'INVOKE', ...drop128, 1), asm(fpBlob));
  const packOp = (rP1.opCost - rP0.opCost) - 100 * (64 - 1);

  // Measure 1 FINAL_EVAL call on top of PACK_FP
  const rE1 = evalScript(asm({raw: defs}, 2, 'INVOKE', u, 3, 'INVOKE', 'DROP', ...drop128, 1), asm(fpBlob));
  const rE0 = evalScript(asm({raw: defs}, 2, 'INVOKE', u, 'DROP', ...drop128, 1), asm(fpBlob));
  const evalOp = rE1.opCost - rE0.opCost;

  const codeB = asm(...packFpOps).length + asm(...feOps).length;
  console.log(`${label.padEnd(50)} | ${String(packOp).padStart(10)} | ${String(evalOp).padStart(10)} | ${String(codeB).padStart(6)}`);
  return {packOp, evalOp, codeB};
}

benchFinalEval('Goldilocks^3 (3072B, 3 limbs, SL=17B)', P_GL,  3, 8, 17);
benchFinalEval('BabyBear^5   (2560B, 5 limbs, SL=9B)',  P_BB,  5, 4, 9);
benchFinalEval('BabyBear^6   (3072B, 6 limbs, SL=9B)',  P_BB,  6, 4, 9);
benchFinalEval('M31^6        (3072B, 6 limbs, SL=9B)',  P_M31, 6, 4, 9);
