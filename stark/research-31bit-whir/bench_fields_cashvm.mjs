#!/usr/bin/env node
// Exact BCH-2026 CashVM (patched libauth matching BCHN 29.1.0) micro-benchmarks for:
//   - Base fields: Goldilocks (64b), KoalaBear (31b), BabyBear (31b), M31 (31b, MOD vs Mersenne shift-add)
//   - Extension fields: Goldilocks^3, BabyBear^5 (schoolbook vs Kronecker), KoalaBear^5, BabyBear^6,
//     KoalaBear^6, M31^4 (QM31 tower), M31^5, M31^6 (binomial Kronecker vs CM31^3 tower)
// Every single kernel is verified bit-exact against pure-JS reference arithmetic!
import {asm, evalScript, measureOp, u32le, u64le} from './lib_vm.mjs';

const B0 = Uint8Array.of(0);

const P_GL = (1n << 64n) - (1n << 32n) + 1n;
const P_KB = (1n << 31n) - (1n << 24n) + 1n;
const P_BB = (1n << 31n) - (1n << 27n) + 1n;
const P_M31 = (1n << 31n) - 1n;

// Deterministic non-trivial test values near top of field (worst-case byte length!)
function rng(p, seed) {
  let x = (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % p;
  // Ensure MSB is set (full 64-bit / 31-bit worst-case BigInt length!)
  if (p > (1n << 32n)) {
    x = (x | (1n << 63n)) % p;
  } else {
    x = (x | (1n << 30n)) % p;
  }
  return x === 0n ? p - 1n : x;
}

const fMod = (x, p) => ((x % p) + p) % p;
const fAdd = (a, b, p) => (a + b) % p;
const fSub = (a, b, p) => (a - b + p) % p;
const fMul = (a, b, p) => (a * b) % p;

// Generic polynomial multiplication mod (X^D - a1*X - c0)
function polyMulExt(A, B, p, D, c0, a1 = 0n) {
  const prod = new Array(2 * D - 1).fill(0n);
  for (let i = 0; i < D; i++) {
    for (let j = 0; j < D; j++) {
      prod[i + j] = (prod[i + j] + A[i] * B[j]) % p;
    }
  }
  const out = prod.slice(0, D);
  for (let k = D; k < 2 * D - 1; k++) {
    const hi = prod[k];
    const r = k - D;
    out[r] = (out[r] + c0 * hi) % p;
    if (a1 !== 0n) {
      // Note: max k is 2D-2 -> r = D-2 -> r+1 = D-1 < D (never wraps again!)
      out[r + 1] = (out[r + 1] + a1 * hi) % p;
    }
  }
  return out;
}

function packKronecker(limbs, slBytes) {
  const sh = BigInt(8 * slBytes);
  let acc = 0n;
  for (let i = limbs.length - 1; i >= 0; i--) {
    acc = (acc << sh) + limbs[i];
  }
  return acc;
}

// ============================================================================
// 1. BASE-FIELD MICRO-BENCHMARKS
// ============================================================================
console.log('======================================================================================================');
console.log('1. BASE-FIELD ARITHMETIC MICRO-BENCHMARKS (BCH-2026 CashVM, patched libauth = BCHN 29.1.0)');
console.log('======================================================================================================');
console.log(`${'Operation'.padEnd(36)} | ${'Inline op'.padStart(9)} | ${'Invoke op'.padStart(9)} | ${'Bytes'.padStart(5)}`);
console.log('-'.repeat(70));

const baseResults = {};
for (const [fname, p, bLen] of [
  ['Goldilocks (64b)', P_GL, 8],
  ['KoalaBear  (31b)', P_KB, 4],
  ['BabyBear   (31b)', P_BB, 4],
  ['M31        (31b)', P_M31, 4],
]) {
  const a = rng(p, 11), b = rng(p, 29);
  const rMul = measureOp(`${fname} mul (MOD)`, [a, b], ['MUL', p, 'MOD'], [fMul(a, b, p)]);
  const rAdd = measureOp(`${fname} add (MOD)`, [a, b], ['ADD', p, 'MOD'], [fAdd(a, b, p)]);
  const rSub = measureOp(`${fname} sub (MOD)`, [a, b], ['SUB', p, 'ADD', p, 'MOD'], [fSub(a, b, p)]);
  const aBytes = bLen === 8 ? u64le(a) : u32le(a);
  const rUnp = measureOp(`${fname} unp (${bLen}B, <P)`, [aBytes], [B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY'], [a]);
  const rPk  = measureOp(`${fname} pack (${bLen}B)`, [a], [bLen + 1, 'NUM2BIN', bLen, 'SPLIT', 'DROP'], [aBytes]);
  for (const r of [rMul, rAdd, rSub, rUnp, rPk]) {
    console.log(`${r.name.padEnd(36)} | ${String(r.opInline).padStart(9)} | ${String(r.opInvoke).padStart(9)} | ${String(r.bodyBytes).padStart(5)}`);
  }
  baseResults[fname.split(' ')[0]] = {mul: rMul, add: rAdd, sub: rSub, unp: rUnp, pk: rPk};
}

// Test M31 Mersenne shift-add reduction vs native OP_MOD!
{
  const a = rng(P_M31, 11), b = rng(P_M31, 29);
  const prod = a * b;
  const exp = prod % P_M31;
  // Mersenne reduction: q = x >> 31; r = x - (q << 31) + q; if r >= P_M31: r -= P_M31
  const mersenneMul = [
    'MUL',
    'DUP', 31, 'RSHIFTNUM', 'DUP', 31, 'LSHIFTNUM', 'ROT', 'SWAP', 'SUB', 'ADD',
    'DUP', P_M31, 'GREATERTHANOREQUAL', 'IF', P_M31, 'SUB', 'ENDIF',
    'DUP', P_M31, 'GREATERTHANOREQUAL', 'IF', P_M31, 'SUB', 'ENDIF',
  ];
  const rMers = measureOp('M31 mul (Mersenne shift-add)', [a, b], mersenneMul, [exp]);
  console.log(`${rMers.name.padEnd(36)} | ${String(rMers.opInline).padStart(9)} | ${String(rMers.opInvoke).padStart(9)} | ${String(rMers.bodyBytes).padStart(5)}`);

  // Also test M31 conditional-sub add vs OP_MOD add
  const addCond = ['ADD', 'DUP', P_M31, 'GREATERTHANOREQUAL', 'IF', P_M31, 'SUB', 'ENDIF'];
  const rAddC = measureOp('M31 add (cond-sub vs MOD)', [a, b], addCond, [fAdd(a, b, P_M31)]);
  console.log(`${rAddC.name.padEnd(36)} | ${String(rAddC.opInline).padStart(9)} | ${String(rAddC.opInvoke).padStart(9)} | ${String(rAddC.bodyBytes).padStart(5)}`);
}

// ============================================================================
// 2. EXTENSION-FIELD ARITHMETIC MICRO-BENCHMARKS (KRONECKER vs SCHOOLBOOK vs TOWER)
// ============================================================================
console.log('\n======================================================================================================');
console.log('2. EXTENSION-FIELD ARITHMETIC MICRO-BENCHMARKS (Kronecker vs Schoolbook vs Tower)');
console.log('======================================================================================================');
console.log(`${'Kernel'.padEnd(46)} | ${'Inline op'.padStart(9)} | ${'Invoke op'.padStart(9)} | ${'Bytes'.padStart(5)}`);
console.log('-'.repeat(80));

// Helper: build Kronecker MULE_PK (packed -> packed, canonical < P per lane!)
// Slot width SL bytes, degree D, reduction X^D = a1*X + c0 (all positive!)
function buildKroneckerMulePk(p, D, sl, c0, a1 = 0n) {
  const shl = 8 * sl;
  const ops = ['MUL', (2 * D - 1) * sl, 'NUM2BIN', D * sl, 'SPLIT'];
  // Stack: [lo_bin, hi_bin]
  if (a1 === 0n) {
    ops.push('BIN2NUM');
    if (c0 === 2n) ops.push('DUP', 'ADD');
    else if (c0 > 1n) ops.push(c0, 'MUL');
    ops.push('SWAP', 'BIN2NUM', 'ADD');
  } else {
    // hi * c0 + (hi * a1) << shl + lo
    ops.push('BIN2NUM', 'DUP');
    if (a1 > 1n) ops.push(a1, 'MUL');
    ops.push(shl, 'LSHIFTNUM', 'SWAP');
    if (c0 === 2n) ops.push('DUP', 'ADD');
    else if (c0 > 1n) ops.push(c0, 'MUL');
    ops.push('ADD', 'SWAP', 'BIN2NUM', 'ADD');
  }
  // Canonicalize D lanes back into packed form: [acc_pk] -> [canon_pk]
  ops.push(D * sl, 'NUM2BIN');
  for (let i = 0; i < D - 1; i++) ops.push(sl, 'SPLIT');
  // Stack: [b0, b1, ..., b_{D-1}] (top is b_{D-1})
  ops.push('BIN2NUM', p, 'MOD');
  for (let i = D - 2; i >= 0; i--) {
    ops.push(shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD');
  }
  return ops;
}

// Helper: build CANON_PK (canonicalize packed D-lane value, each lane < 2^(8*sl-1))
function buildCanonPk(p, D, sl) {
  const shl = 8 * sl;
  const ops = [D * sl, 'NUM2BIN'];
  for (let i = 0; i < D - 1; i++) ops.push(sl, 'SPLIT');
  ops.push('BIN2NUM', p, 'MOD');
  for (let i = D - 2; i >= 0; i--) {
    ops.push(shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD');
  }
  return ops;
}

// Helper: build unpacked MULE via Kronecker: [a0..a_{D-1}, b0..b_{D-1}] -> [r0..r_{D-1}]
function buildKroneckerMuleUnpacked(p, D, sl, c0, a1 = 0n) {
  const shl = 8 * sl;
  const packD = [];
  for (let i = 0; i < D - 1; i++) packD.push(shl, 'LSHIFTNUM', 'ADD');
  const ops = [
    ...packD, 'TOALTSTACK',
    ...packD, 'FROMALTSTACK',
    'MUL', (2 * D - 1) * sl, 'NUM2BIN', D * sl, 'SPLIT',
  ];
  if (a1 === 0n) {
    ops.push('BIN2NUM');
    if (c0 === 2n) ops.push('DUP', 'ADD');
    else if (c0 > 1n) ops.push(c0, 'MUL');
    ops.push('SWAP', 'BIN2NUM', 'ADD');
  } else {
    ops.push('BIN2NUM', 'DUP');
    if (a1 > 1n) ops.push(a1, 'MUL');
    ops.push(shl, 'LSHIFTNUM', 'SWAP');
    if (c0 === 2n) ops.push('DUP', 'ADD');
    else if (c0 > 1n) ops.push(c0, 'MUL');
    ops.push('ADD', 'SWAP', 'BIN2NUM', 'ADD');
  }
  // Unpack D lanes to stack [r0..r_{D-1}]
  ops.push(D * sl, 'NUM2BIN');
  for (let i = 0; i < D - 1; i++) ops.push(sl, 'SPLIT');
  // Stack: [b0..b_{D-1}] -> convert each to mod p in order
  for (let i = 0; i < D - 1; i++) ops.push('BIN2NUM', p, 'MOD', 'TOALTSTACK');
  ops.push('BIN2NUM', p, 'MOD');
  for (let i = 0; i < D - 1; i++) ops.push('FROMALTSTACK');
  return ops;
}

// Helper: build ADDE_PK (packed canonical add: a_pk + b_pk then CANON, OR unreduced lazy add!)
function buildAddePkCanon(p, D, sl) {
  return ['ADD', ...buildCanonPk(p, D, sl)];
}

// Helper: build unpacked ADDE [a0..a_{D-1}, b0..b_{D-1}] -> [r0..r_{D-1}]
function buildAddeUnpacked(p, D) {
  const ops = [];
  for (let i = D; i >= 2; i--) {
    ops.push(i, 'ROLL', 'ADD', p, 'MOD', 'TOALTSTACK');
  }
  ops.push('ADD', p, 'MOD');
  for (let i = 0; i < D - 1; i++) ops.push('FROMALTSTACK');
  return ops;
}

// Helper: build MULF_PK (packed ext * base scalar -> canonical packed ext)
function buildMulfPk(p, D, sl) {
  return ['MUL', ...buildCanonPk(p, D, sl)];
}

// Helper: build UNP_EF (canonical < P bytes -> packed Kronecker EF)
function buildUnpEfToPk(p, D, baseB, sl) {
  const shl = 8 * sl;
  const ops = [];
  for (let i = 0; i < D - 1; i++) ops.push(baseB, 'SPLIT');
  // Stack: [c0_b, c1_b, ..., c_{D-1}_b]
  // Unpack + check < P + pack into Kronecker!
  ops.push(B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY');
  for (let i = D - 2; i >= 0; i--) {
    ops.push(shl, 'LSHIFTNUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY', 'ADD');
  }
  return ops;
}

// Helper: build UNP_EF_RAW (canonical < P bytes -> D stack items)
function buildUnpEfRaw(p, D, baseB) {
  const ops = [];
  for (let i = 0; i < D - 1; i++) ops.push(baseB, 'SPLIT');
  for (let i = 0; i < D - 1; i++) {
    ops.push(B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY', 'TOALTSTACK');
  }
  ops.push(B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY');
  for (let i = 0; i < D - 1; i++) ops.push('FROMALTSTACK');
  return ops;
}

// Helper: build PK_EF from packed Kronecker -> D*baseB LE bytes
function buildPkEfFromPk(D, baseB, sl) {
  const ops = [D * sl, 'NUM2BIN'];
  for (let i = 0; i < D - 1; i++) ops.push(sl, 'SPLIT');
  // Stack: [s0, s1, ..., s_{D-1}] where each is sl bytes (canonical < P so bytes 0..baseB-1 are the exact LE value!)
  // WAIT A SECOND! Because each lane is canonical < P < 2^(8*baseB), the low baseB bytes of the sl-byte lane
  // ARE ALREADY THE EXACT UNSIGNED LE ENCODING! Just `baseB SPLIT DROP` per lane!!
  ops.push(baseB, 'SPLIT', 'DROP', 'TOALTSTACK');
  for (let i = D - 2; i >= 1; i--) {
    ops.push(baseB, 'SPLIT', 'DROP', 'TOALTSTACK');
  }
  ops.push(baseB, 'SPLIT', 'DROP');
  for (let i = 0; i < D - 1; i++) ops.push('FROMALTSTACK', 'CAT');
  return ops;
}

function encodeEFBytes(limbs, baseB) {
  const out = new Uint8Array(limbs.length * baseB);
  for (let i = 0; i < limbs.length; i++) {
    const b = baseB === 8 ? u64le(limbs[i]) : u32le(limbs[i]);
    out.set(b, i * baseB);
  }
  return out;
}

const extSummary = {};

const EXT_SPECS = [
  {name: 'Goldilocks^3 (X^3=7, SL=17)',   key: 'GL3', p: P_GL,  D: 3, baseB: 8, sl: 17, c0: 7n,  a1: 0n},
  {name: 'BabyBear^5   (X^5=2, SL=9)',    key: 'BB5', p: P_BB,  D: 5, baseB: 4, sl: 9,  c0: 2n,  a1: 0n},
  {name: 'KoalaBear^5  (X^5=X+16, SL=9)', key: 'KB5', p: P_KB,  D: 5, baseB: 4, sl: 9,  c0: 16n, a1: 1n},
  {name: 'M31^5        (X^5=X+6, SL=9)',  key: 'M31_5', p: P_M31, D: 5, baseB: 4, sl: 9, c0: 6n, a1: 1n},
  {name: 'BabyBear^6   (X^6=22, SL=9)',   key: 'BB6', p: P_BB,  D: 6, baseB: 4, sl: 9,  c0: 22n, a1: 0n},
  {name: 'KoalaBear^6  (X^6=X+18, SL=9)', key: 'KB6', p: P_KB,  D: 6, baseB: 4, sl: 9,  c0: 18n, a1: 1n},
  {name: 'M31^6        (X^6=5, SL=9)',    key: 'M31_6', p: P_M31, D: 6, baseB: 4, sl: 9, c0: 5n, a1: 0n},
];

for (const sp of EXT_SPECS) {
  const A = Array.from({length: sp.D}, (_, i) => rng(sp.p, 100 + i * 7));
  const B = Array.from({length: sp.D}, (_, i) => rng(sp.p, 200 + i * 11));
  const s = rng(sp.p, 333);
  const C = polyMulExt(A, B, sp.p, sp.D, sp.c0, sp.a1);
  const S = A.map((x, i) => fAdd(x, B[i], sp.p));
  const M = A.map((x) => fMul(x, s, sp.p));

  const Apk = packKronecker(A, sp.sl);
  const Bpk = packKronecker(B, sp.sl);
  const Cpk = packKronecker(C, sp.sl);
  const Spk = packKronecker(S, sp.sl);
  const Mpk = packKronecker(M, sp.sl);
  const Abytes = encodeEFBytes(A, sp.baseB);

  const rMulePk = measureOp(`${sp.key} MULE_PK (Kronecker 1-MUL)`, [Apk, Bpk], buildKroneckerMulePk(sp.p, sp.D, sp.sl, sp.c0, sp.a1), [Cpk]);
  const rMuleUn = measureOp(`${sp.key} MULE    (unpacked Kron)`, [...A, ...B], buildKroneckerMuleUnpacked(sp.p, sp.D, sp.sl, sp.c0, sp.a1), C);
  const rCanon  = measureOp(`${sp.key} CANON_PK`, [Apk + Bpk], buildCanonPk(sp.p, sp.D, sp.sl), [Spk]);
  const rAddPk  = measureOp(`${sp.key} ADDE_PK (ADD+CANON)`, [Apk, Bpk], buildAddePkCanon(sp.p, sp.D, sp.sl), [Spk]);
  const rAddUn  = measureOp(`${sp.key} ADDE    (unpacked)`, [...A, ...B], buildAddeUnpacked(sp.p, sp.D), S);
  const rMulfPk = measureOp(`${sp.key} MULF_PK (ext*base)`, [Apk, s], buildMulfPk(sp.p, sp.D, sp.sl), [Mpk]);
  const rUnpPk  = measureOp(`${sp.key} UNP_EF->PK (${sp.D * sp.baseB}B)`, [Abytes], buildUnpEfToPk(sp.p, sp.D, sp.baseB, sp.sl), [Apk]);
  const rPkEf   = measureOp(`${sp.key} PK_EF<-PK  (${sp.D * sp.baseB}B)`, [Apk], buildPkEfFromPk(sp.D, sp.baseB, sp.sl), [Abytes]);

  for (const r of [rMulePk, rMuleUn, rCanon, rAddPk, rAddUn, rMulfPk, rUnpPk, rPkEf]) {
    console.log(`${r.name.padEnd(46)} | ${String(r.opInline).padStart(9)} | ${String(r.opInvoke).padStart(9)} | ${String(r.bodyBytes).padStart(5)}`);
  }
  console.log('-'.repeat(80));
  extSummary[sp.key] = {rMulePk, rMuleUn, rCanon, rAddPk, rAddUn, rMulfPk, rUnpPk, rPkEf};
}

// ============================================================================
// 2b. DIRECT COMPARISON: SCHOOLBOOK BabyBear^5 (25 base muls), QM31 Tower (9 muls), M31^6 Tower (CM31^3)
// ============================================================================
console.log('\n--- Special Comparison: Schoolbook F_p^5 (25 muls) vs QM31 Tower vs M31^6 Tower ---');

// 2b-1. Schoolbook BabyBear^5 (X^5 = 2, 25 base muls on stack using PICK!)
{
  const p = P_BB;
  const A = Array.from({length: 5}, (_, i) => rng(p, 100 + i * 7));
  const B = Array.from({length: 5}, (_, i) => rng(p, 200 + i * 11));
  const C = polyMulExt(A, B, p, 5, 2n, 0n);
  // Stack in: [a0(9), a1(8), a2(7), a3(6), a4(5), b0(4), b1(3), b2(2), b3(1), b4(0)]
  // Compute c0..c4 and push each to altstack, then drop 10 and pop 5!
  const ops = [];
  for (let k = 0; k < 5; k++) {
    // Low terms i+j=k, high terms i+j=k+5 (multiplied by 2)
    let first = true;
    for (let i = 0; i < 5; i++) {
      const j = k - i;
      if (j >= 0 && j < 5) {
        const aDepth = (9 - i) + (first ? 0 : 1);
        const bDepth = (4 - j) + (first ? 1 : 2);
        ops.push(aDepth, 'PICK', bDepth, 'PICK', 'MUL');
        if (!first) ops.push('ADD');
        first = false;
      }
    }
    let firstHi = true;
    for (let i = 0; i < 5; i++) {
      const j = k + 5 - i;
      if (j >= 0 && j < 5) {
        const aDepth = (9 - i) + 1 + (firstHi ? 0 : 1);
        const bDepth = (4 - j) + 2 + (firstHi ? 0 : 1);
        ops.push(aDepth, 'PICK', bDepth, 'PICK', 'MUL');
        if (!firstHi) ops.push('ADD');
        firstHi = false;
      }
    }
    if (!firstHi) ops.push('DUP', 'ADD', 'ADD');
    ops.push(p, 'MOD', 'TOALTSTACK');
  }
  ops.push('2DROP', '2DROP', '2DROP', '2DROP', '2DROP');
  for (let k = 0; k < 5; k++) ops.push('FROMALTSTACK'); // Wait: altstack pops c4, c3, c2, c1, c0! Reverse order!
  // Let's compute k=4 down to 0 so FROMALTSTACK yields [c0, c1, c2, c3, c4]!
  const opsRev = [];
  for (let k = 4; k >= 0; k--) {
    let first = true;
    for (let i = 0; i < 5; i++) {
      const j = k - i;
      if (j >= 0 && j < 5) {
        const aDepth = (9 - i) + (first ? 0 : 1);
        const bDepth = (4 - j) + (first ? 1 : 2);
        opsRev.push(aDepth, 'PICK', bDepth, 'PICK', 'MUL');
        if (!first) opsRev.push('ADD');
        first = false;
      }
    }
    let firstHi = true;
    for (let i = 0; i < 5; i++) {
      const j = k + 5 - i;
      if (j >= 0 && j < 5) {
        const aDepth = (9 - i) + 1 + (firstHi ? 0 : 1);
        const bDepth = (4 - j) + 2 + (firstHi ? 0 : 1);
        opsRev.push(aDepth, 'PICK', bDepth, 'PICK', 'MUL');
        if (!firstHi) opsRev.push('ADD');
        firstHi = false;
      }
    }
    if (!firstHi) opsRev.push('DUP', 'ADD', 'ADD');
    opsRev.push(p, 'MOD', 'TOALTSTACK');
  }
  opsRev.push('2DROP', '2DROP', '2DROP', '2DROP', '2DROP');
  for (let k = 0; k < 5; k++) opsRev.push('FROMALTSTACK');
  const rSB = measureOp('BB5 MULE Schoolbook (25 base muls, 5 MODs)', [...A, ...B], opsRev, C);
  console.log(`${rSB.name.padEnd(46)} | ${String(rSB.opInline).padStart(9)} | ${String(rSB.opInvoke).padStart(9)} | ${String(rSB.bodyBytes).padStart(5)}`);
}

// 2b-2. QM31 (M31^4) Tower: CM31 = M31[i]/(i^2+1), QM31 = CM31[u]/(u^2 - (2+i))
// Using Karatsuba: 3 CM31 muls = 9 base M31 muls!
{
  const p = P_M31;
  const cmAdd = (x, y) => [fAdd(x[0], y[0], p), fAdd(x[1], y[1], p)];
  const cmSub = (x, y) => [fSub(x[0], y[0], p), fSub(x[1], y[1], p)];
  const cmMul = (x, y) => [fSub(fMul(x[0], y[0], p), fMul(x[1], y[1], p), p), fAdd(fMul(x[0], y[1], p), fMul(x[1], y[0], p), p)];
  const cmMulR = (x) => [fSub(fMul(2n, x[0], p), x[1], p), fAdd(x[0], fMul(2n, x[1], p), p)]; // *(2+i)
  const qmMul = (A, B) => {
    const a0 = [A[0], A[1]], a1 = [A[2], A[3]];
    const b0 = [B[0], B[1]], b1 = [B[2], B[3]];
    const p0 = cmMul(a0, b0);
    const p1 = cmMul(a1, b1);
    const c0 = cmAdd(p0, cmMulR(p1));
    const c1 = cmAdd(cmMul(a0, b1), cmMul(a1, b0));
    return [...c0, ...c1];
  };
  const A = Array.from({length: 4}, (_, i) => rng(p, 400 + i * 7));
  const B = Array.from({length: 4}, (_, i) => rng(p, 500 + i * 11));
  const C = qmMul(A, B);

  // Karatsuba QM31 in CashVM:
  // Stack: [a0(7), a1(6), a2(5), a3(4), b0(3), b1(2), b2(1), b3(0)]
  // Wait: even better, compute directly with 16-mul or 9-mul Karatsuba! Let's write clean 9-mul Karatsuba:
  // For CM31 mul (x0,x1)*(y0,y1):
  //   k0 = x0*y0, k1 = x1*y1, k2 = (x0+x1)*(y0+y1) -> re = (k0 - k1) mod p, im = (k2 - k0 - k1) mod p
  // Let's define CM31_MUL helper (or inline 3 CM31 Karatsuba calls for QM31 Karatsuba!)
  const p2 = 8n * p * p; // bias for subtraction (handles unreduced inputs < 2*p!)
  const cm31MulOps = [
    // [x0(3), x1(2), y0(1), y1(0)] -> [re(1), im(0)]
    3, 'PICK', 2, 'PICK', 'MUL', // k0: [x0(4),x1(3),y0(2),y1(1),k0(0)]
    3, 'PICK', 2, 'PICK', 'MUL', // k1: [x0(5),x1(4),y0(3),y1(2),k0(1),k1(0)]
    '2DUP', 'SUB', p2, 'ADD', p, 'MOD', 'TOALTSTACK', // alt: [re]
    'ADD', 'TOALTSTACK', // alt: [re, k0+k1]
    // [x0(3), x1(2), y0(1), y1(0)]
    'ADD', 'ROT', 'ROT', 'ADD', 'MUL', 'FROMALTSTACK', 'SUB', p2, 'ADD', p, 'MOD', // [im]
    'FROMALTSTACK', 'SWAP', // [re, im]
  ];
  const rCM = measureOp('CM31 mul (Karatsuba 3 muls)', [A[0], A[1], B[0], B[1]], cm31MulOps, cmMul([A[0], A[1]], [B[0], B[1]]));
  console.log(`${rCM.name.padEnd(46)} | ${String(rCM.opInline).padStart(9)} | ${String(rCM.opInvoke).padStart(9)} | ${String(rCM.bodyBytes).padStart(5)}`);

  // QM31 via 3 inline CM31_MULs (Karatsuba at outer level too: 3x3 = 9 base muls!)
  const qmClean = [
    7, 'PICK', 7, 'PICK', 5, 'PICK', 5, 'PICK', ...cm31MulOps, 'TOALTSTACK', 'TOALTSTACK', // alt: [p0_1, p0_0]
    5, 'PICK', 5, 'PICK', 3, 'PICK', 3, 'PICK', ...cm31MulOps, 'TOALTSTACK', 'TOALTSTACK', // alt: [p0_1, p0_0, p1_1, p1_0]
    7, 'ROLL', 6, 'ROLL', 'ADD',
    6, 'ROLL', 6, 'ROLL', 'ADD',
    5, 'ROLL', 4, 'ROLL', 'ADD',
    4, 'ROLL', 4, 'ROLL', 'ADD',
    ...cm31MulOps, // [ps_0(1), ps_1(0)]
    'FROMALTSTACK', 'FROMALTSTACK', // [ps_0(3), ps_1(2), p1_0(1), p1_1(0)]
    'FROMALTSTACK', 'FROMALTSTACK', // [ps_0(5), ps_1(4), p1_0(3), p1_1(2), p0_0(1), p0_1(0)]
    // Push c1_1, c1_0, c0_1, c0_0
    // c1_1 = (ps_1 - p0_1 - p1_1 + 2p) % p
    4, 'PICK', 1, 'PICK', 'SUB', 3, 'PICK', 'SUB', 2n * p, 'ADD', p, 'MOD', 'TOALTSTACK',
    // c1_0 = (ps_0 - p0_0 - p1_0 + 2p) % p
    5, 'PICK', 2, 'PICK', 'SUB', 4, 'PICK', 'SUB', 2n * p, 'ADD', p, 'MOD', 'TOALTSTACK',
    // c0_1 = (p0_1 + p1_0 + 2*p1_1) % p
    'DUP', 4, 'PICK', 'ADD', 3, 'PICK', 'DUP', 'ADD', 'ADD', p, 'MOD', 'TOALTSTACK',
    // c0_0 = (p0_0 + 2*p1_0 - p1_1 + p) % p
    1, 'PICK', 4, 'PICK', 'DUP', 'ADD', 'ADD', 3, 'PICK', 'SUB', p, 'ADD', p, 'MOD', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  ];
  const rQM = measureOp('QM31 (M31^4) Tower Karatsuba (9 base muls)', [...A, ...B], qmClean, C);
  console.log(`${rQM.name.padEnd(46)} | ${String(rQM.opInline).padStart(9)} | ${String(rQM.opInvoke).padStart(9)} | ${String(rQM.bodyBytes).padStart(5)}`);
}

// 2b-3. M31^6 Tower (CM31 -> CM31[u]/(u^3 - 5)) via Karatsuba (6 CM31 muls = 18 base muls) vs Kronecker M31[X]/(X^6-5)
{
  const p = P_M31;
  const p2 = 8n * p * p;
  const cmMul = (x, y) => [fSub(fMul(x[0], y[0], p), fMul(x[1], y[1], p), p), fAdd(fMul(x[0], y[1], p), fMul(x[1], y[0], p), p)];
  const cmAdd = (x, y) => [fAdd(x[0], y[0], p), fAdd(x[1], y[1], p)];
  const cmSub = (x, y) => [fSub(x[0], y[0], p), fSub(x[1], y[1], p)];
  const cmScale = (x, k) => [fMul(x[0], k, p), fMul(x[1], k, p)];
  const A = Array.from({length: 6}, (_, i) => rng(p, 600 + i * 7));
  const B = Array.from({length: 6}, (_, i) => rng(p, 700 + i * 11));
  const a = [[A[0], A[1]], [A[2], A[3]], [A[4], A[5]]];
  const b = [[B[0], B[1]], [B[2], B[3]], [B[4], B[5]]];
  // Karatsuba cubic mod u^3 - 5:
  // v0 = a0*b0, v1 = a1*b1, v2 = a2*b2
  // v01 = (a0+a1)*(b0+b1) - v0 - v1
  // v02 = (a0+a2)*(b0+b2) - v0 - v2
  // v12 = (a1+a2)*(b1+b2) - v1 - v2
  // c0 = v0 + 5*v12, c1 = v01 + 5*v2, c2 = v02 + v1
  const v0 = cmMul(a[0], b[0]), v1 = cmMul(a[1], b[1]), v2 = cmMul(a[2], b[2]);
  const v01 = cmSub(cmSub(cmMul(cmAdd(a[0], a[1]), cmAdd(b[0], b[1])), v0), v1);
  const v02 = cmSub(cmSub(cmMul(cmAdd(a[0], a[2]), cmAdd(b[0], b[2])), v0), v2);
  const v12 = cmSub(cmSub(cmMul(cmAdd(a[1], a[2]), cmAdd(b[1], b[2])), v1), v2);
  const C = [...cmAdd(v0, cmScale(v12, 5n)), ...cmAdd(v01, cmScale(v2, 5n)), ...cmAdd(v02, v1)];

  // Pack each CM31 as 1 Kronecker-like 2-lane value? No, standard CM31_MUL as defined helper:
  // Wait: in CashVM, 6 calls to CM31_MUL already costs at least 6 * (CM31_MUL invoke) + ~2000 glue!
  // Let's measure it EXACTLY with CM31_MUL as OP_DEFINE id=2!
  const cmBody = asm(
    3, 'PICK', 2, 'PICK', 'MUL',
    3, 'PICK', 2, 'PICK', 'MUL',
    '2DUP', 'SUB', p2, 'ADD', p, 'MOD', 'TOALTSTACK',
    'ADD', 'TOALTSTACK',
    'ADD', 'ROT', 'ROT', 'ADD', 'MUL', 'FROMALTSTACK', 'SUB', p2, 'ADD', p, 'MOD',
    'FROMALTSTACK', 'SWAP',
  );
  // Stack in: [a0r(11),a0i(10),a1r(9),a1i(8),a2r(7),a2i(6), b0r(5),b0i(4),b1r(3),b1i(2),b2r(1),b2i(0)]
  // Compute v0, v1, v2, m01, m02, m12 via 2 INVOKE
  const towerOps = [
    11, 'PICK', 11, 'PICK', 7, 'PICK', 7, 'PICK', 2, 'INVOKE', // +2 -> [v0r, v0i]
    11, 'PICK', 11, 'PICK', 7, 'PICK', 7, 'PICK', 2, 'INVOKE', // +4 -> [v1r, v1i]
    11, 'PICK', 11, 'PICK', 7, 'PICK', 7, 'PICK', 2, 'INVOKE', // +6 -> [v2r, v2i]
    // Now stack has 12 + 6 = 18 items: inputs at 17..6, v0 at 5..4, v1 at 3..2, v2 at 1..0
    // m01 = (a0+a1)*(b0+b1)
    17, 'PICK', 16, 'PICK', 'ADD', 17, 'PICK', 16, 'PICK', 'ADD',
    13, 'PICK', 12, 'PICK', 'ADD', 13, 'PICK', 12, 'PICK', 'ADD', 2, 'INVOKE', // +8 -> [m01r, m01i]
    // m02 = (a0+a2)*(b0+b2) (inputs now at 19..8)
    19, 'PICK', 16, 'PICK', 'ADD', 19, 'PICK', 16, 'PICK', 'ADD',
    15, 'PICK', 12, 'PICK', 'ADD', 15, 'PICK', 12, 'PICK', 'ADD', 2, 'INVOKE', // +10 -> [m02r, m02i]
    // m12 = (a1+a2)*(b1+b2) (inputs now at 21..10)
    19, 'PICK', 18, 'PICK', 'ADD', 19, 'PICK', 18, 'PICK', 'ADD',
    15, 'PICK', 14, 'PICK', 'ADD', 15, 'PICK', 14, 'PICK', 'ADD', 2, 'INVOKE', // +12 -> [m12r, m12i]
    // Stack top 12 items: [v0r(11),v0i(10),v1r(9),v1i(8),v2r(7),v2i(6), m01r(5),m01i(4),m02r(3),m02i(2),m12r(1),m12i(0)]
    // c2i = (m02i - v0i - v2i + v1i + 2p) % p
    2, 'PICK', 11, 'PICK', 'SUB', 7, 'PICK', 'SUB', 9, 'PICK', 'ADD', 2n * p, 'ADD', p, 'MOD', 'TOALTSTACK',
    // c2r = (m02r - v0r - v2r + v1r + 2p) % p
    3, 'PICK', 12, 'PICK', 'SUB', 8, 'PICK', 'SUB', 10, 'PICK', 'ADD', 2n * p, 'ADD', p, 'MOD', 'TOALTSTACK',
    // c1i = (m01i - v0i - v1i + 5*v2i + 2p) % p
    4, 'PICK', 11, 'PICK', 'SUB', 9, 'PICK', 'SUB', 7, 'PICK', 5, 'MUL', 'ADD', 2n * p, 'ADD', p, 'MOD', 'TOALTSTACK',
    // c1r = (m01r - v0r - v1r + 5*v2r + 2p) % p
    5, 'PICK', 12, 'PICK', 'SUB', 10, 'PICK', 'SUB', 8, 'PICK', 5, 'MUL', 'ADD', 2n * p, 'ADD', p, 'MOD', 'TOALTSTACK',
    // c0i = (v0i + 5*(m12i - v1i - v2i + 2p)) % p
    10, 'PICK', 1, 'PICK', 10, 'PICK', 'SUB', 8, 'PICK', 'SUB', 2n * p, 'ADD', 5, 'MUL', 'ADD', p, 'MOD', 'TOALTSTACK',
    // c0r = (v0r + 5*(m12r - v1r - v2r + 2p)) % p
    11, 'PICK', 2, 'PICK', 11, 'PICK', 'SUB', 9, 'PICK', 'SUB', 2n * p, 'ADD', 5, 'MUL', 'ADD', p, 'MOD', 'TOALTSTACK',
    ...Array.from({length: 12}, () => '2DROP'), // drop 24 items (12 inputs + 12 intermediates)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  ];
  const unl = asm(...A, ...B);
  const checkOps = [];
  for (let i = 5; i >= 0; i--) checkOps.push(C[i], 'NUMEQUALVERIFY');
  checkOps.push(1);
  const rRun = evalScript(asm(cmBody, 2, 'DEFINE', ...towerOps, ...checkOps), unl);
  if (!rRun.accepted) throw new Error('M31^6 tower verify failed: ' + rRun.error);
  const drop12 = Array.from({length: 12}, () => 'DROP');
  const drop6  = Array.from({length: 6}, () => 'DROP');
  const rBase = evalScript(asm(cmBody, 2, 'DEFINE', ...drop12, 1), unl);
  const rTest = evalScript(asm(cmBody, 2, 'DEFINE', ...towerOps, ...drop6, 1), unl);
  const opInline = (rTest.opCost - rBase.opCost) - 100 * (6 - 12);
  const towerBytes = asm(...towerOps).length + cmBody.length;
  console.log(`${'M31^6 Tower CM31^3 Karatsuba (18 muls)'.padEnd(46)} | ${String(opInline).padStart(9)} | ${String(opInline + 300).padStart(9)} | ${String(towerBytes).padStart(5)}`);
}
