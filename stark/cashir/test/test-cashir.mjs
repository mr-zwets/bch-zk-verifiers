// Comprehensive test of CashIR compiler on patched @bitauth/libauth BCH-2026 VM!
import {createHash} from 'node:crypto';
import {asm, P, SL, SHL, B_SLOT, goldilocksRotShift} from '../src/asm.mjs';
import {compileFn, compileModule, peephole} from '../src/compile.mjs';
import {evaluate, hasPatchedLibauth} from '../src/vm.mjs';
import {
  UNP_F, UNP_EF, PK_EF, ADDE, SUBE, MULF, CANON17, UNPK_SK,
  MULE_PK, SBOX7_PK, SBOX7_PK_INLINE, M4_PK, ME_PK, M4_INV35_PK,
  SC_DEG2_STEP, POSEIDON2_FULL_ROUND_4, POSEIDON2_FULL_ROUND_8,
  makeRotButterfly, OBS, SQZ_EF_PK, SC_DEG2_CASHIR,
} from '../kernels/whir_kernels.mjs';

const vmName = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
console.log(`CashIR test suite | VM=${vmName} (patchedLibauth=${hasPatchedLibauth})\n`);

// --- Pure JS Goldilocks / F_{p^3} reference helpers ---
const fMod = (a) => ((BigInt(a) % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;
const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(7n, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(7n, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
const efSbox7 = (x) => {
  const x2 = efMul(x, x);
  const x3 = efMul(x2, x);
  const x6 = efMul(x3, x3);
  return efMul(x6, x);
};
const pack17 = (e) => e[0] + e[1] * B_SLOT + e[2] * B_SLOT * B_SLOT;
const unpack17 = (pk) => [
  (pk % B_SLOT) % P,
  ((pk / B_SLOT) % B_SLOT) % P,
  ((pk / (B_SLOT * B_SLOT)) % B_SLOT) % P,
];
const u64le = (v) => {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v), true);
  return b;
};
const encodeEF = (e) => Uint8Array.from([...u64le(e[0]), ...u64le(e[1]), ...u64le(e[2])]);
const sha256 = (...cs) => {
  const h = createHash('sha256');
  for (const c of cs) h.update(c);
  return Uint8Array.from(h.digest());
};
const rngEF = (seed) => [
  (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(seed + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(seed + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];

function assertEval(label, compiled, unlockArgs, verifyTail) {
  const lock = Uint8Array.from([...compiled.bytecode, ...asm(...verifyTail)]);
  const unl = asm(...unlockArgs);
  const r = evaluate(vmName, lock, unl);
  if (!r.accepted) {
    console.error(`[FAIL] ${label}:`, r);
    console.error('  ops:', compiled.ops);
    process.exit(1);
  }
  console.log(
    `  [PASS] ${label.padEnd(24)} bytes=${String(compiled.stats.bytes).padStart(4)} B | ops=${String(compiled.stats.optOpCount).padStart(3)} (peep-${compiled.stats.peepholeEliminated}) | opCost=${r.opCost.toLocaleString().padStart(9)} | iters=${r.iters}`,
  );
  return r;
}

// 0. Peephole test: DUP SIZE NIP -> SIZE
{
  const p = peephole(['DUP', 'SIZE', 'NIP', 0, 'PICK', 1, 'ROLL', 'SWAP', 'ADD', 2, 'MUL']);
  const exp = ['SIZE', 'DUP', 'ADD', 'DUP', 'ADD'];
  if (JSON.stringify(p.ops) !== JSON.stringify(exp)) {
    throw new Error(`Peephole mismatch: got ${JSON.stringify(p.ops)}, expected ${JSON.stringify(exp)}`);
  }
  console.log(`  [PASS] peephole rules           DUP SIZE NIP -> SIZE, 2 MUL -> DUP ADD, etc. (eliminated=${p.eliminated})`);
}

// 1. UNP_F (canonical pass + non-canonical reject!)
{
  const c = compileFn(UNP_F);
  const v = 1234567890123456789n;
  assertEval('UNP_F (valid)', c, [u64le(v)], [v, 'NUMEQUALVERIFY', 1]);
  const bad = evaluate(vmName, Uint8Array.from([...c.bytecode, ...asm('DROP', 1)]), asm(u64le(P)));
  if (bad.accepted) throw new Error('UNP_F accepted non-canonical P!');
  console.log('  [PASS] UNP_F (reject >= P)      correctly rejected v == P');
}

// 2. UNP_EF (canonical pass + reject >= P)
{
  const c = compileFn(UNP_EF);
  const a = rngEF(11);
  assertEval('UNP_EF (valid)', c, [encodeEF(a)], [a[2], 'NUMEQUALVERIFY', a[1], 'NUMEQUALVERIFY', a[0], 'NUMEQUALVERIFY', 1]);
  const bad = evaluate(vmName, Uint8Array.from([...c.bytecode, ...asm('2DROP', 'DROP', 1)]), asm(encodeEF([a[0], P, a[2]])));
  if (bad.accepted) throw new Error('UNP_EF accepted non-canonical lane!');
  console.log('  [PASS] UNP_EF (reject >= P)     correctly rejected lane1 == P');
}

// 3. PK_EF, ADDE, SUBE, MULF
{
  const a = rngEF(21), b = rngEF(31), s = 98765432109876543n;
  assertEval('PK_EF', compileFn(PK_EF), [...a], [encodeEF(a), 'EQUALVERIFY', 1]);
  const sum = efAdd(a, b);
  assertEval('ADDE', compileFn(ADDE), [...a, ...b], [sum[2], 'NUMEQUALVERIFY', sum[1], 'NUMEQUALVERIFY', sum[0], 'NUMEQUALVERIFY', 1]);
  const diff = efSub(a, b);
  assertEval('SUBE', compileFn(SUBE), [...a, ...b], [diff[2], 'NUMEQUALVERIFY', diff[1], 'NUMEQUALVERIFY', diff[0], 'NUMEQUALVERIFY', 1]);
  const sc = efScale(a, s);
  assertEval('MULF', compileFn(MULF), [...a, s], [sc[2], 'NUMEQUALVERIFY', sc[1], 'NUMEQUALVERIFY', sc[0], 'NUMEQUALVERIFY', 1]);
}

// 4. CANON17, UNPK_SK, MULE_PK, SBOX7_PK_INLINE
{
  const a = rngEF(41), b = rngEF(51);
  const aPk = pack17(a), bPk = pack17(b);
  assertEval('CANON17', compileFn(CANON17), [aPk + 7n * pack17([P, P, P])], [aPk, 'NUMEQUALVERIFY', 1]);
  assertEval('UNPK_SK', compileFn(UNPK_SK), [aPk], [a[2], 'NUMEQUALVERIFY', a[1], 'NUMEQUALVERIFY', a[0], 'NUMEQUALVERIFY', 1]);
  const prod = efMul(a, b);
  assertEval('MULE_PK', compileFn(MULE_PK), [aPk, bPk], [pack17(prod), 'NUMEQUALVERIFY', 1]);
  const s7 = efSbox7(a);
  assertEval('SBOX7_PK_INLINE', compileFn(SBOX7_PK_INLINE), [aPk], [pack17(s7), 'NUMEQUALVERIFY', 1]);
}

// 5. M4_PK & M4_INV35_PK (verify M4_INV35_PK(M4_PK(x)) == 35 * x mod P!)
{
  const xs = [rngEF(61), rngEF(62), rngEF(63), rngEF(64)];
  const xPks = xs.map(pack17);
  const m4Ref = (v) => [
    efAdd(efAdd(efScale(v[0], 2n), efScale(v[1], 3n)), efAdd(v[2], v[3])),
    efAdd(efAdd(v[0], efScale(v[1], 2n)), efAdd(efScale(v[2], 3n), v[3])),
    efAdd(efAdd(v[0], v[1]), efAdd(efScale(v[2], 2n), efScale(v[3], 3n))),
    efAdd(efAdd(efScale(v[0], 3n), v[1]), efAdd(v[2], efScale(v[3], 2n))),
  ];
  const m4Out = m4Ref(xs);
  const cM4 = compileFn(M4_PK);
  const cCanon = compileFn(CANON17);
  // Check M4_PK followed by CANON17 on each lane
  const checkM4 = [];
  for (let i = 3; i >= 0; i--) {
    checkM4.push({raw: cCanon.bytecode}, pack17(m4Out[i]), 'NUMEQUALVERIFY');
  }
  checkM4.push(1);
  assertEval('M4_PK', cM4, xPks, checkM4);

  // Check M4_INV35_PK on canonical m4Out -> returns [r3, r2, r1, r0] = 35 * [x3, x2, x1, x0]!
  const cInv35 = compileFn(M4_INV35_PK);
  const checkInv = [];
  for (let i = 0; i < 4; i++) {
    checkInv.push({raw: cCanon.bytecode}, pack17(efScale(xs[i], 35n)), 'NUMEQUALVERIFY');
  }
  checkInv.push(1);
  assertEval('M4_INV35_PK', cInv35, m4Out.map(pack17), checkInv);
}

// 6. SC_DEG2_STEP
{
  const c0 = rngEF(71), c2 = rngEF(72), claim = rngEF(73), chal = rngEF(74);
  const c1 = efSub(efSub(claim, efAdd(c0, c0)), c2);
  const exp = efAdd(c0, efMul(chal, efAdd(c1, efMul(chal, c2))));
  assertEval('SC_DEG2_STEP', compileFn(SC_DEG2_STEP), [pack17(c0), pack17(c2), pack17(claim), pack17(chal)], [pack17(exp), 'NUMEQUALVERIFY', 1]);
}

// 7. POSEIDON2_FULL_ROUND_4 (straight-line!)
{
  const xs = [rngEF(81), rngEF(82), rngEF(83), rngEF(84)];
  const rcs = [15949291268843349465n, 14644164809401934923n, 18420360874837380316n, 4756469047455716334n];
  const ys = xs.map((x, i) => efSbox7([fAdd(x[0], rcs[i]), x[1], x[2]]));
  const os = [
    efAdd(efAdd(efScale(ys[0], 2n), efScale(ys[1], 3n)), efAdd(ys[2], ys[3])),
    efAdd(efAdd(ys[0], efScale(ys[1], 2n)), efAdd(efScale(ys[2], 3n), ys[3])),
    efAdd(efAdd(ys[0], ys[1]), efAdd(efScale(ys[2], 2n), efScale(ys[3], 3n))),
    efAdd(efAdd(efScale(ys[0], 3n), ys[1]), efAdd(ys[2], efScale(ys[3], 2n))),
  ];
  assertEval(
    'POSEIDON2_FULL_ROUND_4',
    compileFn(POSEIDON2_FULL_ROUND_4),
    [...xs.map(pack17), ...rcs],
    [pack17(os[3]), 'NUMEQUALVERIFY', pack17(os[2]), 'NUMEQUALVERIFY', pack17(os[1]), 'NUMEQUALVERIFY', pack17(os[0]), 'NUMEQUALVERIFY', 1],
  );
}

// 8. ROT_BUTTERFLY (OP_LSHIFTNUM Goldilocks constant-rotation lowering!)
{
  const rot = (1n << 48n) % P; // 2^48 mod P -> lowers to 48 LSHIFTNUM P MOD!
  const rotNeg = (P - ((1n << 24n) % P)) % P; // -2^24 ≡ 2^(24+96) = 2^120 mod P!
  const bfPos = compileFn(makeRotButterfly(rot, 'ROT_BF_POS'));
  const bfNeg = compileFn(makeRotButterfly(rotNeg, 'ROT_BF_NEG'));
  if (!bfPos.ops.includes('LSHIFTNUM') || bfPos.ops.includes('MUL')) {
    throw new Error('ROT_BF_POS did not lower to LSHIFTNUM!');
  }
  if (!bfNeg.ops.includes('LSHIFTNUM') || bfNeg.ops.includes('MUL')) {
    throw new Error('ROT_BF_NEG did not lower to LSHIFTNUM!');
  }
  const v0 = 11111111111111111n, v1 = 999999999999999999n;
  assertEval('ROT_BF_POS (+2^48)', bfPos, [v0, v1], [fMul(fSub(v0, v1), rot), 'NUMEQUALVERIFY', fAdd(v0, v1), 'NUMEQUALVERIFY', 1]);
  assertEval('ROT_BF_NEG (-2^24)', bfNeg, [v0, v1], [fMul(fSub(v0, v1), rotNeg), 'NUMEQUALVERIFY', fAdd(v0, v1), 'NUMEQUALVERIFY', 1]);
}

// 9. Full Module compilation with OP_DEFINE / OP_INVOKE (SBOX7_PK + ME_PK + POSEIDON2_FULL_ROUND_8 + SC_DEG2_CASHIR!)
{
  const mod = compileModule([MULE_PK, CANON17, SBOX7_PK, M4_PK, ME_PK, UNP_EF, OBS, SQZ_EF_PK, SC_DEG2_STEP, POSEIDON2_FULL_ROUND_8, SC_DEG2_CASHIR]);
  console.log(`\n  Module compiled: ${mod.compiled.size} functions, total OP_DEFINE library = ${mod.bytecode.length} B`);
  for (const [name, id] of mod.fnIdMap) {
    const c = mod.compiled.get(name);
    console.log(`    id=${String(id).padStart(2)} ${name.padEnd(24)} ${String(c.stats.bytes).padStart(4)} B (${c.stats.optOpCount} ops)`);
  }

  // Test POSEIDON2_FULL_ROUND_8 via OP_INVOKE
  const xs = Array.from({length: 8}, (_, i) => rngEF(100 + i));
  const rcs = [
    15949291268843349465n, 14644164809401934923n, 18420360874837380316n, 4756469047455716334n,
    8685499049481102115n,  3799221349720045367n,  13676397835037157930n, 6566439050423619635n,
  ];
  const ys = xs.map((x, i) => efSbox7([fAdd(x[0], rcs[i]), x[1], x[2]]));
  const M4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]];
  const exp8 = Array.from({length: 8}, (_, j) => {
    let acc = [0n, 0n, 0n];
    for (let i = 0; i < 8; i++) {
      const m = BigInt(M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1));
      acc = efAdd(acc, efScale(ys[i], m));
    }
    return acc;
  });
  const check8 = [mod.fnIdMap.get('POSEIDON2_FULL_ROUND_8'), 'INVOKE'];
  for (let i = 7; i >= 0; i--) check8.push(pack17(exp8[i]), 'NUMEQUALVERIFY');
  check8.push(1);
  const r8 = evaluate(vmName, Uint8Array.from([...mod.bytecode, ...asm(...check8)]), asm(...xs.map(pack17), ...rcs));
  if (!r8.accepted) { console.error('[FAIL] POSEIDON2_FULL_ROUND_8:', r8); process.exit(1); }
  console.log(`\n  [PASS] POSEIDON2_FULL_ROUND_8 (module OP_INVOKE) opCost=${r8.opCost.toLocaleString()}`);

  // Test SC_DEG2_CASHIR (3-round structured loop + SHA-256 Fiat-Shamir + rejection-sampled SQZ_EF!)
  const rounds = 3;
  const polys = Array.from({length: rounds}, (_, r) => [rngEF(200 + 2 * r), rngEF(201 + 2 * r)]);
  const stream = Uint8Array.from(polys.flatMap(([c0, c2]) => [...encodeEF(c0), ...encodeEF(c2)]));
  let st = sha256(Buffer.from('cashir-sc-deg2-test'));
  const initSt = Uint8Array.from(st);
  let cl = rngEF(300);
  const initCl = cl;
  const chals = [];
  for (let r = 0; r < rounds; r++) {
    const p48 = Uint8Array.from([...encodeEF(polys[r][0]), ...encodeEF(polys[r][1])]);
    st = sha256(st, Uint8Array.of(0), p48);
    let chal;
    for (;;) {
      st = sha256(st, Uint8Array.of(1));
      const dv = new DataView(st.buffer, st.byteOffset);
      const a0 = dv.getBigUint64(0, true), a1 = dv.getBigUint64(8, true), a2 = dv.getBigUint64(16, true);
      if (a0 < P && a1 < P && a2 < P) { chal = [a0, a1, a2]; break; }
    }
    chals.push(chal);
    const c1 = efSub(efSub(cl, efAdd(polys[r][0], polys[r][0])), polys[r][1]);
    cl = efAdd(polys[r][0], efMul(chal, efAdd(c1, efMul(chal, polys[r][1]))));
  }
  const expChals = Uint8Array.from(chals.flatMap((c) => [...encodeEF(c)]));
  const checkSC = [
    mod.fnIdMap.get('SC_DEG2_CASHIR'), 'INVOKE',
    expChals, 'EQUALVERIFY',
    pack17(cl), 'NUMEQUALVERIFY',
    st, 'EQUALVERIFY',
    new Uint8Array(0), 'EQUALVERIFY',
    1,
  ];
  const rSC = evaluate(vmName, Uint8Array.from([...mod.bytecode, ...asm(...checkSC)]), asm(rounds, stream, initSt, pack17(initCl)));
  if (!rSC.accepted) { console.error('[FAIL] SC_DEG2_CASHIR:', rSC); process.exit(1); }
  console.log(`  [PASS] SC_DEG2_CASHIR (3-round loop + SHA256)    opCost=${rSC.opCost.toLocaleString()} iters=${rSC.iters}`);
}

console.log('\nALL CashIR compiler tests PASSED on patched @bitauth/libauth!');
