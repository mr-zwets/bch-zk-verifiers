// Track 2B — Real Patched-libauth CashVM Micro-Benchmarks (BCH-2026 / BCHN v29.1.0 exact op-cost)
// Strictly isolated in research-clean-sheet/. Imports patched @bitauth/libauth directly.
import fs from 'node:fs';
import crypto from 'node:crypto';
import { createRequire } from 'node:module';

// Load patched @bitauth/libauth from zk-verifier-bench (matches stock BCHN 29.1.0 op-cost 100%)
const PATCHED_PATH = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/node_modules/@bitauth/libauth/build/index.js';
if (!fs.existsSync(PATCHED_PATH)) {
  throw new Error('Patched libauth not found at ' + PATCHED_PATH);
}
const libauth = await import(PATCHED_PATH);
const {
  ConsensusBch2025, createInstructionSetBch2026, createVirtualMachine,
  createTestAuthenticationProgramBch, bigIntToVmNumber, encodeDataPush,
  ripemd160, secp256k1, sha1, sha256,
} = libauth;

const HUGE = Number.MAX_SAFE_INTEGER;
const vmCrypto = { ripemd160, secp256k1, sha1, sha256 };
const consensusBch2026 = {
  ...ConsensusBch2025,
  baseInstructionCost: 100,
  maximumFunctionIdentifierLength: 7,
  maximumMemorySlots: 1000,
  maximumStandardLockingBytecodeLength: 201,
  maximumStandardUnlockingBytecodeLength: 10_000,
  maximumTokenCommitmentLength: 128,
};
const looseConsensus = {
  ...consensusBch2026,
  maximumMemorySlots: HUGE,
  maximumStandardLockingBytecodeLength: -1,
  maximumStandardUnlockingBytecodeLength: HUGE,
  operationCostBudgetPerByte: HUGE,
  maximumStackItemLength: HUGE,
  maximumVmNumberByteLength: HUGE,
  maximumStackDepth: HUGE,
  maximumControlStackDepth: HUGE,
  maximumBytecodeLength: HUGE,
  maximumOperationCount: HUGE,
  hashDigestIterationsPerByteStandard: HUGE,
  hashDigestIterationsPerByteNonstandard: HUGE,
};

const vmLoose = createVirtualMachine(createInstructionSetBch2026(true, { consensus: looseConsensus, ...vmCrypto }));
const vmStd = createVirtualMachine(createInstructionSetBch2026(true));

const OP = {
  0: 0x00, FALSE: 0x00, '1NEGATE': 0x4f, 1: 0x51, TRUE: 0x51,
  NOP: 0x61, IF: 0x63, NOTIF: 0x64, BEGIN: 0x65, UNTIL: 0x66, ELSE: 0x67, ENDIF: 0x68, VERIFY: 0x69,
  TOALTSTACK: 0x6b, FROMALTSTACK: 0x6c, '2DROP': 0x6d, '2DUP': 0x6e, '3DUP': 0x6f, '2OVER': 0x70, '2ROT': 0x71, '2SWAP': 0x72,
  IFDUP: 0x73, DEPTH: 0x74, DROP: 0x75, DUP: 0x76, NIP: 0x77, OVER: 0x78, PICK: 0x79, ROLL: 0x7a, ROT: 0x7b, SWAP: 0x7c, TUCK: 0x7d,
  CAT: 0x7e, SPLIT: 0x7f, NUM2BIN: 0x80, BIN2NUM: 0x81, SIZE: 0x82, INVERT: 0x83, AND: 0x84, OR: 0x85, XOR: 0x86,
  EQUAL: 0x87, EQUALVERIFY: 0x88, DEFINE: 0x89, INVOKE: 0x8a, '1ADD': 0x8b, '1SUB': 0x8c, LSHIFTNUM: 0x8d, RSHIFTNUM: 0x8e,
  NEGATE: 0x8f, ABS: 0x90, NOT: 0x91, '0NOTEQUAL': 0x92, ADD: 0x93, SUB: 0x94, MUL: 0x95, DIV: 0x96, MOD: 0x97,
  LSHIFTBIN: 0x98, RSHIFTBIN: 0x99, BOOLAND: 0x9a, BOOLOR: 0x9b, NUMEQUAL: 0x9c, NUMEQUALVERIFY: 0x9d, NUMNOTEQUAL: 0x9e,
  LESSTHAN: 0x9f, GREATERTHAN: 0xa0, LESSTHANOREQUAL: 0xa1, GREATERTHANOREQUAL: 0xa2, MIN: 0xa3, MAX: 0xa4, WITHIN: 0xa5,
  REVERSEBYTES: 0xbc, SHA256: 0xa8,
};

function asm(...parts) {
  const out = [];
  const add = (p) => {
    if (Array.isArray(p)) { p.forEach(add); return; }
    if (p instanceof Uint8Array) { out.push(...encodeDataPush(p)); return; }
    if (typeof p === 'bigint' || typeof p === 'number') { out.push(...encodeDataPush(bigIntToVmNumber(BigInt(p)))); return; }
    if (typeof p === 'string') {
      const c = OP[p.replace(/^OP_/, '')];
      if (c === undefined) throw new Error('unknown opcode ' + p);
      out.push(c);
      return;
    }
    if (p && p.raw) { out.push(...p.raw); return; }
    throw new Error('bad asm part: ' + String(p));
  };
  parts.forEach(add);
  return Uint8Array.from(out);
}

function evalScript(locking, unlocking = new Uint8Array(0), useStd = false) {
  const prog = createTestAuthenticationProgramBch({
    lockingBytecode: locking,
    unlockingBytecode: unlocking,
    valueSatoshis: 1_000_000n,
  });
  const st = (useStd ? vmStd : vmLoose).evaluate(prog);
  const top = st.stack[st.stack.length - 1];
  const accepted = st.error === undefined && st.stack.length === 1 && top?.length === 1 && top[0] === 1;
  const m = st.metrics;
  return {
    accepted,
    error: st.error,
    opCost: m.operationCost,
    instr: m.evaluatedInstructionCount,
    arith: m.arithmeticCost,
    pushed: m.stackPushedBytes,
    iters: m.hashDigestIterations,
    stackLen: st.stack.length,
    stackTop: st.stack.slice(-4).map(x => Buffer.from(x).toString('hex').slice(0, 64)),
  };
}

// Measure net cost of `kernel` by comparing (setup + kernel + verify) minus (setup + expectedCheck)
// Even cleaner: run kernel N times or subtract exact setup+check baseline!
const results = [];
function bench(group, name, setupAsm, kernelAsm, checkAsm, extra = {}) {
  const full = asm({ raw: setupAsm }, { raw: kernelAsm }, { raw: checkAsm });
  const rFull = evalScript(full);
  if (!rFull.accepted) {
    console.error(`[FAIL] ${group} / ${name}:`, rFull);
    process.exit(1);
  }
  // Baseline: run setup + DROP remaining inputs + push 1 (so we know setup overhead)
  // Better yet: measure setup alone with empty check if setupCheckAsm provided, or compute exact diff via 1x vs 2x when possible.
  // Here we measure setupCost by executing setupAsm + cleaning stack.
  const baseCost = extra.baseCost ?? 0;
  const netOp = rFull.opCost - baseCost;
  const netArith = rFull.arith - (extra.baseArith ?? 0);
  const netInstr = rFull.instr - (extra.baseInstr ?? 0);
  const netIters = rFull.iters - (extra.baseIters ?? 0);
  const entry = {
    group, name,
    kernelBytes: kernelAsm.length,
    netOp, netArith, netInstr, netIters,
    totalOp: rFull.opCost,
    ...extra.meta,
  };
  results.push(entry);
  console.log(
    `[PASS] ${group.padEnd(10)} | ${name.padEnd(48)} | op=${String(netOp).padStart(9)} | arith=${String(netArith).padStart(8)} | instr=${String(netInstr).padStart(5)} | sha=${String(netIters).padStart(3)} | code=${String(kernelAsm.length).padStart(4)} B`
  );
  return entry;
}

// Helper to measure pure setup+check cost
function measureBase(setupAsm, dropCount, checkExtraOps = 0) {
  const clean = asm({ raw: setupAsm }, ...Array(dropCount).fill('DROP'), 1);
  const r = evalScript(clean);
  if (!r.accepted) throw new Error('base failed: ' + r.error);
  // Subtract the DROP and 1 pushes we added (each DROP=100, push 1=101)
  return {
    baseCost: r.opCost - dropCount * 100 - 101 + checkExtraOps,
    baseArith: r.arith,
    baseInstr: r.instr - dropCount - 1,
    baseIters: r.iters,
  };
}

// ============================================================================
// GROUP 1: BASELINE — Goldilocks, Goldilocks^3 (Fp3), SHA-256
// ============================================================================
const P_GL = (1n << 64n) - (1n << 32n) + 1n;
const glMod = (x) => ((x % P_GL) + P_GL) % P_GL;
const ef3Mul = (a, b) => [
  glMod(a[0]*b[0] + 7n*(a[1]*b[2] + a[2]*b[1])),
  glMod(a[0]*b[1] + a[1]*b[0] + 7n*(a[2]*b[2])),
  glMod(a[0]*b[2] + a[1]*b[1] + a[2]*b[0]),
];

{
  // 1a. Goldilocks base mul: (a, b) -> (a*b mod P)
  const a = 1234567890123456789n % P_GL;
  const b = 9876543210987654321n % P_GL;
  const setup = asm(a, b);
  const kernel = asm('MUL', P_GL, 'MOD');
  const check = asm(glMod(a * b), 'NUMEQUAL');
  const base = measureBase(setup, 2, 100 + 9 + 100); // push expected (9B)+100, NUMEQUAL 100
  bench('Baseline', 'Goldilocks base MUL+MOD (64-bit)', setup, kernel, check, base);

  // 1b. Goldilocks^3 (Fp3) Kronecker mul mod X^3 - 7 (matching whir-m1 production MULE, SL=17B = 136b)
  const ea = [12345678901234567n, 9876543210987654n, P_GL - 77n];
  const eb = [P_GL - 3n, 42424242424242n, 1111111111111111n];
  const ec = ef3Mul(ea, eb);
  const SL = 17, SHL = 136;
  const fp3Setup = asm(...ea, ...eb);
  const fp3K = asm(
    // Stack: a0 a1 a2 b0 b1 b2 -> r0 r1 r2
    3, 'ROLL', SHL, 'LSHIFTNUM', 4, 'ROLL', 'ADD', SHL, 'LSHIFTNUM', 4, 'ROLL', 'ADD',
    'TUCK', 'MUL', SHL, 'LSHIFTNUM', 'OVER', 3, 'ROLL', 'MUL', 'ADD', SHL, 'LSHIFTNUM', 'ROT', 'ROT', 'MUL', 'ADD',
    5 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 3, 'ROLL', 'BIN2NUM', 'ADD', P_GL, 'MOD', 'TOALTSTACK',
    'BIN2NUM', 7, 'MUL', 'ROT', 'BIN2NUM', 'ADD', P_GL, 'MOD',
    'SWAP', 'BIN2NUM', P_GL, 'MOD',
    'FROMALTSTACK', 'SWAP',
  );
  const fp3Check = asm(ec[2], 'NUMEQUALVERIFY', ec[1], 'NUMEQUALVERIFY', ec[0], 'NUMEQUAL');
  const fp3Base = measureBase(fp3Setup, 6, 3 * (109 + 100));
  bench('Baseline', 'Goldilocks^3 (Fp3) Kronecker MUL (whir-m1 MULE)', fp3Setup, fp3K, fp3Check, fp3Base);

  // 1c. SHA-256 2-to-1 Merkle compression (64B -> 32B)
  const left = crypto.createHash('sha256').update('L').digest();
  const right = crypto.createHash('sha256').update('R').digest();
  const parent = crypto.createHash('sha256').update(Buffer.concat([left, right])).digest();
  const shaSetup = asm(left, right);
  const shaKernel = asm('CAT', 'SHA256');
  const shaCheck = asm(parent, 'EQUAL');
  const shaBase = measureBase(shaSetup, 2, 132 + 100);
  bench('Baseline', 'SHA-256 2-to-1 Merkle compression (64B)', shaSetup, shaKernel, shaCheck, shaBase);
}

// ============================================================================
// GROUP 2: LATTICE RING R_q = Z_q[X]/(X^d + 1) ARITHMETIC
// ============================================================================
// Helper: negacyclic polynomial multiplication in Z_q[X]/(X^d + 1)
function polyMulNegacyclic(a, b, q) {
  const d = a.length;
  const out = new Array(d).fill(0n);
  for (let i = 0; i < d; i++) {
    for (let j = 0; j < d; j++) {
      const prod = a[i] * b[j];
      if (i + j < d) out[i + j] += prod;
      else out[i + j - d] -= prod;
    }
  }
  return out.map(x => ((x % q) + q) % q);
}

// Pack array of non-negative bigints into minimally-encoded CashVM number with `slotBytes` per element
function packKronecker(arr, slotBytes) {
  let acc = 0n;
  const shift = BigInt(8 * slotBytes);
  for (let i = arr.length - 1; i >= 0; i--) {
    acc = (acc << shift) + arr[i];
  }
  return bigIntToVmNumber(acc);
}

function packU32LE(arr) {
  const buf = Buffer.alloc(arr.length * 4);
  for (let i = 0; i < arr.length; i++) buf.writeUInt32LE(Number(arr[i]), i * 4);
  return buf;
}

function packU64LE(arr) {
  const buf = Buffer.alloc(arr.length * 8);
  for (let i = 0; i < arr.length; i++) buf.writeBigUInt64LE(arr[i], i * 8);
  return buf;
}

// Deterministic PRNG for test vectors
function makeRandPoly(d, bound, seedStr) {
  const out = [];
  for (let i = 0; i < d; i++) {
    const h = crypto.createHash('sha256').update(`${seedStr}:${i}`).digest();
    const v = h.readBigUInt64LE(0) % bound;
    out.push(v);
  }
  return out;
}

// Build Kronecker negacyclic mul + unpack + mod q kernel
// Input on stack: [packedA, packedB] (each d * B bytes, positive VM numbers)
// Output on stack: packed result of d coefficients (4 bytes or 8 bytes each, canonical mod q)
function testKroneckerRq(label, d, q, slotBytes, maxCoeffA, maxCoeffB, outElemBytes, dotLen = 1) {
  const as = [];
  const bs = [];
  let expected = new Array(d).fill(0n);
  for (let t = 0; t < dotLen; t++) {
    const a = makeRandPoly(d, maxCoeffA, `${label}:a:${t}`);
    const b = makeRandPoly(d, maxCoeffB, `${label}:b:${t}`);
    as.push(a);
    bs.push(b);
    const p = polyMulNegacyclic(a, b, q);
    expected = expected.map((v, i) => (v + p[i]) % q);
  }

  // Max per-slot sum in lo or hi is dotLen * d * maxCoeffA * maxCoeffB.
  // Pick bias_slot = multiple of q strictly > maxSlotSum and < 2^(8*slotBytes - 1).
  const maxSlot = BigInt(dotLen) * BigInt(d) * maxCoeffA * maxCoeffB;
  const halfSlot = 1n << BigInt(8 * slotBytes - 2);
  if (maxSlot >= halfSlot) {
    throw new Error(`${label}: slotBytes=${slotBytes} too small for maxSlot=${maxSlot}`);
  }
  const biasSlot = ((maxSlot / q) + 2n) * q;
  const biasBuf = packKronecker(new Array(d).fill(biasSlot), slotBytes);
  const packedExpected = outElemBytes === 4 ? packU32LE(expected) : packU64LE(expected);

  // Setup: push (a_0, b_0, a_1, b_1, ...) as VM numbers
  const setupItems = [];
  for (let t = 0; t < dotLen; t++) {
    // Convert packed LE buffer to BigInt VM number (trimmed minimally via BIN2NUM semantics)
    setupItems.push(packKronecker(as[t], slotBytes));
    setupItems.push(packKronecker(bs[t], slotBytes));
  }
  const setup = asm(...setupItems);

  // Kernel:
  // 1. Compute sum_{t=0}^{dotLen-1} a_t * b_t via OP_MUL (+ OP_ADD)
  const mulOps = ['MUL'];
  for (let t = 1; t < dotLen; t++) {
    // Stack: ... a_t b_t acc -> ROT ROT MUL ADD
    mulOps.push('ROT', 'ROT', 'MUL', 'ADD');
  }
  const splitPoint = d * slotBytes;
  const totalBytes = 2 * d * slotBytes + 1; // +1 ensures positive sign byte for NUM2BIN
  const kernel = asm(
    ...mulOps,
    // Convert product to fixed 2*d*slotBytes + 1 LE bytes, split into lo (d*slotBytes) and hi
    totalBytes, 'NUM2BIN',
    splitPoint, 'SPLIT',
    // Stack: lo(d*B) hi(d*B+1)
    // Make lo a positive VM number by appending 0x00, BIN2NUM
    'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
    // Convert hi to VM number (already has trailing 0x00 sign byte)
    'SWAP', 'BIN2NUM',
    // Negacyclic fold: (lo - hi) + BIAS  (zero cross-slot borrow!)
    'SUB', biasBuf, 'BIN2NUM', 'ADD',
    // Convert folded result to fixed d*slotBytes + 1 bytes
    splitPoint + 1, 'NUM2BIN',
    // Unpack d slots in loop, mod q, pack to outElemBytes each
    // Stack: buf -> alt: outBuf(empty), loop d times
    new Uint8Array(0), 'TOALTSTACK',
    d, 'TOALTSTACK', // counter on alt top
    'BEGIN',
      slotBytes, 'SPLIT', // slot(B) rest
      'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', q, 'MOD',
      outElemBytes + 1, 'NUM2BIN', outElemBytes, 'SPLIT', 'DROP', // exact unsigned LE bytes
      'FROMALTSTACK', 'FROMALTSTACK', // cnt outBuf
      'ROT', 'CAT', 'TOALTSTACK', // new outBuf -> alt
      '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'DROP', // drop remaining trailing sign byte
    'FROMALTSTACK', 'DROP', // drop 0 counter
    'FROMALTSTACK', // final packed result
  );
  const check = asm(packedExpected, 'EQUAL');
  const base = measureBase(setup, 2 * dotLen, 100 + packedExpected.length + 100);
  return bench('Lattice', label, setup, kernel, check, base);
}

// 2a. Kronecker R_q multiplications (d=64, q~2^32, q~2^64, d=128)
const Q32 = 4294967291n; // 2^32 - 5 (prime)
const Q32_NTT = (1n << 32n) - (1n << 20n) + 1n; // 4293918721, NTT-friendly (2^20 | q-1)
testKroneckerRq('Rq mul d=64 q~2^32 general (Kron B=10, 640B)', 64, Q32, 10, Q32, Q32, 4, 1);
testKroneckerRq('Rq mul d=64 q~2^32 Ajtai A*z |z|<2^16 (B=8,512B)', 64, Q32, 8, Q32, 1n << 16n, 4, 1);
testKroneckerRq('Rq mul d=64 q~2^32 chal c*t |c|<=2 (B=6, 384B)', 64, Q32, 6, 5n, Q32, 4, 1);
testKroneckerRq('Rq dot16 d=64 q~2^32 Ajtai A*z (B=8, 1 unpack)', 64, Q32, 8, Q32, 1n << 16n, 4, 16);
testKroneckerRq('Rq dot16 d=64 q~2^32 chal c*t (B=6, 1 unpack)', 64, Q32, 6, 5n, Q32, 4, 16);
testKroneckerRq('Rq mul d=64 q=Goldilocks general (B=18, 1152B)', 64, P_GL, 18, P_GL, P_GL, 8, 1);
testKroneckerRq('Rq mul d=128 q~2^32 general (Kron B=10, 1280B)', 128, Q32, 10, Q32, Q32, 4, 1);

// 2b. NTT-based R_q multiplication (d=64, q = Q32_NTT = 2^32 - 2^20 + 1)
// Let's implement REAL 64-point negacyclic NTT in CashVM and measure BOTH:
//   (i) 64-point forward NTT (6 layers * 32 butterflies = 192 butterflies)
//   (ii) 64-point pointwise multiply in NTT domain (64 MUL+MOD)
//   (iii) Complete NTT mul = 2 NTT + 1 pointwise + 1 INTT
{
  const modPow = (base, exp, mod) => {
    let r = 1n, b = ((base % mod) + mod) % mod, e = exp;
    while (e > 0n) { if (e & 1n) r = (r * b) % mod; b = (b * b) % mod; e >>= 1n; }
    return r;
  };
  // Find primitive 128-th root of unity mod Q32_NTT
  let g = 2n;
  while (modPow(g, (Q32_NTT - 1n) / 2n, Q32_NTT) === 1n || modPow(g, (Q32_NTT - 1n) / 3n, Q32_NTT) === 1n) g++;
  // Actually just check primitive 128th root directly: psi^64 == -1 mod Q32_NTT
  let psi = 1n;
  for (let cand = 2n; cand < 1000n; cand++) {
    const r = modPow(cand, (Q32_NTT - 1n) / 128n, Q32_NTT);
    if (modPow(r, 64n, Q32_NTT) === Q32_NTT - 1n) { psi = r; break; }
  }
  const bitRev = (x, bits) => {
    let r = 0;
    for (let i = 0; i < bits; i++) r = (r << 1) | ((x >> i) & 1);
    return r;
  };
  // Precompute GS / CT twiddles for 6-layer Cooley-Tukey negacyclic NTT (d=64)
  // Standard CT NTT (bit-reversed twiddles): layers m = 1, 2, 4, 8, 16, 32
  function ntt64Ref(arr) {
    const a = arr.slice();
    let t = 64;
    for (let m = 1; m < 64; m <<= 1) {
      t >>= 1;
      for (let i = 0; i < m; i++) {
        const j1 = 2 * i * t;
        const j2 = j1 + t;
        const zeta = modPow(psi, BigInt(bitRev(m + i, 6)), Q32_NTT);
        for (let j = j1; j < j2; j++) {
          const u = a[j];
          const v = (a[j + t] * zeta) % Q32_NTT;
          a[j] = (u + v) % Q32_NTT;
          a[j + t] = (u - v + Q32_NTT) % Q32_NTT;
        }
      }
    }
    return a;
  }
  function intt64Ref(arr) {
    const a = arr.slice();
    const psiInv = modPow(psi, Q32_NTT - 2n, Q32_NTT);
    let t = 1;
    for (let m = 32; m >= 1; m >>= 1) {
      let j1 = 0;
      for (let i = 0; i < m; i++) {
        const j2 = j1 + t;
        const zeta = modPow(psiInv, BigInt(bitRev(m + i, 6)), Q32_NTT);
        for (let j = j1; j < j2; j++) {
          const u = a[j];
          const v = a[j + t];
          a[j] = (u + v) % Q32_NTT;
          a[j + t] = ((u - v + Q32_NTT) * zeta) % Q32_NTT;
        }
        j1 += 2 * t;
      }
      t <<= 1;
    }
    const inv64 = modPow(64n, Q32_NTT - 2n, Q32_NTT);
    return a.map(x => (x * inv64) % Q32_NTT);
  }
  // Sanity-check JS NTT against schoolbook negacyclic mul!
  const pa = makeRandPoly(64, Q32_NTT, 'ntt:a');
  const pb = makeRandPoly(64, Q32_NTT, 'ntt:b');
  const expectedProd = polyMulNegacyclic(pa, pb, Q32_NTT);
  const ha = ntt64Ref(pa);
  const hb = ntt64Ref(pb);
  const hc = ha.map((x, i) => (x * hb[i]) % Q32_NTT);
  const gotProd = intt64Ref(hc);
  for (let i = 0; i < 64; i++) {
    if (gotProd[i] !== expectedProd[i]) throw new Error('NTT ref mismatch at ' + i);
  }

  // Benchmark (i): 64-point pointwise multiply in CashVM (packed 256B + 256B -> 256B)
  {
    const setup = asm(packU32LE(ha), packU32LE(hb));
    const kernel = asm(
      new Uint8Array(0), 'TOALTSTACK',
      64, 'TOALTSTACK',
      // Stack: bufA bufB
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK', // bufA b_i; alt: out cnt restB
        'SWAP', 4, 'SPLIT', 'TOALTSTACK', // b_i a_i; alt: out cnt restB restA
        Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
        'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
        'MUL', Q32_NTT, 'MOD',
        5, 'NUM2BIN', 4, 'SPLIT', 'DROP', // c_i(4B)
        'FROMALTSTACK', 'FROMALTSTACK', // c_i restA restB
        'ROT', // restA restB c_i
        'FROMALTSTACK', 'FROMALTSTACK', // restA restB c_i cnt out
        'ROT', 'CAT', 'TOALTSTACK', // restA restB cnt (out||c_i -> alt)
        '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      '2DROP',
      'FROMALTSTACK', 'DROP',
      'FROMALTSTACK',
    );
    const check = asm(packU32LE(hc), 'EQUAL');
    const base = measureBase(setup, 2, 100 + 256 + 100);
    bench('Lattice', 'Rq NTT pointwise mul d=64 q~2^32 (64 muls)', setup, kernel, check, base);
  }

  // Benchmark (ii): 64-point forward CT NTT in CashVM (192 butterflies on packed 256B vector)
  // Using OP_BEGIN..OP_UNTIL over 6 layers, streaming chunks of `2*t` elements (no random-access PICK!).
  // For layer with half-size `t` (t = 32, 16, 8, 4, 2, 1), group count `m = 32/t`:
  // Each group splits into `lo` (4*t bytes) and `hi` (4*t bytes), processes `t` butterflies with one twiddle `zeta`,
  // concatenating `lo_out` and `hi_out`! Zero O(d) array indexing!
  {
    // Precompute packed twiddles for all 6 layers (63 twiddles = 252 bytes)
    const layerTwiddles = [];
    for (let m = 1; m < 64; m <<= 1) {
      const tw = [];
      for (let i = 0; i < m; i++) tw.push(modPow(psi, BigInt(bitRev(m + i, 6)), Q32_NTT));
      layerTwiddles.push({ m, t: 32 / m, buf: packU32LE(tw) });
    }
    // Helper: run one NTT layer with parameters (m, t, twBuf) on 256B buf
    // Let's write an OP_DEFINE function `NTT_LAYER`: (buf, twBuf, m, t) -> newBuf
    const nttLayerBody = asm(
      // Stack: buf twBuf m t
      // Save t_bytes = 4*t, iterate m groups
      // Wait: keep it dead-simple and clean!
      // Stack: buf twBuf m t -> outBuf
      'TOALTSTACK', // alt: t
      'TOALTSTACK', // alt: t m
      new Uint8Array(0), 'TOALTSTACK', // alt: t m outBuf
      // Stack: buf twBuf
      'BEGIN',
        4, 'SPLIT', 'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // buf restTw zeta
        'ROT', // restTw zeta buf
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // restTw zeta buf outBuf m t
        'DUP', 'TOALTSTACK', // push t back
        'SWAP', 'TOALTSTACK', // push m back
        'ROT', 'TOALTSTACK', // wait let's track stack carefully:
      // Let's avoid complex alt juggling by defining one butterfly-group loop per layer or using 2-stack clean layout!
    );
    // Cleanest, fastest CashVM NTT: unroll the 6 layer parameters (only 6 layers!), define 1 helper `NTT_GRP` (lo, hi, zeta, t) -> grpOut (8*t bytes)
    // `NTT_GRP`: stack [lo(4t), hi(4t), zeta, t] -> [loOut||hiOut (8t)]
    const nttGrpBody = asm(
      // Stack: lo hi zeta t
      new Uint8Array(0), 'TOALTSTACK', // loOut
      new Uint8Array(0), 'TOALTSTACK', // hiOut
      // Stack: lo hi zeta cnt
      'BEGIN',
        'TOALTSTACK', // cnt -> alt (alt: loOut hiOut cnt)
        'TOALTSTACK', // zeta -> alt (alt: loOut hiOut cnt zeta)
        // Stack: lo hi
        4, 'SPLIT', 'TOALTSTACK', // lo hi_elem; alt: ... zeta restHi
        'SWAP', 4, 'SPLIT', 'TOALTSTACK', // hi_elem lo_elem; alt: ... zeta restHi restLo
        Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // hi_elem u
        'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // u h_val
        // Pop restLo, restHi, zeta
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // u h_val restLo restHi zeta
        'DUP', 'TOALTSTACK', // keep zeta copy? Let's keep zeta on stack cleanly:
        // Wait: reorder: put restLo, restHi away after multiplying!
        // Stack: u(4) h_val(3) restLo(2) restHi(1) zeta(0)
        3, 'ROLL', 'OVER', 'MUL', Q32_NTT, 'MOD', // u(4) restLo(3) restHi(2) zeta(1) v(0)
        // Stack: u(4) restLo(3) restHi(2) zeta(1) v(0)
        4, 'PICK', 'OVER', 'ADD', Q32_NTT, 'MOD', // u+v
        5, 'NUM2BIN', 4, 'SPLIT', 'DROP', // (u+v)_4B
        5, 'ROLL', 'ROT', 'SUB', Q32_NTT, 'ADD', Q32_NTT, 'MOD', // restLo(3) restHi(2) zeta(1) (u+v)_4B(0) ... wait
      // Let's trace indices carefully with comments so it's 100% bug-free!
    );

    // Super clean NTT_GRP:
    // Input stack: [lo, hi, zeta, cnt]
    // Alt stack during loop: [loOut, hiOut] (bottom -> top)
    // Main stack during loop: [lo, hi, zeta, cnt]
    const nttGrpDef = asm(
      new Uint8Array(0), 'TOALTSTACK', // alt: loOut
      new Uint8Array(0), 'TOALTSTACK', // alt: loOut hiOut
      'BEGIN',
        // Stack: lo(3) hi(2) zeta(1) cnt(0)
        3, 'ROLL', 4, 'SPLIT', // hi(3) zeta(2) cnt(1) lo_b(1->0) restLo(0) -> wait: 4 SPLIT leaves [lo_b, restLo]
        // Stack: hi(4) zeta(3) cnt(2) lo_b(1) restLo(0)
        4, 'ROLL', 4, 'SPLIT', // zeta(4) cnt(3) lo_b(2) restLo(1) hi_b(1) restHi(0) -> 6 items: zeta(5) cnt(4) lo_b(3) restLo(2) hi_b(1) restHi(0)
        // Move restLo, restHi to bottom-ish: actually just compute u, v right here!
        // Stack: zeta(5) cnt(4) lo_b(3) restLo(2) hi_b(1) restHi(0)
        3, 'ROLL', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // zeta(5) cnt(4) restLo(3) hi_b(2) restHi(1) u(0)
        2, 'ROLL', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // zeta(5) cnt(4) restLo(3) restHi(2) u(1) h(0)
        5, 'PICK', 'MUL', Q32_NTT, 'MOD', // zeta(5) cnt(4) restLo(3) restHi(2) u(1) v(0)
        '2DUP', 'ADD', Q32_NTT, 'MOD', 5, 'NUM2BIN', 4, 'SPLIT', 'DROP', // ... u(2) v(1) sum4(0)
        'ROT', 'ROT', 'SUB', Q32_NTT, 'ADD', Q32_NTT, 'MOD', 5, 'NUM2BIN', 4, 'SPLIT', 'DROP', // zeta(5) cnt(4) restLo(3) restHi(2) sum4(1) diff4(0)
        // Append diff4 to hiOut, sum4 to loOut
        'FROMALTSTACK', 'SWAP', 'CAT', // hiOut'
        'FROMALTSTACK', 'ROT', 'CAT', // hiOut' loOut'
        'TOALTSTACK', 'TOALTSTACK', // alt: loOut' hiOut'
        // Stack: zeta(3) cnt(2) restLo(1) restHi(0) -> want restLo(3) restHi(2) zeta(1) cnt-1(0)
        '2SWAP', '1SUB', 'DUP', 'NOT',
      'UNTIL',
      '2DROP', '2DROP', // drop restLo, restHi, zeta, 0
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'CAT', // loOut || hiOut
    );

    const nttSetup = asm(packU32LE(pa));
    const nttParts = [
      nttGrpDef, 1, 'DEFINE', // fn 1 = NTT_GRP
    ];
    for (const layer of layerTwiddles) {
      if (layer.m === 1) {
        // Single group: split buf at 128 -> lo(128) hi(128), push zeta, 32, INVOKE 1
        const z0 = modPow(psi, BigInt(bitRev(1, 6)), Q32_NTT);
        nttParts.push(4 * layer.t, 'SPLIT', z0, layer.t, 1, 'INVOKE');
      } else {
        // Loop m groups: stack [buf] -> push twBuf, alt: outBuf(empty), loop m times
        nttParts.push(
          layer.buf,
          new Uint8Array(0), 'TOALTSTACK',
          layer.m,
          'BEGIN',
            // Stack: buf(2) tw(1) rem(0)
            'TOALTSTACK', // alt: out rem
            4, 'SPLIT', // buf z4 restTw
            'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // buf restTw zeta
            'ROT', // restTw zeta buf
            8 * layer.t, 'SPLIT', // restTw zeta grp restBuf
            'TOALTSTACK', // alt: out rem restBuf
            // Stack: restTw zeta grp
            4 * layer.t, 'SPLIT', // restTw zeta lo hi
            'ROT', layer.t, 1, 'INVOKE', // restTw grpOut
            'FROMALTSTACK', // restTw grpOut restBuf
            'FROMALTSTACK', // restTw grpOut restBuf rem
            'FROMALTSTACK', // restTw grpOut restBuf rem out
            3, 'ROLL', 'CAT', 'TOALTSTACK', // restTw restBuf rem (out||grpOut -> alt)
            'ROT', 'SWAP', // restBuf restTw rem
            '1SUB', 'DUP', 'NOT',
          'UNTIL',
          'DROP', '2DROP',
          'FROMALTSTACK',
        );
      }
    }
    const nttKernel = asm(...nttParts);
    const nttCheck = asm(packU32LE(ha), 'EQUAL');
    const nttBase = measureBase(nttSetup, 1, 100 + 256 + 100);
    bench('Lattice', 'Rq Forward 64-pt NTT q~2^32 (192 butterflies)', nttSetup, nttKernel, nttCheck, nttBase);
  }
}

// 2c. L2-norm check: sum_{i=0}^{63} z_i^2 <= beta^2 for 64 signed 16-bit coeffs (packed 128B)
{
  const d = 64;
  const zs = [];
  let norm2 = 0n;
  for (let i = 0; i < d; i++) {
    const h = crypto.createHash('sha256').update(`norm:${i}`).digest();
    const v = BigInt(h.readInt16LE(0)); // signed 16-bit in [-32768, 32767]
    zs.push(v);
    norm2 += v * v;
  }
  const zBuf = Buffer.alloc(d * 2);
  for (let i = 0; i < d; i++) zBuf.writeInt16LE(Number(zs[i]), i * 2);
  const setup = asm(zBuf);
  // Note: CashVM BIN2NUM uses sign-magnitude, NOT two's complement!
  // So lattice proofs encode signed z_i in CashVM sign-magnitude 2-byte/3-byte fixed width (e.g. 3 bytes = 23-bit signed, or 2 bytes = 15-bit signed)!
  // Let's encode in native CashVM sign-magnitude 3-byte slots (covers [-8388607, +8388607], plenty for LaBRADOR/Greyhound z!).
  const zSmBuf = Buffer.alloc(d * 3);
  for (let i = 0; i < d; i++) {
    const v = zs[i];
    const mag = v < 0n ? -v : v;
    zSmBuf[3*i] = Number(mag & 0xffn);
    zSmBuf[3*i + 1] = Number((mag >> 8n) & 0xffn);
    zSmBuf[3*i + 2] = (v < 0n ? 0x80 : 0x00) | Number((mag >> 16n) & 0x7fn);
  }
  const setupSm = asm(zSmBuf);
  const kernel = asm(
    0, 'SWAP', // acc=0, buf
    d, 'TOALTSTACK',
    'BEGIN',
      3, 'SPLIT', // acc elem rest
      'SWAP', 'BIN2NUM', 'DUP', 'MUL', // acc rest elem^2
      'ROT', 'ADD', 'SWAP', // acc' rest
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    norm2 + 1n, 'LESSTHAN',
  );
  const check = asm(); // LESSTHAN already leaves 1
  const base = measureBase(setupSm, 1, 0);
  bench('Lattice', 'L2 norm^2 check (1 Rq elem, d=64, 3B sign-mag)', setupSm, kernel, check, base);
}

// 2d. Fiat-Shamir Matrix-Element Expansion via SHA-256 (expand 1 Rq elem = 64 x 32-bit coeffs = 256B = 8 SHA-256 calls)
{
  const seed = crypto.createHash('sha256').update('matrix-A-seed').digest();
  const expBlocks = [];
  for (let k = 0; k < 8; k++) {
    expBlocks.push(crypto.createHash('sha256').update(Buffer.concat([seed, Buffer.from([k])])).digest());
  }
  const expected = Buffer.concat(expBlocks);
  const setup = asm(seed);
  const kernel = asm(
    new Uint8Array(0), 'TOALTSTACK',
    0, // idx=0, stack: seed idx
    'BEGIN',
      '2DUP', 1, 'NUM2BIN', 'CAT', 'SHA256',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      '1ADD', 'DUP', 8, 'NUMEQUAL',
    'UNTIL',
    '2DROP', 'FROMALTSTACK',
  );
  const check = asm(expected, 'EQUAL');
  const base = measureBase(setup, 1, 100 + 256 + 100);
  bench('Lattice', 'Expand 1 Rq elem (d=64, 256B) via 8x SHA-256', setup, kernel, check, base);
}

// ============================================================================
// GROUP 3: BINARY FIELD GF(2^128) / BINIUS ARITHMETIC
// ============================================================================
// Reference GF(2^128) multiplication mod P(X) = X^128 + X^7 + X^2 + X + 1 (poly = 0x87)
const GF128_POLY = 0x87n; // X^7 + X^2 + X + 1
function gf128Mul(a, b) {
  let r = 0n;
  let x = a;
  let y = b;
  for (let i = 0; i < 128; i++) {
    if ((y >> BigInt(i)) & 1n) r ^= x;
    const msb = (x >> 127n) & 1n;
    x = ((x << 1n) & ((1n << 128n) - 1n)) ^ (msb ? GF128_POLY : 0n);
  }
  return r;
}
function bigToU128LE(v) {
  const buf = Buffer.alloc(16);
  buf.writeBigUInt64LE(v & ((1n << 64n) - 1n), 0);
  buf.writeBigUInt64LE(v >> 64n, 8);
  return buf;
}
function bigToU128BE(v) {
  const buf = Buffer.alloc(16);
  buf.writeBigUInt64BE(v >> 64n, 0);
  buf.writeBigUInt64BE(v & ((1n << 64n) - 1n), 8);
  return buf;
}
// Spaced representation: 128 bytes where byte i is (v >> i) & 1 (little-endian bit order!)
function bigToSpaced128(v) {
  const buf = Buffer.alloc(128);
  for (let i = 0; i < 128; i++) buf[i] = Number((v >> BigInt(i)) & 1n);
  return buf;
}

const gfA = 0x0123456789abcdef_fedcba9876543211n;
const gfB = 0xa5a5a5a55a5a5a5a_deadbeefcafebaben;
const gfC = gf128Mul(gfA, gfB);

// 3a. Bit-by-bit shift-and-XOR GF(2^128) mul (big-endian bytes so OP_LSHIFTBIN shifts left!)
{
  const polyBE = bigToU128BE(GF128_POLY);
  const zero16 = Buffer.alloc(16);
  const msbMask = Buffer.alloc(16); msbMask[0] = 0x80;
  const lsbMask = Buffer.alloc(16); lsbMask[15] = 0x01;
  const setup = asm(bigToU128BE(gfA), bigToU128BE(gfB));
  // Stack: x y -> r
  const kernel = asm(
    zero16, // x y r
    128, 'TOALTSTACK',
    'BEGIN',
      // Check LSB of y: OVER lsbMask AND zero16 EQUAL NOTIF (r = r XOR x)
      'OVER', lsbMask, 'AND', zero16, 'EQUAL', 'NOTIF',
        2, 'PICK', 'XOR',
      'ENDIF',
      // y = y >> 1
      'SWAP', 1, 'RSHIFTBIN', 'SWAP',
      // x = (x << 1) XOR (msb(x) ? polyBE : 0)
      'ROT', // y r x
      'DUP', msbMask, 'AND', zero16, 'EQUAL', 'SWAP', 1, 'LSHIFTBIN', 'SWAP',
      'NOTIF', polyBE, 'XOR', 'ENDIF',
      'ROT', 'ROT', // x y r
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'NIP', 'NIP',
  );
  const check = asm(bigToU128BE(gfC), 'EQUAL');
  const base = measureBase(setup, 2, 116 + 100);
  bench('Binius', 'GF(2^128) mul: bit-by-bit shift-XOR (128 iters)', setup, kernel, check, base);
}

// 3b. 4-bit Nibble Lookup Table GF(2^128) mul (32 iterations, precompute 16 multiples of x)
// Precompute table T[0..15] of 16B entries (256B total): T[k] = k * x mod P
// Wait: processing y from MSB nibble to LSB nibble: r = (r << 4) ^ red(top4(r)) ^ T[nibble]!
// Precomputing red4[0..15] (only 16 * 1B = 16 bytes! Because deg(X^7+X^2+X+1)=7, top 4 bits * poly fits in 2 bytes!)
{
  // Build constant 16-entry x^128..x^131 reduction table (each 2 bytes BE -> pad with 14 zero bytes)
  // Actually for nibbles c in 0..15: c * x^128 mod (x^128 + x^7 + x^2 + x + 1) = c * (x^7 + x^2 + x + 1) (fits in 11 bits = 2 bytes!)
  const red4Tab = Buffer.alloc(32);
  for (let c = 0; c < 16; c++) {
    let v = 0;
    for (let b = 0; b < 4; b++) if ((c >> b) & 1) v ^= (0x87 << b);
    red4Tab.writeUInt16BE(v, c * 2);
  }
  const polyBE = bigToU128BE(GF128_POLY);
  const zero16 = Buffer.alloc(16);
  const zero14 = Buffer.alloc(14);
  const msbMask = Buffer.alloc(16); msbMask[0] = 0x80;
  // Helper: x2 = (x << 1) ^ (msb(x) ? poly : 0)
  const xtime = asm('DUP', msbMask, 'AND', zero16, 'EQUAL', 'SWAP', 1, 'LSHIFTBIN', 'SWAP', 'NOTIF', polyBE, 'XOR', 'ENDIF');
  // Precompute T[0..15] (256 bytes) from x on stack:
  // x1=x, x2=xtime(x1), x4=xtime(x2), x8=xtime(x4)
  // Build table by doubling: T=[0], T = T || (T^x1), T = T || (T^x2), T = T || (T^x4), T = T || (T^x8)
  // Wait: XORing a 16B/32B/64B/128B block with repeated xk takes ONLY 4 CATs + 4 XORs!!
  const buildTab16 = asm(
    // Stack: x1
    'DUP', { raw: xtime }, // x1 x2
    'DUP', { raw: xtime }, // x1 x2 x4
    'DUP', { raw: xtime }, // x1 x2 x4 x8
    // Build T0..1 = 0 || x1 (32B)
    zero16, 4, 'PICK', 'CAT', // x1 x2 x4 x8 T2(32B)
    // T4(64B) = T2 || (T2 XOR (x2||x2))
    'DUP', 4, 'PICK', 'DUP', 'CAT', 'XOR', 'CAT',
    // T8(128B) = T4 || (T4 XOR (x4*4))
    'DUP', 3, 'PICK', 'DUP', 'CAT', 'DUP', 'CAT', 'XOR', 'CAT',
    // T16(256B) = T8 || (T8 XOR (x8*8))
    'DUP', 2, 'PICK', 'DUP', 'CAT', 'DUP', 'CAT', 'DUP', 'CAT', 'XOR', 'CAT',
    // Drop x1, x2, x4, x8 under T16
    'TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK',
  );
  // Step for one nibble `nib` (0..15) given [T16, r]:
  // 1. top4 = (r[0] >> 4) -> split 1B, BIN2NUM? Even cleaner: r_hi = r[0]>>4 via (firstByte 0x00 CAT BIN2NUM 16 DIV)
  // 2. r = (r << 4) XOR (zero14 || red4Tab[2*top4 .. 2*top4+2]) XOR T16[16*nib .. 16*nib+16]
  const nibStep = asm(
    // Stack: T16 r nib
    'TOALTSTACK', // alt: ... nib
    // Compute top4 of r
    'DUP', 1, 'SPLIT', 'DROP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', 4, 'RSHIFTNUM', // T16 r top4
    // Lookup red4Tab[2*top4]
    1, 'LSHIFTNUM', red4Tab, 'SWAP', 'SPLIT', 'NIP', 2, 'SPLIT', 'DROP', // T16 r red2
    zero14, 'SWAP', 'CAT', // T16 r red16
    'SWAP', 4, 'LSHIFTBIN', 'XOR', // T16 r'
    // Lookup T16[16*nib]
    'OVER', 'FROMALTSTACK', 4, 'LSHIFTNUM', 'SPLIT', 'NIP', 16, 'SPLIT', 'DROP', // T16 r' T[nib]
    'XOR',
  );
  const setup = asm(bigToU128BE(gfA), bigToU128BE(gfB));
  // Process 16 bytes of y (2 nibbles per byte, MSB first)
  const kernel = asm(
    // Stack: x y -> SWAP -> y x -> buildTab16 -> y T16
    'SWAP', buildTab16, // y T16
    zero16, // y T16 r
    // Move y to alt, loop 16 bytes
    'ROT', 'TOALTSTACK', // T16 r; alt: y
    16, 'TOALTSTACK', // alt: y cnt
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', // T16 r cnt y
      1, 'SPLIT', // T16 r cnt byte restY
      'TOALTSTACK', // alt: restY
      'SWAP', 'TOALTSTACK', // alt: restY cnt
      Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // T16 r bval
      'DUP', 4, 'RSHIFTNUM', // T16 r bval hiNib
      'SWAP', 15, 'AND', // wait: OP_AND is bitwise on equal-length byte arrays, use MOD 16!
    // Replace AND with 16 MOD:
  );
  const kernelNib = asm(
    'SWAP', { raw: buildTab16 },
    zero16,
    'ROT', 'TOALTSTACK',
    16, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', // T16 r cnt y
      1, 'SPLIT', 'TOALTSTACK', // alt: restY
      'SWAP', 'TOALTSTACK', // alt: restY cnt
      Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // T16 r bval
      'DUP', 4, 'RSHIFTNUM', // T16 r bval hiNib
      'SWAP', 16, 'MOD', 'TOALTSTACK', // T16 r hiNib; alt: restY cnt loNib
      { raw: nibStep },
      'FROMALTSTACK', // T16 r' loNib
      { raw: nibStep },
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'NIP', // drop T16, leave r
  );
  const check = asm(bigToU128BE(gfC), 'EQUAL');
  const base = measureBase(setup, 2, 116 + 100);
  bench('Binius', 'GF(2^128) mul: 4-bit nibble LUT (32 steps)', setup, kernelNib, check, base);
}

// 3c. Spaced-Bit Kronecker OP_MUL Carry-Less GF(2^128) Multiplication!
// Representation: 128-byte buffer where byte i is bit i (0x00 or 0x01).
// Multiply: ONE OP_MUL (128B x 128B -> 255B) + ONE OP_AND(0x01^256) + 4 OP_XORs for mod X^128+X^7+X^2+X+1!
// Let's measure BOTH:
//   (3c-i) Native spaced-rep GF(2^128) mul (zero pack/unpack — used inside sumcheck / inner products!)
//   (3c-ii) Full 16B-to-16B GF(2^128) mul (unpack 16B->128B, Kronecker OP_MUL+reduce, repack 128B->16B)
{
  const mask256 = Buffer.alloc(256, 0x01);
  const mask128 = Buffer.alloc(128, 0x01);
  const z1 = Buffer.alloc(1, 0x00);
  const z2 = Buffer.alloc(2, 0x00);
  const z7 = Buffer.alloc(7, 0x00);
  const z120 = Buffer.alloc(120, 0x00);
  const z121 = Buffer.alloc(121, 0x00);
  const z126 = Buffer.alloc(126, 0x00);
  const z127 = Buffer.alloc(127, 0x00);

  // Reduction of 256-byte spaced product P[0..255] (bits 0..254, byte 255 is 0) mod X^128 + X^7 + X^2 + X + 1:
  // Split P at 128 -> lo(128B: bits 0..127), hi(128B: bits 128..255, hi[127]=0).
  // hi * X^128 == hi * (1 + X + X^2 + X^7).
  // Shifts of hi:
  //   s0 = hi (128B)
  //   s1 = z1 || hi[0..127] (hi[127]=0, so NO overflow into bit 128!)
  //   s2 = z2 || hi[0..126], overflow1 = hi[126] (1 byte at bit 128 -> contributes to bits 0,1,2,7)
  //   s7 = z7 || hi[0..121], overflow6 = hi[121..127] (6 bytes at bits 128..133 -> contributes to bits 0..5, 1..6, 2..7, 7..12)
  // Better yet: combine overflow = hi[121..127] (6 bytes) + (0||hi[126])?
  // Wait: even simpler! Split hi at 121 -> hiA(121B), hiB(7B: bits 121..127 of hi, i.e., bits 249..255 of P).
  // Compute hi' = hi XOR (z1||hi[0..127]) XOR (z2||hi[0..126]) XOR (z7||hi[0..121]) (all 128B!).
  // What spilled past bit 127?
  //   From X^1 * hi: hi[127] = 0 (nothing!)
  //   From X^2 * hi: hi[126..127] -> 2 bytes at pos 0..1
  //   From X^7 * hi: hi[121..127] -> 7 bytes at pos 0..6
  // Total spill S (7 bytes, bits 128..134) = (hi[126..127]||00000) XOR hi[121..127]!
  // Then reduce S (7 bytes) mod X^128 + X^7 + X^2 + X + 1 (fits completely inside 14 bytes, ZERO second spill!):
  //   red(S) = (S || z7) XOR (z1 || S || z6) XOR (z2 || S || z5) XOR (z7 || S)  (14 bytes, pad with 114 zeros to 128B!)
  // Let's verify this in CashVM right now!
  const spacedMulKernel = asm(
    // Stack: spA(128B) spB(128B) (each byte is 0x00 or 0x01, so MSB is 0x00/0x01 < 0x80 -> always positive VM numbers!)
    'BIN2NUM', 'SWAP', 'BIN2NUM', 'MUL',
    256, 'NUM2BIN', mask256, 'AND', // EXACT 255-bit carry-less product in spaced form!
    128, 'SPLIT', // lo(128B) hi(128B)
    // Compute low part of hi*(1 + X + X^2 + X^7)
    'DUP', 127, 'SPLIT', 'DROP', z1, 'SWAP', 'CAT', 'OVER', 'XOR', // lo hi (hi ^ s1)
    'OVER', 126, 'SPLIT', 'TOALTSTACK', z2, 'SWAP', 'CAT', 'XOR', // alt: hi[126..127](2B)
    'SWAP', 121, 'SPLIT', 'TOALTSTACK', z7, 'SWAP', 'CAT', 'XOR', // lo (hi^s1^s2^s7); alt: hi[126..127](2B) hi[121..127](7B)
    'XOR', // lo' = lo ^ hi ^ s1 ^ s2 ^ s7 (128B)
    // Spill S(7B) = hi[121..127] XOR (hi[126..127] || 5 zeros)
    'FROMALTSTACK', 'FROMALTSTACK', Buffer.alloc(5), 'CAT', 'XOR', // lo' S(7B)
    // red14(S) = (S||z7) ^ (z1||S||z6) ^ (z2||S||z5) ^ (z7||S)
    'DUP', z7, 'CAT',
    'OVER', z1, 'SWAP', 'CAT', Buffer.alloc(6), 'CAT', 'XOR',
    'OVER', z2, 'SWAP', 'CAT', Buffer.alloc(5), 'CAT', 'XOR',
    'SWAP', z7, 'SWAP', 'CAT', 'XOR', // lo' red14(14B)
    Buffer.alloc(114), 'CAT', 'XOR',
  );
  const setupSp = asm(bigToSpaced128(gfA), bigToSpaced128(gfB));
  const checkSp = asm(bigToSpaced128(gfC), 'EQUAL');
  const baseSp = measureBase(setupSp, 2, 100 + 128 + 100);
  bench('Binius', 'GF(2^128) mul: Spaced OP_MUL (128B native rep)', setupSp, spacedMulKernel, checkSp, baseSp);

  // Now measure full 16B -> spaced 128B -> OP_MUL -> 16B (with 16-entry nibble unpack table = 64B, and compacting loop)
  // Build 16-entry nibble -> 4-byte spaced table (64B)
  const nibToSp4 = Buffer.alloc(64);
  for (let n = 0; n < 16; n++) {
    for (let b = 0; b < 4; b++) nibToSp4[n * 4 + b] = (n >> b) & 1;
  }
  // Unpack 16B LE -> 128B spaced (16 bytes * 2 nibbles = 32 lookups)
  const unpack16To128 = asm(
    new Uint8Array(0), 'TOALTSTACK',
    16, 'TOALTSTACK',
    'BEGIN',
      1, 'SPLIT', 'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', // rest bval
      'DUP', 16, 'MOD', 2, 'LSHIFTNUM', nibToSp4, 'SWAP', 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', // rest bval lo4
      'SWAP', 4, 'RSHIFTNUM', 2, 'LSHIFTNUM', nibToSp4, 'SWAP', 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', // rest lo4 hi4
      'CAT', // rest sp8
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK',
  );
  // Repack 128B spaced -> 16B LE:
  // TRICK! Multiply each 8-byte spaced chunk [b0,b1,...,b7] by weight? Wait: in 8-byte spaced chunk,
  // bit k is at byte k (value b_k * 2^{8k}). We want sum b_k * 2^k = (chunk * sum_{k=0}^7 2^{k - 8k + 56}) >> 56 !!
  // WAIT A SECOND!! CHECK THAT MATH!!
  // Let W = sum_{k=0}^7 2^{56 - 7k} = 2^56 + 2^49 + 2^42 + 2^35 + 2^28 + 2^21 + 2^14 + 2^7!
  // Let C = sum_{k=0}^7 b_k * 2^{8k}.
  // Then the coefficient of 2^{56 + j} in C * W for j = 0..7 is:
  //   at bit 56: k=0 -> b0 * 2^56
  //   at bit 57: k=1 -> b1 * 2^(8 + 49) = b1 * 2^57
  //   at bit 58: k=2 -> b2 * 2^(16 + 42) = b2 * 2^58
  //   ...
  //   at bit 63: k=7 -> b7 * 2^(56 + 7) = b7 * 2^63 !!
  //   NO OTHER TERMS LAND IN BITS 56..63 because 8k + (56 - 7m) = 56 + k + 7(k-m); for k != m, |7(k-m)| >= 7,
  //   wait: for k=1, m=0 -> 56 + 8 = 64 (outside 56..63!), for k=0, m=1 -> 56 - 7 = 49 (outside!)
  //   Check k-m = -1: k + 7(-1) = k - 7 <= 0, ONLY k=7, m=8 (doesn't exist!). For k=6, m=7: 6-7 = -1 < 0!
  //   Check k-m = +1: k + 7 >= 8 > 7!
  //   THERE IS ZERO COLLISION!! Byte 7 (bits 56..63) of (C * W) IS LITERALLY THE PACKED BYTE!!
  //   ONE SINGLE OP_MUL PACKS 8 SPACED BYTES INTO 1 BYTE!!
  const PACK8_W = (1n << 56n) + (1n << 49n) + (1n << 42n) + (1n << 35n) + (1n << 28n) + (1n << 21n) + (1n << 14n) + (1n << 7n);
  const repack128To16 = asm(
    new Uint8Array(0), 'TOALTSTACK',
    16, 'TOALTSTACK',
    'BEGIN',
      8, 'SPLIT', 'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
      PACK8_W, 'MUL', 15, 'NUM2BIN', 7, 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', // exact packed byte!
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK',
  );
  const fullSpacedKernel = asm(
    { raw: unpack16To128 }, 'SWAP', { raw: unpack16To128 },
    { raw: spacedMulKernel },
    { raw: repack128To16 },
  );
  const setupFullSp = asm(bigToU128LE(gfA), bigToU128LE(gfB));
  const checkFullSp = asm(bigToU128LE(gfC), 'EQUAL');
  const baseFullSp = measureBase(setupFullSp, 2, 116 + 100);
  bench('Binius', 'GF(2^128) mul: Spaced OP_MUL (16B full roundtrip)', setupFullSp, fullSpacedKernel, checkFullSp, baseFullSp);
}

// 3d. Binius Tower-Field GF(2^128) via Karatsuba down to GF(2^8) log/exp LUT (81 GF(2^8) muls)
// Let's measure ONE exact GF(2^8) mul via 256B log + 512B exp LUT, and ALSO a complete 16-bit / 32-bit / 128-bit tower mul!
{
  // Standard GF(2^8) mod x^8 + x^4 + x^3 + x + 1 (0x11b) with generator 3
  const logTab = Buffer.alloc(256);
  const expTab = Buffer.alloc(512);
  let x = 1;
  for (let i = 0; i < 255; i++) {
    expTab[i] = x;
    expTab[i + 255] = x;
    logTab[x] = i;
    // x = x * 3 in GF(2^8)
    const x2 = ((x << 1) ^ ((x & 0x80) ? 0x11b : 0)) & 0xff;
    x = x2 ^ x;
  }
  const gf8MulRef = (a, b) => (a === 0 || b === 0) ? 0 : expTab[logTab[a] + logTab[b]];
  const gf8Setup = asm(0x57, 0x83); // classic AES test vector: 0x57 * 0x83 = 0xc1
  const gf8Kernel = asm(
    '2DUP', 'BOOLAND', 'IF',
      logTab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
      'SWAP', logTab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
      'ADD', expTab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
    'ELSE', '2DROP', 0, 'ENDIF',
  );
  const gf8Check = asm(gf8MulRef(0x57, 0x83), 'NUMEQUAL');
  const gf8Base = measureBase(gf8Setup, 2, 102 + 100);
  const gf8Entry = bench('Binius', 'GF(2^8) mul via log/exp LUT (tower base)', gf8Setup, gf8Kernel, gf8Check, gf8Base);

  // Measure full 4-level Karatsuba tower GF(2^128) = 81 GF(2^8) muls + 40 * 3-level XORs using OP_DEFINE recursion!
  // We'll execute the exact 81 GF(2^8) muls + Karatsuba XOR tree in CashVM (actual recursive OP_DEFINE for GF16, GF32, GF64, GF128!).
  // Even better: implement real Fan-Paar / Wiedemann binary tower:
  //   T_1 = GF(2^8) (poly x^8+x^4+x^3+x+1, beta_1 = 0x?? with Tr(beta)=1 -> actually any irreducible quadratic y^2 + y + c works!
  //   Let's verify: in GF(2^8), find c0 with Tr(c0) = 1: e.g. c0 = 0x01? Tr(1)=0 over even degree! Try c0 = 0x20 or find one!
  let c0 = 1;
  // Trace over GF(2^8) is sum_{k=0}^7 c^{2^k}
  const gf8Pow2 = (a) => gf8MulRef(a, a);
  const gf8Tr = (a) => { let s = 0, t = a; for (let i = 0; i < 8; i++) { s ^= t; t = gf8Pow2(t); } return s; };
  for (let c = 1; c < 256; c++) if (gf8Tr(c) === 1) { c0 = c; break; }
  // Tower: GF(2^16) = GF(2^8)[u]/(u^2 + u + c0)
  //        GF(2^32) = GF(2^16)[v]/(v^2 + v + u)  (wait: Tr_{16/2}(u) = Tr_{8/2}(u + u^2) = Tr_{8/2}(c0) = 1!)
  //        GF(2^64) = GF(2^32)[w]/(w^2 + w + v)
  //        GF(2^128) = GF(2^64)[z]/(z^2 + z + w)
  // Every level k (size 2B, 4B, 8B, 16B) uses the EXACT same Karatsuba rule:
  //   (a0 + a1*X)(b0 + b1*X) = (a0*b0 + mulBeta(a1*b1)) + ((a0+a1)*(b0+b1) + a0*b0)*X!
  //   (Because X^2 = X + beta, so a1*b1*X^2 = a1*b1*X + beta*a1*b1, and the middle term is (a0+a1)(b0+b1) - a0*b0 - a1*b1 + a1*b1 = (a0+a1)(b0+b1) + a0*b0!!)
  //   HOLD ON! Notice that X^2 = X + beta cancels the extra a1*b1 XOR in the upper half!! Only 3 muls + 4 XORs + 1 mulBeta!!
  function towerMulBeta(level, bytes) {
    // level 0 (1B): mul by c0 in GF(2^8)
    if (level === 0) return Buffer.from([gf8MulRef(bytes[0], c0)]);
    // level k (2^k B): (x0 + x1*X) * X = x1*beta_{k-1} + (x0 + x1)*X
    const half = bytes.length >> 1;
    const x0 = bytes.subarray(0, half);
    const x1 = bytes.subarray(half);
    const lo = towerMulBeta(level - 1, x1);
    const hi = Buffer.alloc(half);
    for (let i = 0; i < half; i++) hi[i] = x0[i] ^ x1[i];
    return Buffer.concat([lo, hi]);
  }
  function towerMul(level, a, b) {
    if (level === 0) return Buffer.from([gf8MulRef(a[0], b[0])]);
    const half = a.length >> 1;
    const a0 = a.subarray(0, half), a1 = a.subarray(half);
    const b0 = b.subarray(0, half), b1 = b.subarray(half);
    const p0 = towerMul(level - 1, a0, b0);
    const p1 = towerMul(level - 1, a1, b1);
    const sa = Buffer.alloc(half), sb = Buffer.alloc(half);
    for (let i = 0; i < half; i++) { sa[i] = a0[i] ^ a1[i]; sb[i] = b0[i] ^ b1[i]; }
    const p2 = towerMul(level - 1, sa, sb);
    const p1b = towerMulBeta(level - 1, p1);
    const lo = Buffer.alloc(half), hi = Buffer.alloc(half);
    for (let i = 0; i < half; i++) { lo[i] = p0[i] ^ p1b[i]; hi[i] = p2[i] ^ p0[i]; }
    return Buffer.concat([lo, hi]);
  }
  // Build CashVM OP_DEFINE functions for levels 0..4 (GF2^8 .. GF2^128)!
  // Function IDs: 10..14 = MUL_0..MUL_4, 20..23 = BETA_0..BETA_3
  const c0Tab = Buffer.alloc(256);
  for (let i = 0; i < 256; i++) c0Tab[i] = gf8MulRef(i, c0);
  const towerDefs = [];
  // FN 10 = MUL_0 (1B, 1B -> 1B)
  towerDefs.push(asm(
    // a(1B) b(1B)
    Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
    'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
    '2DUP', 'BOOLAND', 'IF',
      logTab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
      'SWAP', logTab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
      'ADD', expTab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP',
    'ELSE', '2DROP', Uint8Array.from([0x00]), 'ENDIF',
  ), 10, 'DEFINE');
  // FN 20 = BETA_0 (1B -> 1B)
  towerDefs.push(asm(
    Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
    c0Tab, 'SWAP', 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP',
  ), 20, 'DEFINE');
  for (let lv = 1; lv <= 4; lv++) {
    const half = 1 << (lv - 1);
    if (lv <= 3) {
      // FN (20+lv) = BETA_lv (2*half B -> 2*half B)
      towerDefs.push(asm(
        half, 'SPLIT', // x0 x1
        'TUCK', 'XOR', // x1 (x0^x1)
        'SWAP', 20 + lv - 1, 'INVOKE', // (x0^x1) lo
        'SWAP', 'CAT', // lo || hi
      ), 20 + lv, 'DEFINE');
    }
    // FN (10+lv) = MUL_lv (2*half B, 2*half B -> 2*half B)
    towerDefs.push(asm(
      // Stack: a b
      half, 'SPLIT', // a b0 b1
      'ROT', half, 'SPLIT', // b0 b1 a0 a1
      // Stack: b0(3) b1(2) a0(1) a1(0)
      // p0 = MUL(a0, b0)
      3, 'PICK', 2, 'PICK', 10 + lv - 1, 'INVOKE', // b0(4) b1(3) a0(2) a1(1) p0(0)
      // p1 = MUL(a1, b1)
      3, 'PICK', 2, 'PICK', 10 + lv - 1, 'INVOKE', // b0(5) b1(4) a0(3) a1(2) p0(1) p1(0)
      // p2 = MUL(a0^a1, b0^b1)
      3, 'ROLL', 3, 'ROLL', 'XOR', // b0(4) b1(3) p0(2) p1(1) (a0^a1)(0)
      4, 'ROLL', 4, 'ROLL', 'XOR', // p0(3) p1(2) (a0^a1)(1) (b0^b1)(0)
      10 + lv - 1, 'INVOKE', // p0(2) p1(1) p2(0)
      // hi = p2 ^ p0; lo = p0 ^ BETA(p1)
      2, 'PICK', 'XOR', // p0 p1 hi
      'SWAP', 20 + lv - 1, 'INVOKE', // p0 hi p1b
      'ROT', 'XOR', // hi lo
      'SWAP', 'CAT', // lo || hi
    ), 10 + lv, 'DEFINE');
  }
  const ta = bigToU128LE(gfA), tb = bigToU128LE(gfB);
  const tc = towerMul(4, ta, tb);
  const towerDefsRaw = asm(...towerDefs);
  const defCostEval = evalScript(asm({ raw: towerDefsRaw }, 1));
  const towerSetup = asm({ raw: towerDefsRaw }, ta, tb);
  const towerKernel = asm(14, 'INVOKE');
  const towerCheck = asm(tc, 'EQUAL');
  const towerBase = {
    baseCost: defCostEval.opCost - 101 + 2 * 116 + 116 + 100,
    baseArith: defCostEval.arith,
    baseInstr: defCostEval.instr - 1 + 4,
    baseIters: 0,
  };
  bench('Binius', 'GF(2^128) mul: Binius Tower Karatsuba (81x GF8)', towerSetup, towerKernel, towerCheck, {
    ...towerBase,
    meta: { defBytes: towerDefsRaw.length, defOpCost: defCostEval.opCost - 101 },
  });
}

// Write JSON summary
const outPath = '/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/bench_results.json';
fs.writeFileSync(outPath, JSON.stringify(results, null, 2));
console.log(`\nWrote ${results.length} verified patched-libauth benchmarks to ${outPath}`);
