// Follow-up optimized CashVM micro-benchmarks (patched libauth = stock BCHN v29.1.0):
// 1. Optimized NTT-domain dot-16 (deferred MOD, pre-unpacked / streaming coeffs) vs Kronecker dot-16
// 2. 2-way Karatsuba Kronecker R_q mul (d=64, B=8)
// 3. GF(2^128) spaced-rep addition (OP_XOR) and 256-entry byte-table unpack (16B -> 128B)
// 4. Sparse ternary challenge mul (e.g. LaBRADOR/Greyhound c with Hamming weight 32 in {-1,0,1} or 64 coeffs in {-2..2})
import fs from 'node:fs';
import crypto from 'node:crypto';

const PATCHED_PATH = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/node_modules/@bitauth/libauth/build/index.js';
const libauth = await import(PATCHED_PATH);
const {
  ConsensusBch2025, createInstructionSetBch2026, createVirtualMachine,
  createTestAuthenticationProgramBch, bigIntToVmNumber, encodeDataPush,
  ripemd160, secp256k1, sha1, sha256,
} = libauth;

const HUGE = Number.MAX_SAFE_INTEGER;
const vmCrypto = { ripemd160, secp256k1, sha1, sha256 };
const looseConsensus = {
  ...ConsensusBch2025,
  baseInstructionCost: 100,
  maximumFunctionIdentifierLength: 7,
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

const OP = {
  0: 0x00, 1: 0x51,
  BEGIN: 0x65, UNTIL: 0x66, TOALTSTACK: 0x6b, FROMALTSTACK: 0x6c,
  '2DROP': 0x6d, '2DUP': 0x6e, DROP: 0x75, DUP: 0x76, NIP: 0x77, OVER: 0x78, PICK: 0x79, ROLL: 0x7a, ROT: 0x7b, SWAP: 0x7c, TUCK: 0x7d,
  CAT: 0x7e, SPLIT: 0x7f, NUM2BIN: 0x80, BIN2NUM: 0x81, AND: 0x84, XOR: 0x86, EQUAL: 0x87,
  '1SUB': 0x8c, LSHIFTNUM: 0x8d, RSHIFTNUM: 0x8e, NOT: 0x91, ADD: 0x93, SUB: 0x94, MUL: 0x95, MOD: 0x97, NUMEQUAL: 0x9c,
};
function asm(...parts) {
  const out = [];
  const add = (p) => {
    if (Array.isArray(p)) { p.forEach(add); return; }
    if (p instanceof Uint8Array) { out.push(...encodeDataPush(p)); return; }
    if (typeof p === 'bigint' || typeof p === 'number') { out.push(...encodeDataPush(bigIntToVmNumber(BigInt(p)))); return; }
    if (typeof p === 'string') { const c = OP[p.replace(/^OP_/, '')]; if (c === undefined) throw new Error('bad op ' + p); out.push(c); return; }
    if (p && p.raw) { out.push(...p.raw); return; }
    throw new Error('bad part');
  };
  parts.forEach(add);
  return Uint8Array.from(out);
}
function evalScript(locking) {
  const prog = createTestAuthenticationProgramBch({ lockingBytecode: locking, unlockingBytecode: new Uint8Array(0), valueSatoshis: 1_000_000n });
  const st = vmLoose.evaluate(prog);
  const top = st.stack[st.stack.length - 1];
  const accepted = st.error === undefined && st.stack.length === 1 && top?.length === 1 && top[0] === 1;
  return { accepted, error: st.error, opCost: st.metrics.operationCost, arith: st.metrics.arithmeticCost, instr: st.metrics.evaluatedInstructionCount, iters: st.metrics.hashDigestIterations };
}
function measureBase(setupAsm, dropCount, checkExtra = 0) {
  const r = evalScript(asm({ raw: setupAsm }, ...Array(dropCount).fill('DROP'), 1));
  if (!r.accepted) throw new Error('base fail: ' + r.error);
  return { baseCost: r.opCost - dropCount * 100 - 101 + checkExtra, baseArith: r.arith, baseInstr: r.instr - dropCount - 1 };
}
const results = [];
function bench(group, name, setupAsm, kernelAsm, checkAsm, base) {
  const r = evalScript(asm({ raw: setupAsm }, { raw: kernelAsm }, { raw: checkAsm }));
  if (!r.accepted) { console.error('[FAIL]', name, r); process.exit(1); }
  const netOp = r.opCost - base.baseCost;
  const netArith = r.arith - base.baseArith;
  const netInstr = r.instr - base.baseInstr;
  results.push({ group, name, netOp, netArith, netInstr, codeB: kernelAsm.length });
  console.log(`[PASS] ${group.padEnd(10)} | ${name.padEnd(50)} | op=${String(netOp).padStart(9)} | arith=${String(netArith).padStart(8)} | instr=${String(netInstr).padStart(5)} | code=${String(kernelAsm.length).padStart(4)} B`);
}

const Q32_NTT = (1n << 32n) - (1n << 20n) + 1n;
function makeRandPoly(d, bound, seed) {
  return Array.from({ length: d }, (_, i) => crypto.createHash('sha256').update(`${seed}:${i}`).digest().readBigUInt64LE(0) % bound);
}
function packKronecker(arr, slotBytes) {
  let acc = 0n;
  const shift = BigInt(8 * slotBytes);
  for (let i = arr.length - 1; i >= 0; i--) acc = (acc << shift) + arr[i];
  return bigIntToVmNumber(acc);
}
function packU32LE(arr) {
  const b = Buffer.alloc(arr.length * 4);
  arr.forEach((v, i) => b.writeUInt32LE(Number(v), i * 4));
  return b;
}
function polyMulNeg(a, b, q) {
  const d = a.length, out = new Array(d).fill(0n);
  for (let i = 0; i < d; i++) for (let j = 0; j < d; j++) {
    const p = a[i] * b[j];
    if (i + j < d) out[i + j] += p; else out[i + j - d] -= p;
  }
  return out.map(x => ((x % q) + q) % q);
}

// 1. Optimized NTT-domain dot-16 (transpose-packed: for each of 64 NTT slots k=0..63, compute sum_{j=0}^{15} A_j[k]*z_j[k] mod q)
// Wait: if z_j[k] (16 values) and A_j[k] (16 values) are fed slot-by-slot (64 bytes each per slot!),
// then inner loop does 16 MUL+ADD with ONLY ONE MOD and ONE NUM2BIN per NTT slot!
// Let's measure the EXACT cost of 16-term NTT pointwise dot product across all 64 slots!
{
  const A = Array.from({ length: 16 }, (_, j) => makeRandPoly(64, Q32_NTT, `nttd:A:${j}`));
  const Z = Array.from({ length: 16 }, (_, j) => makeRandPoly(64, Q32_NTT, `nttd:Z:${j}`));
  const expected = new Array(64).fill(0n);
  // Transpose into slot-major 4B packed buffers (each 64*16*4 = 4096B)
  const bufA = Buffer.alloc(64 * 16 * 4);
  const bufZ = Buffer.alloc(64 * 16 * 4);
  for (let k = 0; k < 64; k++) {
    let acc = 0n;
    for (let j = 0; j < 16; j++) {
      bufA.writeUInt32LE(Number(A[j][k]), (k * 16 + j) * 4);
      bufZ.writeUInt32LE(Number(Z[j][k]), (k * 16 + j) * 4);
      acc = (acc + A[j][k] * Z[j][k]) % Q32_NTT;
    }
    expected[k] = acc;
  }
  // Even faster! Inside each of 64 slots, compute 16-term integer dot product via 4-byte SPLIT + BIN2NUM + MUL + ADD, 1 MOD at end!
  const setup = asm(bufA, bufZ);
  const kernel = asm(
    new Uint8Array(0), 'TOALTSTACK', // alt: outBuf
    64, 'TOALTSTACK', // alt: outBuf slotCnt
    'BEGIN',
      // Stack: bufA bufZ -> compute 16-term dot product -> acc
      0, 'TOALTSTACK', // alt: outBuf slotCnt acc
      16, 'TOALTSTACK', // alt: outBuf slotCnt acc jCnt
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK', // bufA z4; alt: ... jCnt restZ
        'SWAP', 4, 'SPLIT', 'TOALTSTACK', // z4 a4; alt: ... jCnt restZ restA
        Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
        'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM',
        'MUL', // prod
        'FROMALTSTACK', 'FROMALTSTACK', // prod restA restZ
        'ROT', // restA restZ prod
        'FROMALTSTACK', 'FROMALTSTACK', // restA restZ prod jCnt acc
        'ROT', 'ADD', 'TOALTSTACK', // restA restZ jCnt (acc' -> alt)
        '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP', // drop jCnt=0
      'FROMALTSTACK', Q32_NTT, 'MOD', 5, 'NUM2BIN', 4, 'SPLIT', 'DROP', // restA restZ c4
      'FROMALTSTACK', 'FROMALTSTACK', // restA restZ c4 slotCnt outBuf
      'ROT', 'CAT', 'TOALTSTACK', // restA restZ slotCnt (outBuf' -> alt)
      '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    '2DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK',
  );
  const check = asm(packU32LE(expected), 'EQUAL');
  const base = measureBase(setup, 2, 100 + 256 + 100);
  bench('Lattice', 'NTT slot-major dot16 (16*64=1024 muls, 64 MOD)', setup, kernel, check, base);
}

// 2. Karatsuba 2x32 Kronecker R_q mul (d=64, B=8, Ajtai A*z |z|<2^16):
// Split a = a0 + a1*X^32, b = b0 + b1*X^32 (each 32*8 = 256 B!).
// Mod X^64 + 1: a*b = (a0*b0 - a1*b1*X^0? Wait: X^64 = -1, so:
//   p0 = a0*b0 (deg < 64), p1 = a1*b1 (deg < 64), p2 = (a0+a1)*(b0+b1) (deg < 64)
//   In Z[X]/(X^64 + 1): a*b = p0 - p1 + (p2 - p0 - p1)*X^32  mod (X^64 + 1)!
//   Arith cost of 3 muls of 256B x 256B = 3 * 65,536 = 196,608 vs 262,144 (saves 25% on arith!)
//   AND inside a dot-16, we sum p0, p1, p2 across all 16 terms -> 3*16 = 48 muls of 256B x 256B = 3,145,728 arith vs 4,194,304!
{
  const B = 8;
  const a = makeRandPoly(64, Q32_NTT, 'kara:a');
  const b = makeRandPoly(64, 1n << 16n, 'kara:b');
  const exp = polyMulNeg(a, b, Q32_NTT);
  const a0 = packKronecker(a.slice(0, 32), B), a1 = packKronecker(a.slice(32, 64), B);
  const b0 = packKronecker(b.slice(0, 32), B), b1 = packKronecker(b.slice(32, 64), B);
  // Let's compute exact bias per slot for 64 slots of B=8 bytes (64 bits):
  // Max positive/negative slot magnitude before bias: 4 * 32 * 2^32 * 2^16 = 2^55 < 2^62!
  const biasSlot = ((1n << 58n) / Q32_NTT + 2n) * Q32_NTT;
  const bias64 = packKronecker(new Array(64).fill(biasSlot), B);
  const bias32 = packKronecker(new Array(32).fill(biasSlot), B);
  const setup = asm(a0, a1, b0, b1);
  // Stack: a0(3) a1(2) b0(1) b1(0)
  // p0 = a0*b0, p1 = a1*b1, p2 = (a0+a1)*(b0+b1)
  // mid = p2 - p0 - p1 (64 slots of B bytes = 512 B: split into mid_lo(256B) at X^32..X^63 and mid_hi(256B) at X^64..X^95 -> -X^0..X^31!)
  // Wait: mid can have negative slots? NO! p2 - p0 - p1 = a0*b1 + a1*b0 >= 0 ALWAYS!! Every coefficient of mid is NON-NEGATIVE!!
  // Therefore mid has ZERO borrows, splits cleanly at 32*B = 256 bytes into mid_lo (goes to X^32..X^63) and mid_hi (subtracted from X^0..X^31)!
  // Result in X^0..X^63 = (p0 - p1) + (mid_lo << 256B) - mid_hi + BIAS64!
  const kernel = asm(
    3, 'PICK', 2, 'PICK', 'MUL', 'TOALTSTACK', // alt: p0
    2, 'PICK', 1, 'PICK', 'MUL', 'TOALTSTACK', // alt: p0 p1
    'ADD', 'ROT', 'ROT', 'ADD', 'MUL', // p2
    'FROMALTSTACK', 'FROMALTSTACK', // p2 p1 p0
    // mid = p2 - p0 - p1
    'ROT', 'OVER', 'SUB', 2, 'PICK', 'SUB', // p1 p0 mid (all coeffs >= 0!)
    64 * B + 1, 'NUM2BIN', 32 * B, 'SPLIT', // p1 p0 mid_lo(256B) mid_hi(257B)
    'BIN2NUM', 'TOALTSTACK', // alt: mid_hi
    Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', 32 * B * 8, 'LSHIFTNUM', // p1 p0 (mid_lo << 256B)
    'ADD', 'SWAP', 'SUB', 'FROMALTSTACK', 'SUB', // p0 - p1 + (mid_lo<<256B) - mid_hi
    bias64, 'ADD',
    64 * B + 1, 'NUM2BIN',
    new Uint8Array(0), 'TOALTSTACK',
    64, 'TOALTSTACK',
    'BEGIN',
      B, 'SPLIT', 'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', Q32_NTT, 'MOD',
      5, 'NUM2BIN', 4, 'SPLIT', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK',
  );
  const check = asm(packU32LE(exp), 'EQUAL');
  const base = measureBase(setup, 4, 100 + 256 + 100);
  bench('Lattice', 'Rq mul d=64 Ajtai Karatsuba-2x32 Kron (B=8)', setup, kernel, check, base);
}

// 3. GF(2^128) spaced-rep addition (OP_XOR on 128B) + 256-entry byte unpack (16B -> 128B)
{
  const a = Buffer.alloc(128), b = Buffer.alloc(128), c = Buffer.alloc(128);
  for (let i = 0; i < 128; i++) { a[i] = i & 1; b[i] = (i >> 1) & 1; c[i] = a[i] ^ b[i]; }
  const setup = asm(a, b);
  const kernel = asm('XOR');
  const check = asm(c, 'EQUAL');
  const base = measureBase(setup, 2, 100 + 128 + 100);
  bench('Binius', 'GF(2^128) add: Spaced 128B OP_XOR', setup, kernel, check, base);
}
{
  // 256-entry byte -> 8-byte spaced table (2048 B) for 16-iter unpack (16B -> 128B)
  const byteToSp8 = Buffer.alloc(256 * 8);
  for (let v = 0; v < 256; v++) {
    for (let bit = 0; bit < 8; bit++) byteToSp8[v * 8 + bit] = (v >> bit) & 1;
  }
  const in16 = crypto.createHash('sha256').update('gf-unpack').digest().subarray(0, 16);
  const exp128 = Buffer.alloc(128);
  for (let i = 0; i < 16; i++) for (let bit = 0; bit < 8; bit++) exp128[i * 8 + bit] = (in16[i] >> bit) & 1;
  const setup = asm(in16);
  // Keep table on stack once, loop 16 times!
  const kernel = asm(
    byteToSp8, 'SWAP', // tab buf
    new Uint8Array(0), 'TOALTSTACK',
    16, 'TOALTSTACK',
    'BEGIN',
      1, 'SPLIT', // tab b1 rest
      'SWAP', Uint8Array.from([0x00]), 'CAT', 'BIN2NUM', 3, 'LSHIFTNUM', // tab rest (8*b)
      2, 'PICK', 'SWAP', 'SPLIT', 'NIP', 8, 'SPLIT', 'DROP', // tab rest sp8
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    '2DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK',
  );
  const check = asm(exp128, 'EQUAL');
  const base = measureBase(setup, 1, 100 + 128 + 100);
  bench('Binius', 'GF(2^128) unpack 16B->128B (256-entry byte LUT)', setup, kernel, check, base);
}

fs.writeFileSync('/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/bench_results_opt.json', JSON.stringify(results, null, 2));
