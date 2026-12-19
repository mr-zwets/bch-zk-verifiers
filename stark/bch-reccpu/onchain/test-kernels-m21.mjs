// Comprehensive Unit-Test & Real Patched-libauth (`bchStdPatched` & `bchConsPatched`) Benchmark Suite
// for Outer `M0 = 21` (`BCH-RecCPU`) CashVM WHIR Kernels & 10-Input / 11-Input `<= 100,000 B` Budget Audit!
//
// Parameters:
//   LOG_ROWS = 15, N_COLS = 64, N_NEXT = 32, DEG_ZC = 9, M0 = 21, LB0 = 9
//   LOG_N = [30, 28, 27], ds = [2, 1], K = [5, 4, 4], H = [25, 24, 23], Q = [24, 18, 14]
//   m_fin = 8 (a_final = 256 EFs = 6,144 B), 0 B leaf salts, 0 B dummy padding!
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes, hex} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {evaluate, evaluateTx, verifyTx, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';
import {
  P, fMod, fAdd, fSub, fMul, fPow, fInv, twoAdicGen,
  efZero, efOne, efAdd, efSub, efMul, efScale, efSq, efEq,
  sha256, u64le, u32le, u16le, readU64le, readU32le, readEF, encodeEF,
  evalEqJS, evalShiftTJS, evalFinalMleJS, hornerEF, powVecBase, powVecEF, evalPolyEF,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  LOG_ROWS, N_COLS, N_NEXT, DEG_ZC, M0, LB0, LOG_N0, LOG_N1, LOG_N2,
  K0, K1, K2, DS0, DS1, M1, M2, M_FINAL, FINAL_LEN, FINAL_POLY_BYTES,
  TREE0_H, TREE1_H, TREE2_H, LEAF0_ELEMS, LEAF1_ELEMS, LEAF2_ELEMS,
  LEAF0_BYTES, LEAF1_BYTES, LEAF2_BYTES, Q0, Q1, Q2, OUT_EVALS_BYTES, PUB_STMT_BYTES,
  W30_INV, W28_INV, W27_INV, W25, W24, W23, W23_INV, INV_32, INV_16,
  FN_M21, HFN_M21, HOT_GLOBAL_ORDER, maxSibs,
  buildCodeCoreM21, adaptGkr4BlobForCore, adaptRecCpuAirBlobForCore,
  evalW0M21JS, foldLeafBaseK5M21JS, foldLeafEFM21JS, evalFinalPolyRevJS,
  buildWorstCaseMerkleIndices, buildPrunedMerkleFixture,
  buildTree0ShardOps, buildTree1ShardOps, buildTree2ShardOps,
} from './lib/outer_kernels_m21.mjs';
import {GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL, parseProgramDefs} from './lib/compact_v2.mjs';
import {
  PUB_WORDS, gkr4DomainInit, makeBalancedGkr4Instance, proveGkr4JS, verifyGkr4JS,
} from './lib/gkr4_cashvm.mjs';
import {evalRecCpuCombined, buildToyTrace} from './lib/reccpu_air_spec.mjs';

if (!hasPatchedLibauth) {
  throw new Error('Patched @bitauth/libauth required! Expected zk-verifier-bench/node_modules/@bitauth/libauth');
}

const vmStd = 'bchStdPatched';
const vmCons = 'bchConsPatched';
const B0 = Uint8Array.of(0);

const assert = (cond, msg) => { if (!cond) throw new Error('ASSERT FAILED: ' + msg); };
const encodeEFs = (arr) => Uint8Array.from(Buffer.concat(arr.map(encodeEF)));
const encLen = (n) => pushPrefix(n).length + n;

function makeRng(seed) {
  let s = BigInt(seed);
  const next64 = () => {
    s = (s + 0x9e3779b97f4a7c15n) & ((1n << 64n) - 1n);
    let z = s;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & ((1n << 64n) - 1n);
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & ((1n << 64n) - 1n);
    return (z ^ (z >> 31n)) & ((1n << 64n) - 1n);
  };
  const nextF = () => { for (;;) { const v = next64(); if (v < P) return v; } };
  const nextEF = () => [nextF(), nextF(), nextF()];
  const nextBytes = (n) => {
    const out = new Uint8Array(n);
    for (let i = 0; i < n; i += 8) {
      const b = u64le(next64());
      out.set(b.subarray(0, Math.min(8, n - i)), i);
    }
    return out;
  };
  return {next64, nextF, nextEF, nextBytes};
}

class SimpleTranscript {
  constructor(seedLabel) {
    this.st = sha256(Buffer.from(seedLabel));
  }
  observe(bytes) {
    this.st = sha256(this.st, B0, bytes);
  }
  squeezeEF() {
    for (;;) {
      this.st = sha256(this.st, Uint8Array.of(1));
      const v0 = readU64le(this.st, 0);
      const v1 = readU64le(this.st, 8);
      const v2 = readU64le(this.st, 16);
      if (v0 < P && v1 < P && v2 < P) return [v0, v1, v2];
    }
  }
  grindPow(bits) {
    if (bits === 0) return new Uint8Array(0);
    const thresh = (1 << (32 - bits)) >>> 0;
    const buf = new Uint8Array(41);
    buf.set(this.st, 0);
    buf[32] = 3;
    const dv = new DataView(buf.buffer);
    for (let nonce = 0n; ; nonce++) {
      dv.setBigUint64(33, nonce, true);
      const h = sha256(buf);
      if (readU32le(h, 0) < thresh) {
        this.st = h;
        return Uint8Array.from(buf.subarray(33, 41));
      }
    }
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

/**
 * Evaluate a unit-test harness inside a realistic 2-input BCH-2026 transaction where `IN 1` holds
 * `CODE_CORE` (`blob1`) and `IN 0` runs `scriptOps` with `unlockItems`, verifying on BOTH
 * `bchStdPatched` AND `bchConsPatched` (with optional `expectReject`).
 */
function runWithCore(coreInfo, scriptOps, unlockItems = [], {expectReject = false, loose = false} = {}) {
  const coreBlob = coreInfo.blob;
  const hCore = sha256(coreBlob);
  const pCore = pushPrefix(coreBlob.length);
  const role0 = asm(...scriptOps);
  const role1 = asm('DEPTH', 1, 'NUMEQUALVERIFY', 'DROP', 1);
  const fullCore = Uint8Array.from([
    ...coreBlob,
    ...asm('INPUTINDEX', 'IF', {raw: role1}, 'ELSE', {raw: role0}, 'ENDIF'),
  ]);
  const hFull = sha256(fullCore);
  const pFull = pushPrefix(fullCore.length);
  const locking = asm(
    1, 'INPUTBYTECODE', pFull.length, 'SPLIT', 'SWAP', pFull, 'EQUALVERIFY',
    fullCore.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', hFull, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );
  assert(locking.length <= 201, `locking ${locking.length} > 201 B`);
  const unl0 = pushes(unlockItems);
  const unl1 = pushes([fullCore]);
  const tx = {
    sourceOutputs: [
      {lockingBytecode: locking, valueSatoshis: 100_000n},
      {lockingBytecode: locking, valueSatoshis: 100_000n},
    ],
    transaction: {
      version: 2, locktime: 0,
      inputs: [
        {outpointTransactionHash: new Uint8Array(32).fill(0x11), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: unl0},
        {outpointTransactionHash: new Uint8Array(32).fill(0x22), outpointIndex: 1, sequenceNumber: 0, unlockingBytecode: unl1},
      ],
      outputs: [{lockingBytecode: locking, valueSatoshis: 190_000n}],
    },
  };
  const rStd = evaluateTx(tx, loose ? 'looseStdPatched' : vmStd)[0];
  const rCons = evaluateTx(tx, loose ? 'looseStdPatched' : vmCons)[0];
  if (expectReject) {
    assert(!rStd.accepted, `Expected rejection on ${vmStd}, but accepted!`);
    assert(!rCons.accepted, `Expected rejection on ${vmCons}, but accepted!`);
  } else {
    assert(rStd.accepted, `${vmStd} failed: ${rStd.error} (opCost=${rStd.opCost}, budget=${rStd.budget})`);
    assert(rCons.accepted, `${vmCons} failed: ${rCons.error}`);
  }
  return {std: rStd, cons: rCons, fullCoreBytes: fullCore.length};
}

const rng = makeRng(0xBC2026_21_01n);
const kernelBenchRows = [];

console.log('==========================================================================================');
console.log('  Agent W2A: Outer M0=21 (H=[25,24,23], K=[5,4,4], ds=[2,1], Q=[24,18,14], m_fin=8)');
console.log('  CashVM WHIR Kernels Unit Suite & 10-Input / 11-Input <= 100,000 B Budget Audit');
console.log('==========================================================================================');
console.log(`VMs: ${vmStd} & ${vmCons} (BCHN v29.1.0 OP_DEFINE cost model, 800 ops/B)`);
console.log(`Worst-case sibs: H25(12)=${maxSibs(25, 12)} (${maxSibs(25, 12) * 32} B), H25(8)=${maxSibs(25, 8)} (${maxSibs(25, 8) * 32} B), H24(9)=${maxSibs(24, 9)} (${maxSibs(24, 9) * 32} B), H23(7)=${maxSibs(23, 7)} (${maxSibs(23, 7) * 32} B)`);

// =========================================================================
// 1. Build Hierarchical `CODE_CORE` (`blob1`) with `compact_v2.mjs` (`0..9` global IDs!)
// =========================================================================
console.log('\n[1/11] Building hierarchical CODE_CORE (`blob1`, global 0..9, local 10..16 FREE)...');
const core = buildCodeCoreM21({
  finalEvalVariant: 'looped32',
  includeRecCpuExtras: true,
  hierarchical: true,
  compact: true,
  compactMode: 'density',
  maxOpDeltaPerByte: 300,
});
assert(core.bytes <= 9600, `CODE_CORE ${core.bytes} B > 9,600 B`);
// Verify 0..9 are assigned to HOT_GLOBAL_ORDER and 10..16 are 100% vacant!
const coreDefsParsed = parseProgramDefs(core.blob).defs;
const coreDefinedIds = new Set(coreDefsParsed.map((d) => d.id));
for (let i = 0; i < GLOBAL_ONE_BYTE_IDS.length; i++) {
  assert(core.id(HOT_GLOBAL_ORDER[i]) === i, `Hot kernel ${HOT_GLOBAL_ORDER[i]} expected ID ${i}`);
  assert(coreDefinedIds.has(i), `Global ID ${i} missing in CODE_CORE`);
}
for (const lid of LOCAL_ONE_BYTE_POOL) {
  assert(!coreDefinedIds.has(lid), `Local pool ID ${lid} polluted by CODE_CORE!`);
}
console.log(
  `  PASS: CODE_CORE (looped32 + recCpuExtras) = ${core.bytes} B ` +
  `(base=${core.compactStats.compactedBaseBytes} B [raw ${core.compactStats.rawBaseBytes} B, saved ${core.compactStats.savedBytes} B, ${core.compactStats.outlinesAdded} outlines] ` +
  `+ lazy recCpuExtras=${core.extrasDefBytes} B) <= 9,600 B | 0..9 global pinned, 10..16 100% FREE!`,
);

// =========================================================================
// 2. 25-bit `POW25` (`MK_POW` + `POW25`: ZERO squarings, exact for H=25/24/23!)
// =========================================================================
console.log('\n[2/11] Testing 25-bit MK_POW + POW25 across W30_INV (H=25), W28_INV (H=24), W27_INV (H=23)...');
{
  const F = (x) => core.id(x);
  const cases = [
    ['W30_INV (25-bit)', W30_INV, [0, 1, 15, 16, 255, (1 << 20) - 1, 1 << 20, (1 << 24) - 1, 1 << 24, (1 << 24) + 12345, (1 << 25) - 1, 0x1a5b3c7]],
    ['W28_INV (24-bit)', W28_INV, [0, 1, (1 << 23) - 1, 1 << 23, (1 << 24) - 1, 0x9e3779]],
    ['W27_INV (23-bit)', W27_INV, [0, 1, (1 << 22) - 1, 1 << 22, (1 << 23) - 1, 0x456789]],
  ];
  let pow25Ops12 = 0;
  for (const [label, base, exps] of cases) {
    const ops = [
      'DROP',
      base, 6, F(FN_M21.MK_POW), 'INVOKE',
      ...exps.flatMap((e) => [e, F(FN_M21.POW25), 'INVOKE', fPow(base, e), 'NUMEQUALVERIFY']),
      '2DROP', '2DROP', '2DROP', 'DROP',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ];
    const r = runWithCore(core, ops, [new Uint8Array(600)]);
    if (exps.length === 12) pow25Ops12 = r.std.opCost;
    console.log(`  PASS: ${label} (${exps.length} edge+random exps incl. 0, 2^24, 2^25-1) | ops=${r.std.opCost.toLocaleString()}`);
  }
  kernelBenchRows.push(['MK_POW + 12x POW25 (H=25)', 12, pow25Ops12]);
}

// =========================================================================
// 3. `MERKLE_PRUNED` at H=25 (12 & 8 leaves), H=24 (9 leaves), H=23 (7 leaves) + Tamper Rejection
// =========================================================================
console.log('\n[3/11] Testing MERKLE_PRUNED at worst-case H=25 (12 & 8), H=24 (9), H=23 (7) + tamper check...');
{
  const F = (x) => core.id(x);
  const merkleSpecs = [
    ['H=25, k=12 (T0 2-shard)', 25, 12],
    ['H=25, k=8  (T0 3-shard)', 25, 8],
    ['H=24, k=9  (T1 2-shard)', 24, 9],
    ['H=23, k=7  (T2 2-shard)', 23, 7],
  ];
  for (const [label, H, k] of merkleSpecs) {
    const idxs = buildWorstCaseMerkleIndices(H, k);
    const leafHashes = idxs.map((idx) => sha256(u32le(idx), Buffer.from(`leaf-h${H}`)));
    const fix = buildPrunedMerkleFixture(H, idxs, leafHashes);
    const expectedSibs = maxSibs(H, k);
    assert(fix.sibs.length === expectedSibs, `${label}: sibs=${fix.sibs.length} != maxSibs=${expectedSibs}`);

    const ops = [
      // Stack in: [root, layerBlob, sibsBlob] -> [root, H, layerBlob, sibsBlob]
      H, 'ROT', 'ROT',
      F(FN_M21.MERKLE_PRUNED), 'INVOKE',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ];
    const r = runWithCore(core, ops, [fix.root, fix.layerBlob, fix.sibsBlob]);
    console.log(
      `  PASS: ${label.padEnd(23)} | sibs=${String(fix.sibs.length).padStart(3)} (${String(fix.sibsBlob.length).padStart(4)} B) ` +
      `| ops=${r.std.opCost.toLocaleString().padStart(9)} (${r.std.opPct}%) | hashIters=${r.std.iters}/${r.std.hashBudget} (${r.std.hashPct}%)`,
    );
    kernelBenchRows.push([`MERKLE_PRUNED ${label}`, fix.sibsBlob.length, r.std.opCost]);

    // Adversarial tamper check: flip 1 bit in last sibling -> MUST REJECT!
    const badSibs = Uint8Array.from(fix.sibsBlob);
    badSibs[badSibs.length - 1] ^= 1;
    runWithCore(core, ops, [fix.root, fix.layerBlob, badSibs], {expectReject: true});
  }
  console.log('  PASS: 4/4 tampered Merkle sibling proofs REJECTED on both bchStdPatched & bchConsPatched!');
}

// =========================================================================
// 4. `PACK_FP(256)` + `FINAL_EVAL(256)` (`m_fin = 8`, 256 EFs = 6,144 B) — Variant Shootout!
// =========================================================================
console.log('\n[4/11] Benchmarking PACK_FP(256) + 7x FINAL_EVAL(256) (GH=16/GG=16 vs GH=32/GG=8, looped vs unrolled)...');
const finalEvalBench = {};
{
  const coeffs256 = Array.from({length: FINAL_LEN}, () => rng.nextEF());
  // Worst-case stress test: all (P-1, P-1, P-1) limbs to prove ZERO 17B-slot overflow!
  const stress256 = Array.from({length: FINAL_LEN}, () => [P - 1n, P - 1n, P - 1n]);
  const aFinalBytes = encodeEFs(coeffs256);
  const stressBytes = encodeEFs(stress256);
  const us7 = Array.from({length: 7}, (_, k) => fPow(W23_INV, 1000 + k * 999983));

  for (const variant of ['looped16', 'looped32', 'unrolled16', 'unrolled32']) {
    const cVar = buildCodeCoreM21({
      finalEvalVariant: variant,
      includeRecCpuExtras: true,
      hierarchical: true,
      compact: true,
    });
    const F = (x) => cVar.id(x);
    const makeOps = (coeffs) => [
      F(FN_M21.PACK_FP), 'INVOKE',
      ...us7.flatMap((u) => {
        const {uPow255, val} = evalFinalPolyRevJS(coeffs, u);
        return [
          u, F(FN_M21.FINAL_EVAL), 'INVOKE',
          val[2], 'NUMEQUALVERIFY', val[1], 'NUMEQUALVERIFY', val[0], 'NUMEQUALVERIFY',
          uPow255, 'NUMEQUALVERIFY',
        ];
      }),
      128, 'BEGIN', 'ROT', 'DROP', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ];
    const rRand = runWithCore(cVar, makeOps(coeffs256), [aFinalBytes]);
    const rStress = runWithCore(cVar, makeOps(stress256), [stressBytes]);
    finalEvalBench[variant] = {coreBytes: cVar.bytes, ops7: rRand.std.opCost};
    console.log(
      `  PASS: ${variant.padEnd(10)} | CODE_CORE=${String(cVar.bytes).padStart(4)} B ` +
      `| PACK+7xFINAL_EVAL ops=${rRand.std.opCost.toLocaleString().padStart(9)} ` +
      `| worst-case (P-1) stress: PASS (${rStress.std.opCost.toLocaleString()} ops)`,
    );
  }
  kernelBenchRows.push(['PACK_FP(256) + 7x FINAL_EVAL(looped32)', FINAL_POLY_BYTES, finalEvalBench.looped32.ops7]);
  kernelBenchRows.push(['PACK_FP(256) + 7x FINAL_EVAL(unrolled32)', FINAL_POLY_BYTES, finalEvalBench.unrolled32.ops7]);
}

// =========================================================================
// 5. `EVAL_FINAL_MLE(8)` (`256` EFs = `6,144 B` at `r_fin[8]` = `192 B` + stress & non-canon reject)
// =========================================================================
console.log('\n[5/11] Testing EVAL_FINAL_MLE(8) (256 EFs = 6,144 B) + worst-case (P-1) + non-canonical rejection...');
{
  const F = (x) => core.id(x);
  const coeffs256 = Array.from({length: FINAL_LEN}, () => rng.nextEF());
  const alphaFin8 = Array.from({length: M_FINAL}, () => rng.nextEF());
  const aFinalBytes = encodeEFs(coeffs256);
  const alphaBytes = encodeEFs(alphaFin8);
  const exp = evalFinalMleJS(aFinalBytes, alphaFin8);

  const ops = [
    F(FN_M21.EVAL_FINAL_MLE), 'INVOKE',
    exp[2], 'NUMEQUALVERIFY', exp[1], 'NUMEQUALVERIFY', exp[0], 'NUMEQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  const r = runWithCore(core, ops, [aFinalBytes, alphaBytes]);

  // Worst-case (P-1, P-1, P-1) overflow check across all 8 folding rounds!
  const stressA = encodeEFs(Array.from({length: FINAL_LEN}, () => [P - 1n, P - 1n, P - 1n]));
  const stressR = encodeEFs(Array.from({length: M_FINAL}, () => [P - 1n, P - 1n, P - 1n]));
  const expStress = evalFinalMleJS(stressA, Array.from({length: M_FINAL}, () => [P - 1n, P - 1n, P - 1n]));
  runWithCore(core, [
    F(FN_M21.EVAL_FINAL_MLE), 'INVOKE',
    expStress[2], 'NUMEQUALVERIFY', expStress[1], 'NUMEQUALVERIFY', expStress[0], 'NUMEQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ], [stressA, stressR]);

  // Non-canonical limb == P at last EF must be REJECTED!
  const badA = Uint8Array.from(aFinalBytes);
  badA.set(u64le(P), FINAL_POLY_BYTES - 8);
  runWithCore(core, ops, [badA, alphaBytes], {expectReject: true});

  console.log(`  PASS: EVAL_FINAL_MLE(8) bit-exact (random + (P-1) stress + non-canon reject) | ops=${r.std.opCost.toLocaleString()}`);
  kernelBenchRows.push(['EVAL_FINAL_MLE(8) (6,144 B)', FINAL_POLY_BYTES, r.std.opCost]);
}

// =========================================================================
// 6. `EVAL_W0_M21` (`LOG_ROWS=15, N_COLS=64, N_NEXT=32, M0=21`) & `EVAL_SHIFT_T_15` (`L=15`)
// =========================================================================
console.log('\n[6/11] Testing EVAL_W0_M21 (M0=21, L=15) & EVAL_SHIFT_T_15 (L=15, 360 B)...');
{
  const F = (x) => core.id(x);
  const z21 = Array.from({length: M0}, () => rng.nextEF());
  const rZc15 = Array.from({length: LOG_ROWS}, () => rng.nextEF());
  const rSh15 = Array.from({length: LOG_ROWS}, () => rng.nextEF());
  const gammaCol = rng.nextEF(), betaSh = rng.nextEF(), eta = rng.nextEF();
  const expW0 = evalW0M21JS(z21, rZc15, rSh15, gammaCol, betaSh, eta);

  const rW0 = runWithCore(core, [
    F(FN_M21.EVAL_W0_M21), 'INVOKE',
    expW0[2], 'NUMEQUALVERIFY', expW0[1], 'NUMEQUALVERIFY', expW0[0], 'NUMEQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ], [encodeEFs(z21), encodeEFs(rZc15), encodeEFs(rSh15), encodeEF(gammaCol), encodeEF(betaSh), encodeEF(eta)]);

  const expT = evalShiftTJS(rZc15, rSh15);
  const rT = runWithCore(core, [
    'DROP',
    F(FN_M21.EVAL_SHIFT_T_15), 'INVOKE',
    encodeEF(expT), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ], [encodeEFs(rZc15), encodeEFs(rSh15), new Uint8Array(600)]);

  console.log(`  PASS: EVAL_W0_M21 bit-exact | ops=${rW0.std.opCost.toLocaleString()}`);
  console.log(`  PASS: EVAL_SHIFT_T_15 bit-exact | ops=${rT.std.opCost.toLocaleString()}`);
  kernelBenchRows.push(['EVAL_W0_M21 (M0=21, L=15)', 504 + 720, rW0.std.opCost]);
  kernelBenchRows.push(['EVAL_SHIFT_T_15 (L=15)', 720, rT.std.opCost]);
}

// =========================================================================
// 7. `SC_DEG9(15)`, `SC_DEG2(15 / 5 w/ PoW / 8)`, `HORNER_BLOB_CANON(64 & 32)`, `SQZ_Q_VERIFY`
// =========================================================================
console.log('\n[7/11] Testing SC_DEG9(15), SC_DEG2(15/5+PoW/8), HORNER_BLOB_CANON(64 & 32), SQZ_Q_VERIFY(24/18/14)...');
{
  const F = (x) => core.id(x);

  // 7a. SC_DEG9(15) (15 x 216 B = 3,240 B)
  {
    const tr = new SimpleTranscript('sc-deg9-m21-test');
    const stInit = Uint8Array.from(tr.st);
    const chunks = [];
    let cl = efZero();
    const rOut = [];
    for (let i = 0; i < LOG_ROWS; i++) {
      const c0 = rng.nextEF();
      const hi = Array.from({length: DEG_ZC - 1}, () => rng.nextEF()); // c2..c9 (8 EFs)
      const gBytes = encodeEFs([c0, ...hi]);
      chunks.push(gBytes);
      tr.observe(gBytes);
      let sumHi = efZero();
      for (const h of hi) sumHi = efAdd(sumHi, h);
      const c1 = efSub(efSub(cl, efAdd(c0, c0)), sumHi);
      const ri = tr.squeezeEF();
      rOut.push(ri);
      cl = evalPolyEF([c0, c1, ...hi], ri);
    }
    const stream = Uint8Array.from(Buffer.concat(chunks));
    const r = runWithCore(core, [
      // [stream, stInit] -> [rounds=15, stream, stInit, 0, 0, 0]
      LOG_ROWS, 'ROT', 'ROT', 0, 0, 0,
      F(FN_M21.SC_DEG9), 'INVOKE',
      encodeEFs(rOut), 'EQUALVERIFY',
      cl[2], 'NUMEQUALVERIFY', cl[1], 'NUMEQUALVERIFY', cl[0], 'NUMEQUALVERIFY',
      tr.st, 'EQUALVERIFY',
      'SIZE', 'NIP', 'NOT', 'VERIFY',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ], [stream, stInit]);
    console.log(`  PASS: SC_DEG9(15) (${stream.length} B) bit-exact | ops=${r.std.opCost.toLocaleString()}`);
    kernelBenchRows.push(['SC_DEG9(15) (3,240 B)', stream.length, r.std.opCost]);
  }

  // 7b. SC_DEG2(15, thresh=0) + SC_DEG2(5, PoW 8-bit) + SC_DEG2(8, thresh=0)
  for (const [label, rounds, powBits] of [['SC_DEG2(15) Shift', 15, 0], ['SC_DEG2(5) Fold+PoW', 5, 8], ['SC_DEG2(8) Final', 8, 0]]) {
    const tr = new SimpleTranscript(`sc-deg2-${label}`);
    const stInit = Uint8Array.from(tr.st);
    const clInit = rng.nextEF();
    let cl = clInit;
    const chunks = [];
    const rOut = [];
    for (let i = 0; i < rounds; i++) {
      const c0 = rng.nextEF(), c2 = rng.nextEF();
      const g48 = encodeEFs([c0, c2]);
      chunks.push(g48);
      tr.observe(g48);
      if (powBits > 0) chunks.push(tr.grindPow(powBits));
      const c1 = efSub(efSub(cl, efAdd(c0, c0)), c2);
      const ri = tr.squeezeEF();
      rOut.push(ri);
      cl = evalPolyEF([c0, c1, c2], ri);
    }
    const stream = Uint8Array.from(Buffer.concat(chunks));
    const thresh = powBits > 0 ? ((1 << (32 - powBits)) >>> 0) : 0;
    const r = runWithCore(core, [
      'DROP',
      thresh, rounds, 3, 'ROLL', 3, 'ROLL', clInit[0], clInit[1], clInit[2],
      F(FN_M21.SC_DEG2), 'INVOKE',
      encodeEFs(rOut), 'EQUALVERIFY',
      cl[2], 'NUMEQUALVERIFY', cl[1], 'NUMEQUALVERIFY', cl[0], 'NUMEQUALVERIFY',
      tr.st, 'EQUALVERIFY',
      'SIZE', 'NIP', 'NOT', 'VERIFY',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ], [stream, stInit, new Uint8Array(600)]);
    console.log(`  PASS: ${label.padEnd(20)} (${String(stream.length).padStart(3)} B) bit-exact | ops=${r.std.opCost.toLocaleString()}`);
    kernelBenchRows.push([label, stream.length, r.std.opCost]);
  }

  // 7c. HORNER_BLOB_CANON (64 cols = 1,536 B & 32 next cols = 768 B + non-canon reject)
  for (const [label, nCols] of [['HORNER_BLOB_CANON(64 cols)', N_COLS], ['HORNER_BLOB_CANON(32 next)', N_NEXT]]) {
    const vals = Array.from({length: nCols}, () => rng.nextEF());
    const alpha = rng.nextEF();
    const blob = encodeEFs(vals);
    const exp = hornerEF(vals, alpha);
    const ops = [
      'DROP',
      alpha[0], alpha[1], alpha[2], F(FN_M21.COLSK), 'INVOKE',
      F(HFN_M21.HORNER_BLOB_CANON), 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ];
    const r = runWithCore(core, ops, [blob, new Uint8Array(400)]);
    const bad = Uint8Array.from(blob);
    bad.set(u64le(P), 0);
    runWithCore(core, ops, [bad, new Uint8Array(400)], {expectReject: true});
    console.log(`  PASS: ${label.padEnd(26)} (${blob.length} B) bit-exact + non-canon reject | ops=${r.std.opCost.toLocaleString()}`);
    kernelBenchRows.push([label, blob.length, r.std.opCost]);
  }

  // 7d. SQZ_Q_VERIFY for (Q0=24, H0=25), (Q1=18, H1=24), (Q2=14, H2=23)
  for (const [label, Q, H] of [['SQZ_Q_VERIFY(Q0=24,H=25)', Q0, TREE0_H], ['SQZ_Q_VERIFY(Q1=18,H=24)', Q1, TREE1_H], ['SQZ_Q_VERIFY(Q2=14,H=23)', Q2, TREE2_H]]) {
    const tr = new SimpleTranscript(`sqz-q-${Q}-${H}`);
    const stInit = Uint8Array.from(tr.st);
    const qRaw = tr.squeezeQueries(Q, (1 << H) - 1);
    const qUnique = [...new Set(qRaw)].sort((a, b) => a - b);
    const qUniqueBlob = Uint8Array.from(Buffer.concat(qUnique.map(u32le)));
    const mapBlob = Uint8Array.from(qRaw.map((v) => qUnique.indexOf(v)));
    const r = runWithCore(core, [
      'DROP',
      // Stack in: [stInit, qUniqueBlob, mapBlob] -> [stInit, Q, 1<<H, qUniqueBlob, mapBlob]
      'ROT', Q, 1 << H, 4, 'ROLL', 4, 'ROLL',
      F(FN_M21.SQZ_Q_VERIFY), 'INVOKE',
      tr.st, 'EQUALVERIFY',
      'DEPTH', 'NOT', 'VERIFY', 1,
    ], [stInit, qUniqueBlob, mapBlob, new Uint8Array(400)]);
    console.log(`  PASS: ${label} (unique=${qUnique.length}/${Q}) bit-exact | ops=${r.std.opCost.toLocaleString()}`);
    kernelBenchRows.push([label, qUniqueBlob.length + mapBlob.length, r.std.opCost]);
  }
}

// =========================================================================
// 8. Full Tree Shard End-to-End Benchmarks (`TREE-0`, `TREE-1`, `TREE-2`) on `bchStdPatched`
// =========================================================================
console.log('\n[8/11] Running FULL end-to-end TREE-0 (12 & 8 leaves), TREE-1 (9), TREE-2 (7) shards on bchStdPatched...');

function makeTree0ShardFixture(k, lo = 0) {
  const idxs = buildWorstCaseMerkleIndices(TREE0_H, k);
  const leaves = idxs.map(() => Uint8Array.from(Buffer.concat(Array.from({length: LEAF0_ELEMS}, () => u64le(rng.nextF())))));
  const leafHashes = leaves.map((l) => sha256(l));
  const fix = buildPrunedMerkleFixture(TREE0_H, idxs, leafHashes);
  const alphas0 = Array.from({length: K0}, () => rng.nextEF());
  const z1 = Array.from({length: M1}, () => rng.nextEF());
  const gamma0 = rng.nextEF();
  let gp = efSq(gamma0);
  for (let i = 0; i < lo; i++) gp = efMul(gp, gamma0);
  const gpInit = gp;
  let sumS = efZero(), sumW = efZero();
  for (let i = 0; i < k; i++) {
    const folded = foldLeafBaseK5M21JS(leaves[i], idxs[i], alphas0);
    const uBase = fPow(W25, idxs[i]);
    const eqW = evalEqJS(powVecBase(uBase, M1), z1);
    sumS = efAdd(sumS, efMul(gp, folded));
    sumW = efAdd(sumW, efMul(gp, eqW));
    gp = efMul(gp, gamma0);
  }
  return {
    idxs, fix,
    unlockItems: [
      encodeEF(sumS), encodeEF(sumW), fix.root, encodeEFs(alphas0), encodeEFs(z1),
      encodeEF(gamma0), encodeEF(gpInit),
      Uint8Array.from(Buffer.concat(idxs.map(u32le))),
      Uint8Array.from(Buffer.concat(leaves)),
      fix.sibsBlob,
    ],
  };
}

function makeTree1ShardFixture(k, lo = 0) {
  const idxs = buildWorstCaseMerkleIndices(TREE1_H, k);
  const leaves = idxs.map(() => encodeEFs(Array.from({length: LEAF1_ELEMS}, () => rng.nextEF())));
  const leafHashes = leaves.map((l) => sha256(l));
  const fix = buildPrunedMerkleFixture(TREE1_H, idxs, leafHashes);
  const alphas1 = Array.from({length: K1}, () => rng.nextEF());
  const z2 = Array.from({length: M2}, () => rng.nextEF());
  const gamma1 = rng.nextEF();
  let gp = efSq(gamma1);
  for (let i = 0; i < lo; i++) gp = efMul(gp, gamma1);
  const gpInit = gp;
  let sumS = efZero(), sumW = efZero();
  for (let i = 0; i < k; i++) {
    const folded = foldLeafEFM21JS(leaves[i], idxs[i], alphas1, LOG_N1);
    const uBase = fPow(W24, idxs[i]);
    const eqW = evalEqJS(powVecBase(uBase, M2), z2);
    sumS = efAdd(sumS, efMul(gp, folded));
    sumW = efAdd(sumW, efMul(gp, eqW));
    gp = efMul(gp, gamma1);
  }
  return {
    idxs, fix,
    unlockItems: [
      encodeEF(sumS), encodeEF(sumW), fix.root, encodeEFs(alphas1), encodeEFs(z2),
      encodeEF(gamma1), encodeEF(gpInit),
      Uint8Array.from(Buffer.concat(idxs.map(u32le))),
      Uint8Array.from(Buffer.concat(leaves)),
      fix.sibsBlob,
    ],
  };
}

function makeTree2ShardFixture(k) {
  const idxs = buildWorstCaseMerkleIndices(TREE2_H, k);
  const coeffs256 = Array.from({length: FINAL_LEN}, () => rng.nextEF());
  const aFinalBytes = encodeEFs(coeffs256);
  const alphas2 = Array.from({length: K2}, () => rng.nextEF());
  // Construct genuine 16-EF coset leaves whose K2=4 fold equals a_final(W23^idx) = a_final(1 / W23_INV^idx)!
  // Note: foldLeafEF(const leaf = [v, v, ..., v]) == v! (Because diff = v - v = 0 at every level, sumH = (v+v)/2 = v!)
  // To also exercise non-zero butterfly diffs at every level, we construct a degree-15 polynomial matching
  // target v at fold(alphas2), OR adjust leaf[0] and leaf[1] with an exact linear offset whose fold is 0!
  const leaves = idxs.map((idx) => {
    const u = fPow(W23, idx);
    const target = evalPolyEF(coeffs256, [u, 0n, 0n]);
    // Start with random leaf[0..15], compute its fold fRand, then add (target - fRand) to every entry -> exact fold == target!
    const rawEfs = Array.from({length: LEAF2_ELEMS}, () => rng.nextEF());
    const fRand = foldLeafEFM21JS(encodeEFs(rawEfs), idx, alphas2, LOG_N2);
    const delta = efSub(target, fRand);
    const fixedEfs = rawEfs.map((e) => efAdd(e, delta));
    const leafBytes = encodeEFs(fixedEfs);
    assert(efEq(foldLeafEFM21JS(leafBytes, idx, alphas2, LOG_N2), target), 'Tree2 synthetic leaf fold mismatch!');
    return leafBytes;
  });
  const leafHashes = leaves.map((l) => sha256(l));
  const fix = buildPrunedMerkleFixture(TREE2_H, idxs, leafHashes);
  return {
    idxs, fix, aFinalBytes,
    unlockItems: [
      aFinalBytes, fix.root, encodeEFs(alphas2),
      Uint8Array.from(Buffer.concat(idxs.map(u32le))),
      Uint8Array.from(Buffer.concat(leaves)),
      fix.sibsBlob,
    ],
  };
}

const t0Fix12 = makeTree0ShardFixture(12, 0);
const t0Fix8  = makeTree0ShardFixture(8, 0);
const t1Fix9  = makeTree1ShardFixture(9, 0);
const t2Fix7  = makeTree2ShardFixture(7);

const t0Ops = buildTree0ShardOps(core);
const t1Ops = buildTree1ShardOps(core);
const t2Ops = buildTree2ShardOps(core);

// Measure each full shard (note: pass loose=true only for raw op-cost when unlockItems includes shared params > 10KB,
// then verify STRICT bchStdPatched & bchConsPatched in the real multi-input tx audit below!)
const t0_12_raw = runWithCore(core, t0Ops, t0Fix12.unlockItems, {loose: true});
const t0_8_raw  = runWithCore(core, t0Ops, t0Fix8.unlockItems);
const t1_9_raw  = runWithCore(core, t1Ops, t1Fix9.unlockItems, {loose: true});
const t2_7_raw  = runWithCore(core, t2Ops, t2Fix7.unlockItems, {loose: true});

// Also measure TREE-2 with unrolled32 vs looped32!
const coreUnr32 = buildCodeCoreM21({finalEvalVariant: 'unrolled32', includeRecCpuExtras: true, hierarchical: true, compact: true});
const t2_7_unr32 = runWithCore(coreUnr32, buildTree2ShardOps(coreUnr32), t2Fix7.unlockItems, {loose: true});

console.log(`  PASS: TREE-0 (12 leaves, H=25, 256 sibs=8192 B) bit-exact | ops=${t0_12_raw.std.opCost.toLocaleString()}`);
console.log(`  PASS: TREE-0 ( 8 leaves, H=25, 176 sibs=5632 B) bit-exact | ops=${t0_8_raw.std.opCost.toLocaleString()}`);
console.log(`  PASS: TREE-1 ( 9 leaves, H=24, 187 sibs=5984 B) bit-exact | ops=${t1_9_raw.std.opCost.toLocaleString()}`);
console.log(`  PASS: TREE-2 ( 7 leaves, H=23, 141 sibs=4512 B, looped32)   bit-exact | ops=${t2_7_raw.std.opCost.toLocaleString()}`);
console.log(`  PASS: TREE-2 ( 7 leaves, H=23, 141 sibs=4512 B, unrolled32) bit-exact | ops=${t2_7_unr32.std.opCost.toLocaleString()}`);

// =========================================================================
// 9. Interop Verification: Gate 0a (`gkr4_cashvm`) + Wave 1A (`reccpu_air_cashvm`) on Shared Hierarchical `CODE_CORE`!
// =========================================================================
console.log('\n[9/11] Verifying Gate 0a GKR4 (L=15) & Wave 1A RecCPU_AIR (L=15) on SHARED hierarchical CODE_CORE (0..9)...');
const gkrAdapted = adaptGkr4BlobForCore(core, {logLeaves: LOG_ROWS, maxOpDeltaPerByte: 250});
const toyTrace = buildToyTrace({logRows: 12});
const airAdapted = adaptRecCpuAirBlobForCore(core, {romHash: toyTrace.romHash, logRows: LOG_ROWS, entryId: 98});

// Build real GKR4 (L=15) witness
const rt0Gkr = sha256(Buffer.from('bch-reccpu-m21-gkr4-rt0'));
const stInitGkr = gkr4DomainInit(LOG_ROWS, rt0Gkr);
const pubStmt128 = Uint8Array.from(Buffer.concat(Array.from({length: PUB_WORDS}, (_, i) => u64le(rng.nextF()))));
const {pLeaves, qLeaves} = makeBalancedGkr4Instance(LOG_ROWS, pubStmt128, stInitGkr);
const gkrProved = proveGkr4JS(LOG_ROWS, pLeaves, qLeaves, pubStmt128, stInitGkr);
const gkrVerified = verifyGkr4JS(LOG_ROWS, gkrProved.proofBytes, pubStmt128, stInitGkr);
const gkrOutHash = sha256(gkrVerified.stFinal, gkrVerified.rLeafBytes, gkrVerified.finalClaimBytes, gkrVerified.lamFinalBytes);

// Build real RecCPU_AIR (L=15) witness
const airRzc = Array.from({length: LOG_ROWS}, () => rng.nextEF());
const airRlf = Array.from({length: LOG_ROWS}, () => rng.nextEF());
const airCol = Array.from({length: N_COLS}, () => rng.nextEF());
const airNxt = Array.from({length: N_NEXT}, () => rng.nextEF());
const airChals = {alphaAir: rng.nextEF(), gamma: rng.nextEF(), beta: rng.nextEF(), lam: rng.nextEF()};
const airExp = evalRecCpuCombined(airRzc, airRlf, airCol, airNxt, toyTrace.romHash, airChals);
const airExp48 = Uint8Array.from([...encodeEF(airExp.airV), ...encodeEF(airExp.leafEqComb)]);

// Run GKR4 on hierarchical CODE_CORE (w/ realistic 1,536 B T0 leaf spill -> IN 2 = ~9,707 B!)
{
  const hGkr = sha256(gkrAdapted.blob);
  const rGkr = runWithCore(core, [
    'DROP', // drop 1,536 B companion T0 leaves
    'SWAP', 'DUP', 'SHA256', hGkr, 'EQUALVERIFY',
    -2, 'DEFINE', -2, 'INVOKE',
    stInitGkr, pubStmt128, 'ROT',
    gkrAdapted.entryId, 'INVOKE',
    'CAT', 'CAT', 'CAT', 'SHA256', gkrOutHash, 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ], [gkrAdapted.blob, gkrProved.proofBytes, new Uint8Array(1536)]);
  console.log(
    `  PASS: GKR4 (L=15) on hierarchical CODE_CORE | blob_gkr4=${gkrAdapted.blob.length} B (saved ${gkrAdapted.savedBytes} B vs 877 B) ` +
    `| IN2=${rGkr.std.unlocking} B | ops=${rGkr.std.opCost.toLocaleString()}/${rGkr.std.budget.toLocaleString()} (${rGkr.std.opPct}%) | bchCons=PASS`,
  );
}

// Run RecCPU_AIR on hierarchical CODE_CORE via lazy LOAD_RECCPU_EXTRAS!
{
  const hAir = sha256(airAdapted.blob);
  const airArgs = Uint8Array.from([
    ...encodeEFs(airRzc), ...encodeEFs(airRlf),
    ...encodeEFs(airCol), ...encodeEFs(airNxt),
    ...encodeEFs([airChals.alphaAir, airChals.gamma, airChals.beta, airChals.lam]),
  ]); // 3,120 B (in real tx: rZc/rLeaf/chals come from IN 0 shared, col/nxt come from IN 1 outEvals!)
  const rAir = runWithCore(core, [
    // Stack: [blob_air, airArgs(3120)] -> split airArgs cleanly
    'SWAP', 'DUP', 'SHA256', hAir, 'EQUALVERIFY',
    core.id(FN_M21.LOAD_RECCPU_EXTRAS), 'INVOKE',
    -2, 'DEFINE', -2, 'INVOKE',
    360, 'SPLIT', 360, 'SPLIT', 1536, 'SPLIT', 768, 'SPLIT',
    airAdapted.entryId, 'INVOKE',
    airExp48, 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ], [airAdapted.blob, airArgs]);
  console.log(
    `  PASS: RecCPU_AIR (L=15) on hierarchical CODE_CORE | blob_air=${airAdapted.blob.length} B (saved ${airAdapted.savedBytes} B vs ${airAdapted.rawBytes} B) ` +
    `| IN3=${rAir.std.unlocking} B | ops=${rAir.std.opCost.toLocaleString()}/${rAir.std.budget.toLocaleString()} (${rAir.std.opPct}%) | bchCons=PASS`,
  );
}

// =========================================================================
// 10. REAL END-TO-END 10-INPUT & 11-INPUT `<= 100,000 B` TRANSACTION BIN-PACKING AUDIT!
// =========================================================================
console.log('\n[10/11] Building & Executing FULL REAL 10-INPUT and 11-INPUT BCH-2026 Transactions on bchStdPatched & bchConsPatched...');

function buildCompleteAuditTx({mode, finalEvalVariant = 'looped32'}) {
  // mode = '10in' (T0: 12+12, T1: 9+9, T2: 7+7) OR '11in' (T0: 8+8+8, T1: 9+9, T2: 7+7)
  const is11 = mode === '11in';
  const nInputs = is11 ? 11 : 10;

  // Build base CODE_CORE (with density-compacted recCpuExtras!)
  const baseCore = buildCodeCoreM21({
    finalEvalVariant,
    includeRecCpuExtras: true,
    hierarchical: true,
    compact: true,
    compactMode: 'density',
    maxOpDeltaPerByte: 300,
  });
  const F = (orig) => baseCore.id(orig);
  const gkr = adaptGkr4BlobForCore(baseCore, {logLeaves: LOG_ROWS, maxOpDeltaPerByte: 250});
  const air = adaptRecCpuAirBlobForCore(baseCore, {romHash: toyTrace.romHash, logRows: LOG_ROWS, entryId: 98});
  const hGkr = sha256(gkr.blob);
  const hAir = sha256(air.blob);

  // Build realistic outer M0=21 HEAD transcript fixture
  const tr = new SimpleTranscript(`bch-reccpu-m21-audit-${mode}`);
  const stHeadInit = Uint8Array.from(tr.st);
  tr.observe(pubStmt128);
  const rt0 = sha256(Buffer.from('rt0-m21'));
  tr.observe(rt0);
  const alphaAir = tr.squeezeEF();
  const tau15 = Array.from({length: LOG_ROWS}, () => tr.squeezeEF());

  // 15-rd deg-9 ZC
  let zcCl = efZero();
  const zcChunks = [];
  const rZc = [];
  for (let i = 0; i < LOG_ROWS; i++) {
    const c0 = rng.nextEF();
    const hi = Array.from({length: DEG_ZC - 1}, () => rng.nextEF());
    const g = encodeEFs([c0, ...hi]);
    zcChunks.push(g);
    tr.observe(g);
    let sHi = efZero(); for (const h of hi) sHi = efAdd(sHi, h);
    const c1 = efSub(efSub(zcCl, efAdd(c0, c0)), sHi);
    const ri = tr.squeezeEF(); rZc.push(ri);
    zcCl = evalPolyEF([c0, c1, ...hi], ri);
  }
  const zcPolys = Uint8Array.from(Buffer.concat(zcChunks)); // 3,240 B
  const outEvals = encodeEFs([...airCol, ...airNxt]);       // 2,304 B
  tr.observe(outEvals);
  // Compute real RecCPU_AIR output at HEAD's EXACT (rZc, rLeaf, airCol, airNxt, alphaAir, gammaLu, betaLu, lamFinal)!
  const airChalsReal = {
    alphaAir,
    gamma: gkrProved.gammaLu,
    beta: gkrProved.betaLu,
    lam: gkrVerified.lamFinal,
  };
  const airRealRes = evalRecCpuCombined(rZc, gkrVerified.rLeaf, airCol, airNxt, toyTrace.romHash, airChalsReal);
  const airReal48 = Uint8Array.from([...encodeEF(airRealRes.airV), ...encodeEF(airRealRes.leafEqComb)]);
  const eqTauRzc = evalEqJS(tau15, rZc);
  const zcTermExp = efMul(eqTauRzc, airRealRes.airV);

  // 15-rd deg-2 Shift SC
  const betaSh = tr.squeezeEF();
  const sigmaNext = hornerEF(airNxt, betaSh);
  let shCl = sigmaNext;
  const shChunks = [];
  const rSh = [];
  for (let i = 0; i < LOG_ROWS; i++) {
    const c0 = rng.nextEF(), c2 = rng.nextEF();
    const g = encodeEFs([c0, c2]);
    shChunks.push(g); tr.observe(g);
    const c1 = efSub(efSub(shCl, efAdd(c0, c0)), c2);
    const ri = tr.squeezeEF(); rSh.push(ri);
    shCl = evalPolyEF([c0, c1, c2], ri);
  }
  const shPolys = Uint8Array.from(Buffer.concat(shChunks)); // 720 B
  const sigmaShift = rng.nextEF();
  tr.observe(encodeEF(sigmaShift));
  const tShiftExp = evalShiftTJS(rZc, rSh);

  // WHIR R0 (K0=5 w/ PoW), R1 (K1=4 w/ PoW), R2 (K2=4 w/ PoW), a_final (6,144 B), Final SC (8-rd)
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();
  const sigmaCol = hornerEF(airCol, gammaCol);
  let whCl = efAdd(sigmaCol, efMul(eta, sigmaShift));
  const runFold = (k, powBits) => {
    const ch = []; const als = [];
    for (let j = 0; j < k; j++) {
      const c0 = rng.nextEF(), c2 = rng.nextEF();
      const g = encodeEFs([c0, c2]); ch.push(g); tr.observe(g);
      if (powBits > 0) ch.push(tr.grindPow(powBits));
      const c1 = efSub(efSub(whCl, efAdd(c0, c0)), c2);
      const a = tr.squeezeEF(); als.push(a);
      whCl = evalPolyEF([c0, c1, c2], a);
    }
    return {bytes: Uint8Array.from(Buffer.concat(ch)), alphas: als};
  };
  const POW_BITS = 8; // exact 8B PoW nonce + identical CHK_POW op-cost as 28-bit prod PoW!
  const POW_THRESH = (1 << (32 - POW_BITS)) >>> 0;
  const f0 = runFold(K0, POW_BITS);
  const rt1 = sha256(Buffer.from('rt1-m21')); tr.observe(rt1);
  const zOod0 = tr.squeezeEF(); const yOod0 = rng.nextEF(); tr.observe(encodeEF(yOod0));
  const qPow0 = tr.grindPow(POW_BITS);
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const q0Map = Uint8Array.from(q0Raw.map((v) => q0Unique.indexOf(v)));
  const gamma0 = tr.squeezeEF();

  const f1 = runFold(K1, POW_BITS);
  const rt2 = sha256(Buffer.from('rt2-m21')); tr.observe(rt2);
  const zOod1 = tr.squeezeEF(); const yOod1 = rng.nextEF(); tr.observe(encodeEF(yOod1));
  const qPow1 = tr.grindPow(POW_BITS);
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const q1Unique = [...new Set(q1Raw)].sort((a, b) => a - b);
  const q1Map = Uint8Array.from(q1Raw.map((v) => q1Unique.indexOf(v)));
  const gamma1 = tr.squeezeEF();

  const f2 = runFold(K2, POW_BITS);
  const aFinalBytes = t2Fix7.aFinalBytes; // 6,144 B (256 EFs)
  tr.observe(aFinalBytes);
  const fFin = runFold(M_FINAL, 0);
  const qPow2 = tr.grindPow(POW_BITS);
  const q2Raw = tr.squeezeQueries(Q2, (1 << TREE2_H) - 1);
  const q2Unique = [...new Set(q2Raw)].sort((a, b) => a - b);
  const q2Map = Uint8Array.from(q2Raw.map((v) => q2Unique.indexOf(v)));

  const zFull = [...f0.alphas, ...f1.alphas, ...f2.alphas, ...fFin.alphas]; // 21 EFs = 504 B
  const z1 = zFull.slice(K0, M0);       // 16 EFs = 384 B
  const z2 = zFull.slice(K0 + K1, M0);  // 12 EFs = 288 B
  const finalMleVal = evalFinalMleJS(aFinalBytes, fFin.alphas);

  const whirHead = Uint8Array.from(Buffer.concat([
    rt0, zcPolys, shPolys, encodeEF(sigmaShift),
    f0.bytes, rt1, encodeEF(yOod0), qPow0,
    f1.bytes, rt2, encodeEF(yOod1), qPow1,
    f2.bytes, fFin.bytes, qPow2,
  ]));
  assert(whirHead.length === 5264, `whirHead=${whirHead.length} != 5264`);

  // Build worst-case Merkle + Fold + EQ shard fixtures aligned with HEAD's exact alphas, z1/z2, gamma0/1, a_final!
  const buildT0FromHead = (k, lo) => {
    const idxs = buildWorstCaseMerkleIndices(TREE0_H, k);
    const leaves = idxs.map(() => Uint8Array.from(Buffer.concat(Array.from({length: LEAF0_ELEMS}, () => u64le(rng.nextF())))));
    const fix = buildPrunedMerkleFixture(TREE0_H, idxs, leaves.map((l) => sha256(l)));
    let gp = efSq(gamma0); for (let i = 0; i < lo; i++) gp = efMul(gp, gamma0);
    const gpInit = gp;
    let sumS = efZero(), sumW = efZero();
    for (let i = 0; i < k; i++) {
      sumS = efAdd(sumS, efMul(gp, foldLeafBaseK5M21JS(leaves[i], idxs[i], f0.alphas)));
      sumW = efAdd(sumW, efMul(gp, evalEqJS(powVecBase(fPow(W25, idxs[i]), M1), z1)));
      gp = efMul(gp, gamma0);
    }
    return {
      fix, sumS, sumW, gpInit,
      qSl: Uint8Array.from(Buffer.concat(idxs.map(u32le))),
      leaves: Uint8Array.from(Buffer.concat(leaves)),
    };
  };
  const buildT1FromHead = (k, lo) => {
    const idxs = buildWorstCaseMerkleIndices(TREE1_H, k);
    const leaves = idxs.map(() => encodeEFs(Array.from({length: LEAF1_ELEMS}, () => rng.nextEF())));
    const fix = buildPrunedMerkleFixture(TREE1_H, idxs, leaves.map((l) => sha256(l)));
    let gp = efSq(gamma1); for (let i = 0; i < lo; i++) gp = efMul(gp, gamma1);
    const gpInit = gp;
    let sumS = efZero(), sumW = efZero();
    for (let i = 0; i < k; i++) {
      sumS = efAdd(sumS, efMul(gp, foldLeafEFM21JS(leaves[i], idxs[i], f1.alphas, LOG_N1)));
      sumW = efAdd(sumW, efMul(gp, evalEqJS(powVecBase(fPow(W24, idxs[i]), M2), z2)));
      gp = efMul(gp, gamma1);
    }
    return {
      fix, sumS, sumW, gpInit,
      qSl: Uint8Array.from(Buffer.concat(idxs.map(u32le))),
      leaves: Uint8Array.from(Buffer.concat(leaves)),
    };
  };
  const buildT2FromHead = (k) => {
    const idxs = buildWorstCaseMerkleIndices(TREE2_H, k);
    const coeffs256 = Array.from({length: FINAL_LEN}, (_, i) => readEF(aFinalBytes, i * 24));
    const leaves = idxs.map((idx) => {
      const target = evalPolyEF(coeffs256, [fPow(W23, idx), 0n, 0n]);
      const rawEfs = Array.from({length: LEAF2_ELEMS}, () => rng.nextEF());
      const delta = efSub(target, foldLeafEFM21JS(encodeEFs(rawEfs), idx, f2.alphas, LOG_N2));
      return encodeEFs(rawEfs.map((e) => efAdd(e, delta)));
    });
    const fix = buildPrunedMerkleFixture(TREE2_H, idxs, leaves.map((l) => sha256(l)));
    return {
      fix,
      qSl: Uint8Array.from(Buffer.concat(idxs.map(u32le))),
      leaves: Uint8Array.from(Buffer.concat(leaves)),
    };
  };

  const t0H = is11
    ? [buildT0FromHead(8, 0), buildT0FromHead(8, 8), buildT0FromHead(8, 16)]
    : [buildT0FromHead(12, 0), buildT0FromHead(12, 12)];
  const t1H = [buildT1FromHead(9, 0), buildT1FromHead(9, 9)];
  const t2H = [buildT2FromHead(7), buildT2FromHead(7)];

  // Pack ALL shared state + AUX + shard params cleanly inside IN 0 `sharedAll` (ZERO synthetic literals in blob1!)
  const q0UBytes = Uint8Array.from(Buffer.concat(q0Unique.map(u32le)));
  const q1UBytes = Uint8Array.from(Buffer.concat(q1Unique.map(u32le)));
  const q2UBytes = Uint8Array.from(Buffer.concat(q2Unique.map(u32le)));
  const airChals96 = encodeEFs([alphaAir, gkrProved.gammaLu, gkrProved.betaLu, gkrVerified.lamFinal]);

  const shParts = [];
  const off = {};
  const addSh = (name, bytes) => {
    const start = shParts.reduce((a, b) => a + b.length, 0);
    off[name] = [start, bytes.length];
    shParts.push(bytes);
  };
  addSh('roots', Uint8Array.from([...rt0, ...rt1, ...rt2]));                    // 96 B
  addSh('zFull', encodeEFs(zFull));                                             // 504 B (a0:0..120, a1:120..216, a2:216..312, aFin:312..504; z1:120..504, z2:216..504)
  addSh('rZc', encodeEFs(rZc));                                                 // 360 B
  addSh('rSh', encodeEFs(rSh));                                                 // 360 B
  addSh('rLeaf', gkrVerified.rLeafBytes);                                       // 360 B
  addSh('airChals', airChals96);                                                // 96 B (alphaAir || gammaLu || betaLu || lamFinal)
  addSh('whirChals', encodeEFs([betaSh, gammaCol, eta, zOod0, gamma0, zOod1, gamma1])); // 168 B
  addSh('auxEvals', encodeEFs([sigmaNext, tShiftExp, sigmaCol, finalMleVal]));  // 96 B
  addSh('airExp48', airReal48);                                                 // 48 B
  addSh('gkrOutHash', gkrOutHash);                                              // 32 B
  addSh('stInitHead', stHeadInit);                                              // 32 B
  addSh('stInitGkr', stInitGkr);                                                // 32 B
  addSh('q0U', q0UBytes); addSh('q0M', q0Map);
  addSh('q1U', q1UBytes); addSh('q1M', q1Map);
  addSh('q2U', q2UBytes); addSh('q2M', q2Map);
  t0H.forEach((s, i) => addSh(`t0m${i}`, Uint8Array.from([...encodeEF(s.sumS), ...encodeEF(s.sumW), ...s.fix.root, ...encodeEF(s.gpInit), ...s.qSl])));
  t1H.forEach((s, i) => addSh(`t1m${i}`, Uint8Array.from([...encodeEF(s.sumS), ...encodeEF(s.sumW), ...s.fix.root, ...encodeEF(s.gpInit), ...s.qSl])));
  t2H.forEach((s, i) => addSh(`t2m${i}`, Uint8Array.from([...s.fix.root, ...s.qSl])));

  const sharedAll = Uint8Array.from(Buffer.concat(shParts));

  const readAt = (inIdx, byteOff, len) => {
    const hdr = pushPrefix(len);
    return [
      inIdx, 'INPUTBYTECODE',
      ...(byteOff > 0 ? [byteOff, 'SPLIT', 'NIP'] : []),
      hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
      len, 'SPLIT', 'DROP',
    ];
  };
  const readFromEnd = (inIdx, len, afterBytes = 0) => {
    const hdr = pushPrefix(len);
    const tail = hdr.length + len + afterBytes;
    return [
      inIdx, 'INPUTBYTECODE', 'SIZE', tail, 'SUB', 'SPLIT', 'NIP',
      hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
      ...(afterBytes > 0 ? [len, 'SPLIT', 'DROP'] : []),
    ];
  };
  const sl = (o, len) => [...(o > 0 ? [o, 'SPLIT', 'NIP'] : []), len, 'SPLIT', 'DROP'];
  const slName = (name) => sl(off[name][0], off[name][1]);
  const slSub = (name, rel, len) => sl(off[name][0] + rel, len);

  const offPub0 = 0;
  const offHead0 = encLen(PUB_STMT_BYTES);
  const offSh0 = offHead0 + encLen(whirHead.length);
  const readShared0 = () => readAt(0, offSh0, sharedAll.length);
  // outEvals (2,304 B) lives directly on IN 3 (right before IN 3's 768 B a_final slice -> afterBytes = encLen(768)!)
  const readOutEvals3 = () => readFromEnd(3, OUT_EVALS_BYTES, encLen(768));

  // Assemble a_final (6,144 B) from its exact host inputs (ZERO duplication, 0 B dummy padding!):
  //   10in: IN 3 (768 B) || IN 8 (2,688 B) || IN 9 (2,688 B) = 6,144 B (only 3 chunks!)
  //   11in: IN 2 (1,536 B) || IN 3 (768 B) || IN 9 (1,920 B) || IN 10 (1,920 B) = 6,144 B
  const readAFinalOps = is11
    ? [
        ...readFromEnd(2, 1536, 0),
        ...readFromEnd(3, 768, 0), 'CAT',
        ...readFromEnd(9, 1920, 0), 'CAT',
        ...readFromEnd(10, 1920, 0), 'CAT',
      ]
    : [
        ...readFromEnd(3, 768, 0),
        ...readFromEnd(8, 2688, 0), 'CAT',
        ...readFromEnd(9, 2688, 0), 'CAT',
      ];

  const inItems = new Array(nInputs);
  const inLabels = new Array(nInputs);

  if (!is11) {
    // 10-INPUT PACKING (EVERY input 9,339..9,990 B <= 10,000 B, EVERY input < 95% ops, 0 B dummy padding!):
    //   IN 0: HEAD [pubStmt(128), whirHead(5264), sharedAll(~3180), t0L0[2304..3072](768)]
    //   IN 1: CODE_CORE [blob1(~9030), t0L0[1792..2304](512)]
    //   IN 2: GKR4 [blob_gkr4(811), gkrProof(7344), t0L1[1792..3072](1280)]
    //   IN 3: RecCPU_AIR [blob_air(6743), outEvals(2304), aFinal[0..768](768)]
    //   IN 4: TREE-0p0 (12L) [t0Sibs0(8192), t0L0[0..1792](1792)]
    //   IN 5: TREE-0p1 (12L) [t0Sibs1(8192), t0L1[0..1792](1792)]
    //   IN 6: TREE-1p0 (9L)  [t1Sibs0(5984), t1Leaves0(3456)]
    //   IN 7: TREE-1p1 (9L)  [t1Sibs1(5984), t1Leaves1(3456)]
    //   IN 8: TREE-2p0 (7L)  [t2Sibs0(4512), t2Leaves0(2688), aFinal[768..3456](2688)]
    //   IN 9: TREE-2p1 (7L)  [t2Sibs1(4512), t2Leaves1(2688), aFinal[3456..6144](2688)]
    inItems[0] = [pubStmt128, whirHead, sharedAll, t0H[0].leaves.subarray(2304, 3072)];
    inItems[2] = [gkr.blob, gkrProved.proofBytes, t0H[1].leaves.subarray(1792, 3072)];
    inItems[3] = [air.blob, outEvals, aFinalBytes.subarray(0, 768)];
    inItems[4] = [t0H[0].fix.sibsBlob, t0H[0].leaves.subarray(0, 1792)];
    inItems[5] = [t0H[1].fix.sibsBlob, t0H[1].leaves.subarray(0, 1792)];
    inItems[6] = [t1H[0].fix.sibsBlob, t1H[0].leaves];
    inItems[7] = [t1H[1].fix.sibsBlob, t1H[1].leaves];
    inItems[8] = [t2H[0].fix.sibsBlob, t2H[0].leaves, aFinalBytes.subarray(768, 3456)];
    inItems[9] = [t2H[1].fix.sibsBlob, t2H[1].leaves, aFinalBytes.subarray(3456, 6144)];
    inLabels.splice(0, 10,
      'IN 0 HEAD (+T0p0_hi)', 'IN 1 CODE_CORE (+T0p0m)', 'IN 2 GKR4 (+T0p1_hi)', 'IN 3 RecCPU_AIR+OE+AF',
      'IN 4 TREE-0p0 (12L)', 'IN 5 TREE-0p1 (12L)', 'IN 6 TREE-1p0 (9L)', 'IN 7 TREE-1p1 (9L)',
      'IN 8 TREE-2p0 (7L+AF)', 'IN 9 TREE-2p1 (7L+AF)',
    );
  } else {
    // 11-INPUT PACKING (ZERO split leaves across ANY tree, EVERY input <= 9,850 B, 0 B dummy padding!):
    inItems[0] = [pubStmt128, whirHead, sharedAll];
    inItems[2] = [gkr.blob, gkrProved.proofBytes, aFinalBytes.subarray(0, 1536)];
    inItems[3] = [air.blob, outEvals, aFinalBytes.subarray(1536, 2304)];
    inItems[4] = [t0H[0].fix.sibsBlob, t0H[0].leaves];
    inItems[5] = [t0H[1].fix.sibsBlob, t0H[1].leaves];
    inItems[6] = [t0H[2].fix.sibsBlob, t0H[2].leaves];
    inItems[7] = [t1H[0].fix.sibsBlob, t1H[0].leaves];
    inItems[8] = [t1H[1].fix.sibsBlob, t1H[1].leaves];
    inItems[9] = [t2H[0].fix.sibsBlob, t2H[0].leaves, aFinalBytes.subarray(2304, 4224)];
    inItems[10] = [t2H[1].fix.sibsBlob, t2H[1].leaves, aFinalBytes.subarray(4224, 6144)];
    inLabels.splice(0, 11,
      'IN 0 HEAD', 'IN 1 CODE_CORE+MLE8', 'IN 2 GKR4 (+AF0)', 'IN 3 RecCPU_AIR+OE+AF',
      'IN 4 TREE-0p0 (8L)', 'IN 5 TREE-0p1 (8L)', 'IN 6 TREE-0p2 (8L)',
      'IN 7 TREE-1p0 (9L)', 'IN 8 TREE-1p1 (9L)',
      'IN 9 TREE-2p0 (7L+AF)', 'IN 10 TREE-2p1 (7L+AF)',
    );
  }

  // Shared OP_DEFINE helpers for the 3 tree shard verifiers + a_final reader (defined ONCE in blob1!)
  const FN_T0_SH = -10;
  const FN_T1_SH = -11;
  const FN_T2_SH = -12;
  const FN_RD_AF = -13;
  const FN_RD_SH = -14;
  const shardDefs = Uint8Array.from([
    ...asm(asm(...readAFinalOps), FN_RD_AF, 'DEFINE'),
    ...asm(asm(...readShared0()), FN_RD_SH, 'DEFINE'),
    ...asm(asm(...buildTree0ShardOps(baseCore)), FN_T0_SH, 'DEFINE'),
    ...asm(asm(...buildTree1ShardOps(baseCore)), FN_T1_SH, 'DEFINE'),
    ...asm(asm(...buildTree2ShardOps(baseCore)), FN_T2_SH, 'DEFINE'),
  ]);

  // ROLE 0 (IN 0): Full HEAD FS transcript + SC_DEG9(15) + EVAL_EQ(15) + SC_DEG2(15) + WHIR R0/R1/R2(5/4/4 w/ PoW)
  //                + OBS(a_final 6,144 B) + SC_DEG2(8) + 3x SQZ_Q_VERIFY(24,18,14) + EVAL_W0_M21 + 2x EVAL_EQ_POW_EF!
  const role0 = asm(
    'DEPTH', is11 ? 3 : 4, 'NUMEQUALVERIFY',
    ...(is11 ? [] : ['SIZE', 768, 'NUMEQUALVERIFY', 'DROP']),
    'DUP', ...slName('stInitHead'),
    3, 'ROLL', F(FN_M21.OBS), 'INVOKE',
    2, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    F(FN_M21.OBS), 'INVOKE',
    F(FN_M21.SQZ_EF), 'INVOKE', F(FN_M21.PK_EF), 'INVOKE', 'DROP',
    new Uint8Array(0), LOG_ROWS,
    'BEGIN',
      'ROT', F(FN_M21.SQZ_EF), 'INVOKE', F(FN_M21.PK_EF), 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK',
    3240, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'TOALTSTACK',
    'SWAP', LOG_ROWS, 'ROT', 'ROT', 0, 0, 0,
    F(FN_M21.SC_DEG9), 'INVOKE',
    5, 'ROLL', 'DROP',
    4, 'ROLL', ...readOutEvals3(), F(FN_M21.OBS), 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    F(FN_M21.EVAL_EQ), 'INVOKE', 'DROP',
    '2DROP', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
    720, 'SPLIT', 'TOALTSTACK',
    'SWAP', F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    2, 'PICK', ...slSub('auxEvals', 0, 24), F(FN_M21.UNP_EF), 'INVOKE',
    0, LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    F(FN_M21.SC_DEG2), 'INVOKE',
    '2DROP', '2DROP', 'NIP',                             // [shared, st'''] (dropped rSh, sh0..2, empty!)
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    F(FN_M21.OBS), 'INVOKE',
    F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    // R0
    'FROMALTSTACK', 'SWAP',                              // [shared, whirStream, st]
    POW_THRESH, K0, 3, 'ROLL', 3, 'ROLL', 0, 0, 0,
    F(FN_M21.SC_DEG2), 'INVOKE', 'DROP',
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'SWAP', F(FN_M21.OBS), 'INVOKE',
    F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', F(FN_M21.OBS), 'INVOKE', 'NIP',
    'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', POW_THRESH, F(FN_M21.CHK_POW), 'INVOKE',
    Q0, 1 << TREE0_H, 6, 'PICK', ...slName('q0U'), 7, 'PICK', ...slName('q0M'), F(FN_M21.SQZ_Q_VERIFY), 'INVOKE',
    F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    // R1
    'FROMALTSTACK', 'SWAP', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
    POW_THRESH, K1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    F(FN_M21.SC_DEG2), 'INVOKE', 'DROP',
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'SWAP', F(FN_M21.OBS), 'INVOKE',
    F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', F(FN_M21.OBS), 'INVOKE', 'NIP',
    'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', POW_THRESH, F(FN_M21.CHK_POW), 'INVOKE',
    Q1, 1 << TREE1_H, 6, 'PICK', ...slName('q1U'), 7, 'PICK', ...slName('q1M'), F(FN_M21.SQZ_Q_VERIFY), 'INVOKE',
    F(FN_M21.SQZ_EF), 'INVOKE', '2DROP', 'DROP',
    // R2 + OBS(a_final 6,144 B) + Final SC(8) + qPow2 + SQZ_Q_VERIFY(14)
    'FROMALTSTACK', 'SWAP', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
    POW_THRESH, K2, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    F(FN_M21.SC_DEG2), 'INVOKE', 'DROP',
    3, 'ROLL', FN_RD_AF, 'INVOKE', F(FN_M21.OBS), 'INVOKE',
    0, M_FINAL, 6, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    F(FN_M21.SC_DEG2), 'INVOKE', 'DROP',
    4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    4, 'ROLL', 'SWAP', POW_THRESH, F(FN_M21.CHK_POW), 'INVOKE',
    Q2, 1 << TREE2_H, 6, 'PICK', ...slName('q2U'), 7, 'PICK', ...slName('q2M'), F(FN_M21.SQZ_Q_VERIFY), 'INVOKE',
    'DROP', '2DROP', '2DROP',                            // clean stack (EVAL_W0_M21 + 2x EVAL_EQ_POW_EF run on IN 1!)
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 1 (IN 1): CODE_CORE + EVAL_FINAL_MLE(8) (6,144 B) + EVAL_W0_M21 + 2x EVAL_EQ_POW_EF + EVAL_SHIFT_T_15 + HORNER64 + HORNER32!
  const role1 = asm(
    'DEPTH', is11 ? 1 : 2, 'NUMEQUALVERIFY',
    ...(is11 ? ['DROP'] : ['SIZE', 512, 'NUMEQUALVERIFY', '2DROP']),
    FN_RD_SH, 'INVOKE',                                  // [shared]
    // 1. EVAL_FINAL_MLE(8) on full 6,144 B a_final
    FN_RD_AF, 'INVOKE',
    1, 'PICK', ...slSub('zFull', 312, 192),              // alphaFin[8]
    F(FN_M21.EVAL_FINAL_MLE), 'INVOKE',
    F(FN_M21.PK_EF), 'INVOKE',
    1, 'PICK', ...slSub('auxEvals', 72, 24), 'EQUALVERIFY',
    // 2. EVAL_W0_M21 + 2x EVAL_EQ_POW_EF (M1=16 & M2=12) — load-balanced from IN 0 onto IN 1!
    'DUP', ...slName('zFull'),
    1, 'PICK', ...slName('rZc'),
    2, 'PICK', ...slName('rSh'),
    3, 'PICK', ...slSub('whirChals', 24, 24),            // gammaCol
    4, 'PICK', ...slSub('whirChals', 0, 24),             // betaSh
    5, 'PICK', ...slSub('whirChals', 48, 24),            // eta
    F(FN_M21.EVAL_W0_M21), 'INVOKE', '2DROP', 'DROP',
    'DUP', ...slSub('whirChals', 72, 24), 1, 'PICK', ...slSub('zFull', 120, 384),
    F(HFN_M21.EVAL_EQ_POW_EF), 'INVOKE', '2DROP', 'DROP',
    'DUP', ...slSub('whirChals', 120, 24), 1, 'PICK', ...slSub('zFull', 216, 288),
    F(HFN_M21.EVAL_EQ_POW_EF), 'INVOKE', '2DROP', 'DROP',
    // 3. EVAL_SHIFT_T_15(rZc, rSh)
    'DUP', ...slName('rZc'),
    1, 'PICK', ...slName('rSh'),
    F(FN_M21.EVAL_SHIFT_T_15), 'INVOKE',
    1, 'PICK', ...slSub('auxEvals', 24, 24), 'EQUALVERIFY',
    // 3. HORNER_BLOB_CANON(64 cols) & HORNER_BLOB_CANON(32 next) on outEvals from IN 3
    ...readOutEvals3(), 1536, 'SPLIT', 'TOALTSTACK',     // alt: [next768] | [shared, col1536]
    1, 'PICK', ...slSub('whirChals', 24, 24), F(FN_M21.UNP_EF), 'INVOKE', F(FN_M21.COLSK), 'INVOKE',
    F(HFN_M21.HORNER_BLOB_CANON), 'INVOKE',
    1, 'PICK', ...slSub('auxEvals', 48, 24), 'EQUALVERIFY',
    'FROMALTSTACK',
    1, 'PICK', ...slSub('whirChals', 0, 24), F(FN_M21.UNP_EF), 'INVOKE', F(FN_M21.COLSK), 'INVOKE',
    F(HFN_M21.HORNER_BLOB_CANON), 'INVOKE',
    'SWAP', ...slSub('auxEvals', 0, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 2 (IN 2): Gate 0a GKR4 (logLeaves = 15, 7,344 B proof)
  const role2 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', is11 ? 1536 : 1280, 'NUMEQUALVERIFY', 'DROP',
    'SWAP', 'DUP', 'SHA256', hGkr, 'EQUALVERIFY',
    -2, 'DEFINE', -2, 'INVOKE',
    FN_RD_SH, 'INVOKE', 'DUP', 'TOALTSTACK', ...slName('stInitGkr'),
    ...readAt(0, offPub0, PUB_STMT_BYTES),
    'ROT',
    gkr.entryId, 'INVOKE',
    'CAT', 'CAT', 'CAT', 'SHA256',
    'FROMALTSTACK', ...slName('gkrOutHash'), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 3 (IN 3): Wave 1A BCH_RecCPU_AIR (LOG_ROWS = 15) — consumes outEvals directly off stack!
  const role3 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', 768, 'NUMEQUALVERIFY', 'DROP',               // [blob_air, outEvals(2304)]
    'SWAP', 'DUP', 'SHA256', hAir, 'EQUALVERIFY',
    F(FN_M21.LOAD_RECCPU_EXTRAS), 'INVOKE',
    -2, 'DEFINE', -2, 'INVOKE',                          // [outEvals(2304)]
    FN_RD_SH, 'INVOKE', 'DUP', 'TOALTSTACK',             // alt: [shared] | [outEvals, shared]
    'DUP', ...slName('rZc'), 'SWAP',
    'DUP', ...slName('rLeaf'), 'SWAP',
    ...slName('airChals'),                               // [outEvals, rZc, rLeaf, airChals]
    3, 'ROLL', 1536, 'SPLIT',                            // [rZc, rLeaf, airChals, col(1536), nxt(768)]
    2, 'ROLL',                                           // [rZc, rLeaf, col, nxt, airChals]
    air.entryId, 'INVOKE',
    'FROMALTSTACK', ...slName('airExp48'), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // Tree roles reading ALL metadata cleanly from IN 0 `shared` (ZERO literals in blob1!)
  const makeT0Live = (i) => {
    const k = t0H[i].qSl.length / 4;
    const leafReconstruct = is11
      ? ['DEPTH', 2, 'NUMEQUALVERIFY', 'SWAP']
      : (i === 0
        ? [
            'DEPTH', 2, 'NUMEQUALVERIFY',
            ...readFromEnd(1, 512, 0), 'CAT',
            ...readFromEnd(0, 768, 0), 'CAT', 'SWAP',
          ]
        : [
            'DEPTH', 2, 'NUMEQUALVERIFY',
            ...readFromEnd(2, 1280, 0), 'CAT', 'SWAP',
          ]);
    return asm(
      ...leafReconstruct,                                // [leaves, sibs]
      FN_RD_SH, 'INVOKE', 'DUP', 'TOALTSTACK',
      ...slName(`t0m${i}`),                              // [leaves, sibs, sumS(24)||sumW(24)||rt(32)||gpInit(24)||qSl(4k)]
      24, 'SPLIT', 24, 'SPLIT', 32, 'SPLIT', 24, 'SPLIT',// [leaves, sibs, sumS, sumW, rt, gpInit, qSl]
      'TOALTSTACK', 'TOALTSTACK',                        // alt: [shared, qSl, gpInit]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',    // [..., rt, gpInit, qSl, shared]
      'DUP', ...slSub('zFull', 0, 120), 'SWAP',          // alphas0
      'DUP', ...slSub('zFull', 120, 384), 'SWAP',        // z1
      ...slSub('whirChals', 96, 24),                     // gamma0
      4, 'ROLL', 4, 'ROLL',                              // [leaves, sibs, sumS, sumW, rt, alphas0, z1, gamma0, gpInit, qSl]
      9, 'ROLL', 9, 'ROLL',
      FN_T0_SH, 'INVOKE',
    );
  };
  const makeT1Live = (i) => asm(
    'DEPTH', 2, 'NUMEQUALVERIFY', 'SWAP',
    FN_RD_SH, 'INVOKE', 'DUP', 'TOALTSTACK',
    ...slName(`t1m${i}`),
    24, 'SPLIT', 24, 'SPLIT', 32, 'SPLIT', 24, 'SPLIT',
    'TOALTSTACK', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'DUP', ...slSub('zFull', 120, 96), 'SWAP',           // alphas1
    'DUP', ...slSub('zFull', 216, 288), 'SWAP',          // z2
    ...slSub('whirChals', 144, 24),                      // gamma1
    4, 'ROLL', 4, 'ROLL',
    9, 'ROLL', 9, 'ROLL',
    FN_T1_SH, 'INVOKE',
  );
  const makeT2Live = (i, afChunkLen) => asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', afChunkLen, 'NUMEQUALVERIFY', 'DROP', 'SWAP',
    FN_RD_AF, 'INVOKE',
    FN_RD_SH, 'INVOKE', 'DUP', ...slName(`t2m${i}`), 32, 'SPLIT', // [leaves, sibs, aFinal, shared, rt, qSl]
    'ROT', ...slSub('zFull', 216, 96), 'SWAP',           // [leaves, sibs, aFinal, rt, alphas2, qSl]
    5, 'ROLL', 5, 'ROLL',
    FN_T2_SH, 'INVOKE',
  );

  const liveRoles = is11
    ? [role0, role1, role2, role3, makeT0Live(0), makeT0Live(1), makeT0Live(2), makeT1Live(0), makeT1Live(1), makeT2Live(0, 1920), makeT2Live(1, 1920)]
    : [role0, role1, role2, role3, makeT0Live(0), makeT0Live(1), makeT1Live(0), makeT1Live(1), makeT2Live(0, 2688), makeT2Live(1, 2688)];

  const liveDispatch = asm(
    'INPUTINDEX',
    ...liveRoles.slice(0, nInputs - 1).flatMap((r, idx) => ['DUP', idx, 'NUMEQUAL', 'IF', 'DROP', {raw: r}, 'ELSE']),
    'DROP', {raw: liveRoles[nInputs - 1]},
    ...Array(nInputs - 1).fill('ENDIF'),
  );

  const blob1 = Uint8Array.from([...baseCore.blob, ...shardDefs, ...liveDispatch]);
  assert(blob1.length <= 9600, `${mode} blob1=${blob1.length} B > 9,600 B`);
  inItems[1] = is11
    ? [blob1]
    : [blob1, t0H[0].leaves.subarray(1792, 2304)];

  const hBlob1 = sha256(blob1);
  const pBlob1 = pushPrefix(blob1.length);
  const locking = asm(
    'TXINPUTCOUNT', nInputs, 'NUMEQUALVERIFY',
    0, 'BEGIN', 'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY', '1ADD', 'DUP', nInputs, 'NUMEQUAL', 'UNTIL', 'DROP',
    1, 'INPUTBYTECODE', pBlob1.length, 'SPLIT', 'SWAP', pBlob1, 'EQUALVERIFY',
    blob1.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', hBlob1, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );
  assert(locking.length <= 201, `locking ${locking.length} B > 201 B`);

  const unl = inItems.map((items) => pushes(items));
  const tx = {
    sourceOutputs: unl.map(() => ({lockingBytecode: locking, valueSatoshis: 100_000n})),
    transaction: {
      version: 2, locktime: 0,
      inputs: unl.map((u, i) => ({
        outpointTransactionHash: new Uint8Array(32).fill(0x40 + i),
        outpointIndex: i, sequenceNumber: 0, unlockingBytecode: u,
      })),
      outputs: [{lockingBytecode: locking, valueSatoshis: BigInt(nInputs * 100_000 - 10_000)}],
    },
  };
  const txBytes = encodeTransaction(tx.transaction).length;
  const stdRes = evaluateTx(tx, vmStd);
  const consRes = evaluateTx(tx, vmCons);
  const stdVerify = verifyTx(vmStd, tx);
  const consVerify = verifyTx(vmCons, tx);

  return {
    mode, nInputs, finalEvalVariant,
    lockingBytes: locking.length,
    blob1Bytes: blob1.length,
    baseCoreBytes: baseCore.bytes,
    shardDefsBytes: shardDefs.length,
    dispatchBytes: liveDispatch.length,
    gkrBlobBytes: gkr.blob.length,
    airBlobBytes: air.blob.length,
    txBytes,
    inLabels,
    stdRes, consRes, stdVerify, consVerify,
  };
}

function printAuditReport(rep) {
  console.log(`\n------------------------------------------------------------------------------------------`);
  console.log(`  LIVE MEASURED ${rep.nInputs}-INPUT TX AUDIT (${rep.mode}, FINAL_EVAL=${rep.finalEvalVariant})`);
  console.log(`  Locking=${rep.lockingBytes} B (<=201 B) | blob1=${rep.blob1Bytes} B (core=${rep.baseCoreBytes} + shards=${rep.shardDefsBytes} + disp=${rep.dispatchBytes})`);
  console.log(`  blob_gkr4=${rep.gkrBlobBytes} B | blob_reccpu_air=${rep.airBlobBytes} B | 0 B dummy padding!`);
  console.log(`  SERIALIZED TOTAL TX SIZE = ${rep.txBytes.toLocaleString()} B (<= 99,000 B <= 100,000 B!)`);
  console.log(`------------------------------------------------------------------------------------------`);
  console.log('  Input                    |  Unlock B |  Op Cost (bchStd) |    Budget |  OpPct | HashPct | Std  | Cons');
  console.log('  -------------------------+-----------+-------------------+-----------+--------+---------+------+-----');
  let maxUnl = 0, maxOpPct = 0, maxHashPct = 0;
  for (let i = 0; i < rep.nInputs; i++) {
    const s = rep.stdRes[i], c = rep.consRes[i];
    if (s.unlocking > maxUnl) maxUnl = s.unlocking;
    if (s.opPct > maxOpPct) maxOpPct = s.opPct;
    if (s.hashPct > maxHashPct) maxHashPct = s.hashPct;
    console.log(
      `  ${rep.inLabels[i].padEnd(24)} | ${String(s.unlocking).padStart(7)} B | ` +
      `${s.opCost.toLocaleString().padStart(17)} | ${s.budget.toLocaleString().padStart(9)} | ` +
      `${s.opPct.toFixed(2).padStart(5)}% | ${s.hashPct.toFixed(1).padStart(6)}% | ` +
      `${s.accepted ? 'PASS' : 'FAIL'} | ${c.accepted ? 'PASS' : 'FAIL'}`,
    );
    if (!s.accepted) console.log(`    ERROR (${vmStd}): ${s.error}`);
    if (!c.accepted) console.log(`    ERROR (${vmCons}): ${c.error}`);
  }
  console.log('  -------------------------+-----------+-------------------+-----------+--------+---------+------+-----');
  console.log(
    `  MAX / VERIFY             | ${String(maxUnl).padStart(7)} B | ` +
    `maxOpPct=${maxOpPct.toFixed(2)}% (<96%) | maxHashPct=${maxHashPct.toFixed(1)}% ` +
    `| verifyTx(Std)=${rep.stdVerify === true ? 'PASS' : rep.stdVerify} | Cons=${rep.consVerify === true ? 'PASS' : rep.consVerify}`,
  );
  assert(rep.stdVerify === true, `${rep.mode} verifyTx(${vmStd}) failed: ${rep.stdVerify}`);
  assert(rep.consVerify === true, `${rep.mode} verifyTx(${vmCons}) failed: ${rep.consVerify}`);
  assert(maxUnl <= 10000, `${rep.mode} maxUnl=${maxUnl} > 10,000 B`);
  assert(maxOpPct < 96.0, `${rep.mode} maxOpPct=${maxOpPct}% >= 96%`);
  assert(rep.txBytes <= 99000, `${rep.mode} txBytes=${rep.txBytes} > 99,000 B`);
}

const rep10 = buildCompleteAuditTx({mode: '10in', finalEvalVariant: 'looped32'});
printAuditReport(rep10);

const rep11 = buildCompleteAuditTx({mode: '11in', finalEvalVariant: 'looped32'});
printAuditReport(rep11);

// =========================================================================
// 11. Summary Kernel Benchmark Table
// =========================================================================
console.log('\n==========================================================================================');
console.log('  [11/11] SUMMARY: Outer M0 = 21 CashVM Kernel Op-Costs (`bchStdPatched`)');
console.log('==========================================================================================');
for (const [name, sz, ops] of kernelBenchRows) {
  console.log(`  ${name.padEnd(42)} | size=${String(sz).padStart(5)} | ops=${ops.toLocaleString().padStart(10)}`);
}
console.log('\nALL OUTER M0 = 21 KERNEL UNIT TESTS & 10-INPUT / 11-INPUT <= 99 KB AUDITS PASSED 100%!');
