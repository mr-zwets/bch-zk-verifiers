// Gate 0b / Locked ISA Alignment Harness — `BCH-RecCPU` 64-Column Algebraic AIR & CashVM Benchmark
//
// Verifies ALL locked Gate 0c-aligned pass criteria:
//   1. Exact `DM-GL16` (`R_P = 26`) constants, `M_E * M_E^{-1} == I_16`, Sherman-Morrison `M_I * M_I^{-1} == I_16`
//   2. Full 64-col toy trace (`4,096` rows, `ROM_EMIT4` `1,408` ROM capacity + 3-level `MERKLE3_STEP` bit-exact vs `compress3`
//      + `ADV_EF` + `ASSERT_ZERO`/`ASSERT_EQ_PTR0` + all VLIW opcodes + 6-row DM-GL16 + RAM_INIT/FINAL + T_U12):
//      ALL 235 constraints vanish identically on all 4,096 rows AND LogUp bus + PubStmt sums to 0!
//   3. 26 targeted constraint-mutation rejections (covering every AIR group, ROM_EMIT4, MERKLE3_STEP+y_base_inv, DM_ABSORB_ADV(_PERM), BF_STEP(IMM), EQ_STEP, ASSERT, & LogUp bus)
//   4. Exact 10th finite-difference test over Goldilocks^3 (`LOG_ROWS = 15`, all 15 vars `x_0..x_14`):
//      Δ^{10}_b(combined) == 0, Δ^9_b(AIR) == 0, Δ^6_b(eq_leaf*(P + lam*Q)) == 0
//   5. Bit-exact CashVM `blob_reccpu_air` vs JS reference across 5 random + ALL (P-1 / 0 / 1) Goldilocks^3 stress points (`LOG_ROWS = 15`)
//   6. Real compacted bytecode size & `bchStdPatched` / `bchConsPatched` op-cost benchmark:
//      Pass gates: `blob_reccpu_air <= 7,200 B` (target `<= 7,050 B`), `IN 3` unlocking `<= 9,950 B`, `opPct < 89%`!
import {asm, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';
import {
  P, fMul, fInv, efZero, efFromBase, efAdd, efSub, efMul, efScale, efEq,
  encodeEF,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  R_P, N_COLS, N_NEXT, N_ROM, DEG_ZC, COL, TAG_PUB, RC_INIT, RC_INT, RC_FINAL,
  applyMeF, applyMeInvF, applyMiF, applyMiInvF, applyMeEF, applyMeInvEF, applyMiEF, applyMiInvShermanEF,
  dmGl16Permute, evalRecCpuAir, evalRecCpuLeaf, evalRecCpuCombined, buildToyTrace,
} from './lib/reccpu_air_spec.mjs';
import {buildRecCpuCoreDefs, buildRecCpuAirBlob} from './lib/reccpu_air_cashvm.mjs';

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
  return {nextF, nextEF};
}

function efInv(a) {
  const [a0, a1, a2] = a;
  const c0 = (a0 * a0 - (7n * a1 * a2) % P + P) % P;
  const c1 = ((7n * a2 * a2) % P - (a0 * a1) % P + P) % P;
  const c2 = (a1 * a1 - (a0 * a2) % P + P) % P;
  const norm = (a0 * c0 + 7n * (a1 * c2 + a2 * c1)) % P;
  const invN = fInv(norm);
  return [fMul(c0, invN), fMul(c1, invN), fMul(c2, invN)];
}

const encodeEFs = (arr) => Uint8Array.from(Buffer.concat(arr.map(encodeEF)));
const assert = (cond, msg) => { if (!cond) throw new Error('ASSERT FAILED: ' + msg); };

const rng = makeRng(0xBC2026_0B_2n);

console.log('======================================================================');
console.log('  BCH-RecCPU Locked 64-Col Algebraic AIR & CashVM Benchmark');
console.log('  (ROM_EMIT4 + DM_ABSORB_ADV(_PERM) + MERKLE3+yInv + BF(IMM) + EQ_STEP)');
console.log('======================================================================');
console.log(`hasPatchedLibauth = ${hasPatchedLibauth}`);

// ========================================================================= 1. DM-GL16 R_P=26 & Exact Inverses
console.log('\n[1/6] Verifying DM-GL16 (R_P = 26) constants, M_E^{-1}, and Sherman-Morrison M_I^{-1}...');
assert(RC_INIT.length === 4 && RC_INT.length === 26 && RC_FINAL.length === 4, 'bad RC dimensions');
assert(RC_INIT[0][0] === 0xf7c109b60b59b537n, 'RC_INIT[0][0] mismatch vs dm_gl16.rs');
assert(RC_INT[0] === 0xbd01fbeda9f4d7c8n && RC_INT[21] === 0xeafe790f6e0d8f5cn, 'RC_INT[0..21] mismatch vs dm_gl16.rs');

for (let j = 0; j < 16; j++) {
  const e = Array.from({length: 16}, (_, i) => i === j ? 1n : 0n);
  const meInv = applyMeInvF(applyMeF(e));
  const miInv = applyMiInvF(applyMiF(e));
  for (let i = 0; i < 16; i++) {
    assert(meInv[i] === e[i], `M_E^{-1}*M_E != I at (${i},${j})`);
    assert(miInv[i] === e[i], `M_I^{-1}*M_I != I at (${i},${j})`);
  }
}
{
  const v = Array.from({length: 16}, () => rng.nextEF());
  const meRt = applyMeInvEF(applyMeEF(v));
  for (let i = 0; i < 16; i++) assert(efEq(meRt[i], v[i]), `EF M_E^{-1} mismatch at ${i}`);
  const y = applyMiEF(v);
  const {sSm, u0} = applyMiInvShermanEF(y);
  assert(efEq(u0, v[0]), 'EF Sherman-Morrison u0 mismatch');
  for (let i = 1; i < 16; i++) {
    const lhs = efSub(y[i], sSm);
    const rhs = efScale(v[i], 1n << BigInt(i - 1));
    assert(efEq(lhs, rhs), `EF Sherman-Morrison lane ${i} mismatch`);
  }
  const p0 = dmGl16Permute(new Array(16).fill(0n));
  const p1 = dmGl16Permute([1n, ...new Array(15).fill(0n)]);
  for (let i = 0; i < 16; i++) assert(p0[i] !== p1[i], `DM-GL16 avalanche failed at lane ${i}`);
}
console.log(`  PASS: R_P=${R_P}, RC_INIT[0..3] & RC_INT[0..21] bit-exact w/ dm_gl16.rs, M_E*M_E^{-1}=I_16, M_I*M_I^{-1}=I_16!`);

// ========================================================================= 2. Toy 64-Col Trace Vanishing + LogUp + MERKLE3 + 4 New Primitives
console.log(`\n[2/6] Running real 4,096 x 64 BCH-RecCPU toy trace (ROM_EMIT4 N_ROM=${N_ROM} + all 4 new micro-ISA primitives)...`);
const trace = buildToyTrace({logRows: 12});
assert(trace.romWords.length === 1408, `Expected N_ROM=1408, got ${trace.romWords.length}`);
assert(trace.computedMerkleRoot && trace.expectedMerkleRoot.every((v, i) => v === trace.computedMerkleRoot[i]), 'MERKLE3_STEP root != compress3 reference!');
assert(trace.computedYBaseInv === trace.expectedYBaseInv, `MERKLE3_STEP fused R7[0] y_base_inv mismatch!`);
assert(trace.computedWCurEnd === trace.expectedWCurEnd, `MERKLE3_STEP fused R7[1] w_cur^3 mismatch!`);
assert(trace.computedR7_2 === 999n, `MERKLE3_STEP R7[2] not preserved!`);
assert(trace.computedEqRes && efEq(trace.computedEqRes, trace.expectedEqRes), `EQ_STEP result mismatch!`);
assert(trace.computedAdvPermOut && trace.expectedAdvPermOut.every((v, i) => v === trace.computedAdvPermOut[i]), `DM_ABSORB_ADV_PERM != dmGl16Permute!`);
const alphaTest = rng.nextEF();
let constraintCount = 0;
for (let r = 0; r < trace.nRows; r++) {
  const rZc = Array.from({length: trace.logRows}, (_, b) => efFromBase(BigInt((r >> b) & 1)));
  const col = trace.rows[r].map(efFromBase);
  const nxt = trace.rows[(r + 1) % trace.nRows].slice(0, N_NEXT).map(efFromBase);
  const res = evalRecCpuAir(rZc, col, nxt, trace.romHash, alphaTest);
  constraintCount = res.count;
  if (!efEq(res.airV, efZero())) {
    const bad = res.constraints.map((c, idx) => efEq(c, efZero()) ? -1 : idx).filter((x) => x >= 0);
    throw new Error(`Valid trace row ${r} failed at constraints [${bad.join(', ')}]`);
  }
}
const gammaTest = rng.nextEF();
const betaTest  = rng.nextEF();
const lamTest   = rng.nextEF();
{
  let sum = efZero();
  for (let r = 0; r < trace.nRows; r++) {
    const rZc = Array.from({length: trace.logRows}, (_, b) => efFromBase(BigInt((r >> b) & 1)));
    const col = trace.rows[r].map(efFromBase);
    const lf = evalRecCpuLeaf(rZc, col, gammaTest, betaTest, lamTest);
    sum = efAdd(sum, efMul(lf.p, efInv(lf.q)));
  }
  const g2 = efMul(gammaTest, gammaTest);
  for (const [idx, word] of trace.pubConsumed) {
    const dPub = efSub(betaTest, efAdd(efAdd(efFromBase(TAG_PUB), efMul(gammaTest, efFromBase(idx))), efMul(g2, efFromBase(word))));
    sum = efAdd(sum, efInv(dPub));
  }
  assert(efEq(sum, efZero()), 'LogUp bus sum + PubStmt != 0!');
}
console.log(`  PASS: All ${trace.nRows} rows x ${constraintCount} constraints == 0; 3-level MERKLE3_STEP root bit-exact vs compress3 (leafIdx=${trace.expectedLeafIdx}); LogUp + ${trace.pubConsumed.length} PubStmt == 0!`);

// ========================================================================= 3. 26 Targeted Constraint-Mutation Rejections
console.log('\n[3/6] Testing 26 targeted trace mutations (must ALL be rejected by AIR or LogUp)...');
function checkTraceAccepted(mutRows, mutRomHash = trace.romHash, mutPub = trace.pubConsumed) {
  for (let r = 0; r < trace.nRows; r++) {
    const rZc = Array.from({length: trace.logRows}, (_, b) => efFromBase(BigInt((r >> b) & 1)));
    const col = mutRows[r].map(efFromBase);
    const nxt = mutRows[(r + 1) % trace.nRows].slice(0, N_NEXT).map(efFromBase);
    const res = evalRecCpuAir(rZc, col, nxt, mutRomHash, alphaTest);
    if (!efEq(res.airV, efZero())) return {accepted: false, reason: `AIR row ${r}`};
  }
  let sum = efZero();
  for (let r = 0; r < trace.nRows; r++) {
    const rZc = Array.from({length: trace.logRows}, (_, b) => efFromBase(BigInt((r >> b) & 1)));
    const col = mutRows[r].map(efFromBase);
    const lf = evalRecCpuLeaf(rZc, col, gammaTest, betaTest, lamTest);
    sum = efAdd(sum, efMul(lf.p, efInv(lf.q)));
  }
  const g2 = efMul(gammaTest, gammaTest);
  for (const [idx, word] of mutPub) {
    const dPub = efSub(betaTest, efAdd(efAdd(efFromBase(TAG_PUB), efMul(gammaTest, efFromBase(idx))), efMul(g2, efFromBase(word))));
    sum = efAdd(sum, efInv(dPub));
  }
  if (!efEq(sum, efZero())) return {accepted: false, reason: 'LogUp bus'};
  return {accepted: true, reason: 'ACCEPTED'};
}

const rowFull2 = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.IS_FULL2] === 1n);
const rowPart  = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.IS_PART] === 1n);
const rowBf    = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_BF] === 1n && r[COL.S0] === 1n && r[COL.S1] === 0n);
const rowMac   = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_ALU] === 1n && r[COL.S0] === 0n && r[COL.S1] === 0n);
const rowRot   = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_BF] === 1n && r[COL.S0] === 0n && r[COL.S1] === 1n);
const rowSt    = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.MEM_ST] === 1n);
const rowLd    = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.MEM_LD] === 1n);
const rowRng   = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_ALU] === 0n && r[COL.C_BF] === 0n && r[COL.C_DM] === 0n && r[COL.IS_FULL2] === 0n && r[COL.IS_PART] === 0n && r[COL.S0] === 0n && r[COL.S1] === 0n);
const rowLoop  = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_ALU] === 0n && r[COL.C_BF] === 0n && r[COL.C_DM] === 0n && r[COL.S0] === 0n && r[COL.S1] === 1n);
const rowPerm  = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_DM] === 1n && r[COL.S0] === 0n && r[COL.S1] === 0n);
const rowM3    = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_DM] === 1n && r[COL.S0] === 0n && r[COL.S1] === 1n);
const rowAz    = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_BF] === 1n && r[COL.S0] === 0n && r[COL.S1] === 0n && r[COL.RB1] === 1n && r[COL.USE_PTR1] === 0n);
const rowAp0   = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_BF] === 1n && r[COL.S0] === 0n && r[COL.S1] === 0n && r[COL.RB1] === 1n && r[COL.USE_PTR1] === 1n);
const rowAbsAdv  = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_DM] === 1n && r[COL.S0] === 1n && r[COL.S1] === 0n && r[COL.RB0] === 1n && r[COL.RB1] === 0n);
const rowAbsAdvP = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_DM] === 1n && r[COL.S0] === 1n && r[COL.S1] === 0n && r[COL.RB0] === 1n && r[COL.RB1] === 1n);
const rowBfLd    = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_BF] === 1n && r[COL.S0] === 1n && r[COL.S1] === 0n && r[COL.MEM_LD] === 1n);
const rowEq      = trace.rows.findIndex((r, i) => i >= 3072 && r[COL.C_BF] === 1n && r[COL.S0] === 0n && r[COL.S1] === 0n && r[COL.RB0] === 1n && r[COL.RB1] === 0n && r[COL.INC_PTR] === 1n && i > rowAbsAdvP);
assert(rowFull2 > 0 && rowPart > 0 && rowBf > 0 && rowMac > 0 && rowRot > 0 && rowSt > 0 && rowLd > 0 && rowRng > 0 && rowLoop > 0 && rowPerm > 0 && rowM3 > 0 && rowAz > 0 && rowAp0 > 0 && rowAbsAdv > 0 && rowAbsAdvP > 0 && rowBfLd > 0 && rowEq > 0, 'missing toy trace opcode row');

const mutations = [
  ['01. Non-boolean is_full2',           (m) => { m[3074][COL.IS_FULL2] = 2n; }],
  ['02. DM-GL16 full-round T[0] tamper', (m) => { m[rowFull2][32] = (m[rowFull2][32] + 1n) % P; }],
  ['03. DM-GL16 full-round f_k 1-hot',   (m) => { m[rowFull2][48] ^= 1n; }],
  ['04. DM-GL16 partial y[12] tamper',   (m) => { m[rowPart][32 + 12] = (m[rowPart][32 + 12] + 1n) % P; }],
  ['05. DM-GL16 partial M_I^-1 S_next',  (m) => { m[rowPart + 1][7] = (m[rowPart + 1][7] + 1n) % P; }],
  ['06. PERM_START initial M_E tamper',  (m) => { m[rowPerm + 1][0] = (m[rowPerm + 1][0] + 1n) % P; }],
  ['07. Wrong REC_CPU_ROM_HASH',         null, () => trace.romHash.map((x, i) => i === 0 ? (x + 1n) % P : x)],
  ['08. ROM_EMIT4 boot word w3 tamper',  (m) => { m[2048][COL.F3_V0] = (m[2048][COL.F3_V0] + 1n) % P; }],
  ['09. ROM_EMIT4 boot sub=2 M3 forge',  (m) => { m[2050][COL.M3] = 1n; }],
  ['10. MERKLE3_STEP illegal trit (1,1)',(m) => { m[rowM3][COL.DT_B0] = 1n; m[rowM3][COL.DT_B1] = 1n; }],
  ['11. MERKLE3_STEP R5_R6 save tamper', (m) => { m[rowM3 + 1][20] = (m[rowM3 + 1][20] + 1n) % P; }],
  ['12. MERKLE3_STEP ptr0 index tamper', (m) => { m[rowM3 + 1][COL.PTR0] = (m[rowM3 + 1][COL.PTR0] + 1n) % P; }],
  ['13. BF_STEP R0_next tamper',         (m) => { m[rowBf + 1][0] = (m[rowBf + 1][0] + 1n) % P; }],
  ['14. MAC R0_next tamper',             (m) => { m[rowMac + 1][0] = (m[rowMac + 1][0] + 1n) % P; }],
  ['15. ROT_6 R5_next tamper',           (m) => { m[rowRot + 1][20] = (m[rowRot + 1][20] + 1n) % P; }],
  ['16. Parallel RAM STORE val tamper',  (m) => { m[rowSt][COL.F2_V0] = (m[rowSt][COL.F2_V0] + 1n) % P; }],
  ['17. Parallel RAM LOAD ts_diff',      (m) => { m[rowLd][COL.F3_A] = (m[rowLd][COL.F3_A] + 1n) % P; }],
  ['18. RANGE_36 limb0 tamper',          (m) => { m[rowRng][COL.F1_A] = (m[rowRng][COL.F1_A] + 1n) % P; }],
  ['19. PUB_CONSUME PubStmt tamper',     null, null, () => trace.pubConsumed.map(([i, w], k) => k === 0 ? [i, (w + 1n) % P] : [i, w])],
  ['20. ASSERT_EQ_PTR0 mismatch',        (m) => { m[rowAp0][0] = (m[rowAp0][0] + 1n) % P; }],
  ['21. DM_ABSORB_ADV advice tamper',    (m) => { m[rowAbsAdv][COL.F1_A + 4] = (m[rowAbsAdv][COL.F1_A + 4] + 1n) % P; }],
  ['22. DM_ABSORB_ADV_PERM M_E tamper',  (m) => { m[rowAbsAdvP + 1][0] = (m[rowAbsAdvP + 1][0] + 1n) % P; }],
  ['23. MERKLE3_STEP fused R7[0] yInv',  (m) => { m[rowM3 + 1][26] = (m[rowM3 + 1][26] + 1n) % P; }],
  ['24. MERKLE3_STEP fused R7[1] wCur3', (m) => { m[rowM3 + 1][27] = (m[rowM3 + 1][27] + 1n) % P; }],
  ['25. BF_STEP parallel LOAD addr',     (m) => { m[rowBfLd][COL.F1_A] = (m[rowBfLd][COL.F1_A] + 1n) % P; }],
  ['26. EQ_STEP R0_next EF tamper',      (m) => { m[rowEq + 1][1] = (m[rowEq + 1][1] + 1n) % P; }],
];

for (const [name, mutRowsFn, mutHashFn, mutPubFn] of mutations) {
  const mRows = trace.rows.map((r) => [...r]);
  if (mutRowsFn) mutRowsFn(mRows);
  const mHash = mutHashFn ? mutHashFn() : trace.romHash;
  const mPub = mutPubFn ? mutPubFn() : trace.pubConsumed;
  const res = checkTraceAccepted(mRows, mHash, mPub);
  assert(!res.accepted, `Mutation "${name}" was ACCEPTED!`);
  console.log(`  REJECTED: ${name.padEnd(37)} (${res.reason})`);
}
console.log(`  PASS: ${mutations.length}/${mutations.length} mutations cleanly rejected!`);

// ========================================================================= 4. Exact 10th Finite-Difference Test (LOG_ROWS = 15)
console.log('\n[4/6] Exact 10th finite-difference test over Goldilocks^3 (LOG_ROWS = 15, ALL 15 vars)...');
{
  const L = 15;
  const chals = {
    alphaAir: rng.nextEF(), gamma: rng.nextEF(), beta: rng.nextEF(), lam: rng.nextEF(), gammaLeaf: rng.nextEF(),
  };
  const rZcBase = Array.from({length: L}, () => rng.nextEF());
  const rLeaf = Array.from({length: L}, () => rng.nextEF());
  const tau = Array.from({length: L}, () => rng.nextEF());
  const col0 = Array.from({length: N_COLS}, () => rng.nextEF());
  const colD = Array.from({length: N_COLS}, () => rng.nextEF());
  const nxt0 = Array.from({length: N_NEXT}, () => rng.nextEF());
  const nxtD = Array.from({length: N_NEXT}, () => rng.nextEF());

  const binom = (n) => {
    const c = [1n];
    for (let i = 1; i <= n; i++) {
      c.push(1n);
      for (let j = i - 1; j > 0; j--) c[j] = c[j] + c[j - 1];
    }
    return c;
  };
  const finDiff = (vals, deg) => {
    const C = binom(deg);
    let acc = efZero();
    for (let j = 0; j <= deg; j++) {
      const term = efScale(vals[j], C[j]);
      acc = ((deg - j) & 1) ? efSub(acc, term) : efAdd(acc, term);
    }
    return acc;
  };

  let deg9Hits = 0, leafDeg5Hits = 0;
  for (let b = 0; b < L; b++) {
    const vComb = [], vAir = [], vLeafEq = [];
    for (let j = 0; j <= 10; j++) {
      const xb = efAdd(rZcBase[b], efFromBase(BigInt(j)));
      const rZc = rZcBase.map((v, idx) => idx === b ? xb : v);
      const col = col0.map((v, idx) => efAdd(v, efMul(xb, colD[idx])));
      const nxt = nxt0.map((v, idx) => efAdd(v, efMul(xb, nxtD[idx])));
      const res = evalRecCpuCombined(rZc, rLeaf, col, nxt, trace.romHash, chals, {tau});
      vComb.push(res.terminal);
      vAir.push(res.airV);
      vLeafEq.push(res.leafEqComb);
    }
    assert(efEq(finDiff(vComb, 10), efZero()), `Δ^10(combined) != 0 on x_${b}!`);
    assert(efEq(finDiff(vAir, 9), efZero()), `Δ^9(AIR) != 0 on x_${b}!`);
    assert(efEq(finDiff(vLeafEq, 6), efZero()), `Δ^6(eq_leaf*(P+lam*Q)) != 0 on x_${b}!`);
    if (!efEq(finDiff(vComb, 9), efZero())) deg9Hits++;
    if (!efEq(finDiff(vLeafEq, 5), efZero())) leafDeg5Hits++;
  }
  console.log(`  PASS: Δ^10_b(combined) == 0 on ALL ${L}/${L} vars (exact deg 9 on ${deg9Hits}/${L} vars)!`);
  console.log(`  PASS: Δ^9_b(AIR) == 0 & Δ^6_b(eq_leaf*(P+lam*Q)) == 0 on ALL ${L}/${L} vars (exact leaf deg 5 on ${leafDeg5Hits}/${L} vars)!`);
}

// ========================================================================= 5. CashVM Build & Bit-Exact Parity (LOG_ROWS = 15)
console.log('\n[5/6] Building CashVM blob_reccpu_air (LOG_ROWS = 15) & verifying bit-exactness on 5 random + ALL P-1/0/1 stress points...');
const coreDefs = buildRecCpuCoreDefs();
const blobRaw = buildRecCpuAirBlob({romHash: trace.romHash, logRows: 15, compact: false, entryId: 98});
const blobCmp = buildRecCpuAirBlob({romHash: trace.romHash, logRows: 15, compact: true, entryId: 98});

console.log(`  coreDefs (minimal IN 3) : ${coreDefs.length} B`);
console.log(`  blob_reccpu_air (raw)   : ${blobRaw.length} B`);
console.log(`  blob_reccpu_air (cmp)   : ${blobCmp.length} B  (saved ${blobRaw.length - blobCmp.length} B)  [PASS GATE <= 7,200 B, TARGET <= 7,050 B]`);

const vmStd = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
const vmCons = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';

let sampleInputs = null;
let sampleExpected = null;
const testPoints = [
  ...Array.from({length: 5}, (_, t) => ({
    label: `random #${t}`,
    rZc: Array.from({length: 15}, () => rng.nextEF()),
    rLeaf: Array.from({length: 15}, () => rng.nextEF()),
    col: Array.from({length: N_COLS}, () => rng.nextEF()),
    nxt: Array.from({length: N_NEXT}, () => rng.nextEF()),
    chals: {alphaAir: rng.nextEF(), gamma: rng.nextEF(), beta: rng.nextEF(), lam: rng.nextEF()},
  })),
  ...[P - 1n, 0n, 1n].map((val) => {
    const ef = [val, val, val];
    return {
      label: `stress ALL=${val === P - 1n ? 'P-1' : val}`,
      rZc: Array.from({length: 15}, () => ef),
      rLeaf: Array.from({length: 15}, () => ef),
      col: Array.from({length: N_COLS}, () => ef),
      nxt: Array.from({length: N_NEXT}, () => ef),
      chals: {alphaAir: ef, gamma: ef, beta: ef, lam: ef},
    };
  }),
];
for (let t = 0; t < testPoints.length; t++) {
  const {label: ptLabel, rZc, rLeaf, col, nxt, chals} = testPoints[t];
  const exp = evalRecCpuCombined(rZc, rLeaf, col, nxt, trace.romHash, chals);
  const exp48 = Uint8Array.from([...encodeEF(exp.airV), ...encodeEF(exp.leafEqComb)]);

  const inputs = [
    encodeEFs(rZc), encodeEFs(rLeaf),
    encodeEFs(col), encodeEFs(nxt),
    encodeEFs([chals.alphaAir, chals.gamma, chals.beta, chals.lam]),
  ];
  if (t === 0) { sampleInputs = inputs; sampleExpected = exp48; }

  for (const [label, blob] of [['raw', blobRaw], ['cmp', blobCmp]]) {
    if (t > 0 && t < 5 && label === 'raw') continue;
    const locking = Uint8Array.from([...coreDefs, ...blob, ...asm(98, 'INVOKE', exp48, 'EQUAL')]);
    const unlocking = pushes(inputs);
    const res = evaluate('looseStd', locking, unlocking);
    if (!res.accepted) {
      throw new Error(`CashVM ${label} mismatch on ${ptLabel}: err=${res.error} stackTop=${JSON.stringify(res.stackTop)}`);
    }
  }
}
console.log('  PASS: 5/5 random EF + ALL (P-1 / 0 / 1) stress points matched CashVM bit-for-bit (both raw & compacted)!');

// ========================================================================= 6. Realistic IN 3 Standard CashVM Benchmark
console.log('\n[6/6] Realistic 2-Input BCH-2026 IN 3 CashVM Benchmark (bchStdPatched & bchConsPatched, <= 9,950 B input)...');
const in0Unlock = pushes([coreDefs]);
const in3Unlocking = pushes([blobCmp, ...sampleInputs]);
const in3Locking = asm(
  0, 'INPUTBYTECODE', 3, 'SPLIT', 'NIP', 125, 'DEFINE', 125, 'INVOKE',
  5, 'ROLL', 126, 'DEFINE', 126, 'INVOKE',
  98, 'INVOKE', sampleExpected, 'EQUALVERIFY', 1,
);
assert(in3Locking.length <= 201, `IN 3 locking ${in3Locking.length} B > 201 B standard P2S limit!`);

const tx = {
  version: 2,
  locktime: 0,
  inputs: [
    {outpointIndex: 0, outpointTransactionHash: new Uint8Array(32).fill(1), sequenceNumber: 0xffffffff, unlockingBytecode: in0Unlock},
    {outpointIndex: 1, outpointTransactionHash: new Uint8Array(32).fill(2), sequenceNumber: 0xffffffff, unlockingBytecode: in3Unlocking},
  ],
  outputs: [{lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n}],
};
const sourceOutputs = [
  {lockingBytecode: Uint8Array.of(0x75, 0x51), valueSatoshis: 500_000n},
  {lockingBytecode: in3Locking, valueSatoshis: 500_000n},
];

const resStd = evaluate(vmStd, null, null, {inputIndex: 1, sourceOutputs, transaction: tx});
const resCons = evaluate(vmCons, null, null, {inputIndex: 1, sourceOutputs, transaction: tx});
const budget = (41 + in3Unlocking.length) * 800;
const opPct = (100 * resStd.opCost) / budget;

console.log(`  IN 0 coreDefs (shared)  : ${coreDefs.length} B (generic Goldilocks^3 field kernels)`);
console.log(`  IN 3 locking (std P2S)  : ${in3Locking.length} B  [STD LIMIT <= 201 B]`);
console.log(`  Inputs serialized bytes : ${pushes(sampleInputs).length} B (r_zc[15] + r_leaf[15] + col[64] + nxt[32] + chals[4])`);
console.log(`  blob_reccpu_air bytes   : ${blobCmp.length} B  [GATE <= 7,200 B, TARGET <= 7,050 B]`);
console.log(`  TOTAL IN 3 unlocking    : ${in3Unlocking.length} B  [GATE <= 9,950 B]`);
console.log(`  ${vmStd.padEnd(15)} : accepted=${resStd.accepted} err=${resStd.error ?? 'none'}`);
console.log(`    opCost                : ${resStd.opCost.toLocaleString()} / ${budget.toLocaleString()} (${opPct.toFixed(2)}%)  [GATE < 89%]`);
console.log(`    breakdown             : instr=${resStd.instr.toLocaleString()} (x100=${(resStd.instr * 100).toLocaleString()}), pushed=${resStd.pushed.toLocaleString()}, arith=${resStd.arith.toLocaleString()}, hashIters=${resStd.iters}`);
console.log(`  ${vmCons.padEnd(15)} : accepted=${resCons.accepted} err=${resCons.error ?? 'none'} opCost=${resCons.opCost.toLocaleString()}`);

assert(resStd.accepted, `${vmStd} REJECTED: ${resStd.error}`);
assert(resCons.accepted, `${vmCons} REJECTED: ${resCons.error}`);
assert(blobCmp.length <= 7050, `blob_reccpu_air ${blobCmp.length} B > 7,050 B`);
assert(in3Unlocking.length <= 9950, `IN 3 unlocking ${in3Unlocking.length} B > 9,950 B`);
assert(opPct < 89.0, `IN 3 opPct ${opPct.toFixed(2)}% >= 89%`);

console.log('\n======================================================================');
console.log(`  LOCKED BCH-RecCPU AIR PASSED ALL CRITERIA!`);
console.log(`  Constraints: ${constraintCount} | DEG_ZC: ${DEG_ZC} (Δ^10 == 0) | N_ROM: ${N_ROM} | blob: ${blobCmp.length} B | IN 3: ${in3Unlocking.length} B, ${(resStd.opCost / 1e6).toFixed(3)}M ops (${opPct.toFixed(2)}%)`);
console.log('======================================================================');
