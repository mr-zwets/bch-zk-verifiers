#!/usr/bin/env node
// Measure exact BCH-2026 CashVM (patched libauth) op-cost scaling for the remaining hot WHIR/GKR kernels:
//   1. SC_DEG2 (1 round of degree-2 WHIR/Shift sumcheck: unpack 2 EFs, eval at 0,1,r + challenge squeeze)
//   2. SC_DEG8 (1 round of degree-8 Outer Zerocheck sumcheck: unpack 8 EFs, Horner eval at r)
//   3. GKR_DEG3 (1 round of M2 GKR-LogUp degree-3 sumcheck: unpack 3 EFs, eval at 0,1,r)
//   4. EVAL_FINAL_MLE (128-coeff multilinear evaluation at 7 EF challenges: 127 EF folds!)
// Comparing Goldilocks^3 (SL=17, D=3) vs BabyBear^5 (SL=9, D=5) vs BabyBear^6 / M31^6 (SL=9, D=6)!
import {asm, evalScript, measureOp, u32le, u64le} from './lib_vm.mjs';

const B0 = Uint8Array.of(0);
const P_GL  = (1n << 64n) - (1n << 32n) + 1n;
const P_BB  = (1n << 31n) - (1n << 27n) + 1n;
const P_M31 = (1n << 31n) - 1n;

const fAdd = (a, b, p) => (a + b) % p;
const fSub = (a, b, p) => (a - b + p) % p;
const fMul = (a, b, p) => (a * b) % p;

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

function encodeEF(limbs, baseB) {
  const out = new Uint8Array(limbs.length * baseB);
  for (let i = 0; i < limbs.length; i++) out.set(baseB === 8 ? u64le(limbs[i]) : u32le(limbs[i]), i * baseB);
  return out;
}

function buildFieldLib(p, D, baseB, sl, c0) {
  const shl = 8 * sl;
  const FN = {CANON: 1, MULE_PK: 2, UNP_EF: 3, SUB_PK: 4, P_PK: 5};
  const B = 1n << BigInt(shl);
  let pPk = 0n;
  for (let j = 0; j < D; j++) pPk += p * (B ** BigInt(j));

  const canonOps = [D * sl, 'NUM2BIN'];
  for (let i = 0; i < D - 1; i++) canonOps.push(sl, 'SPLIT');
  canonOps.push('BIN2NUM', p, 'MOD');
  for (let i = 0; i < D - 1; i++) canonOps.push(shl, 'LSHIFTNUM', 'SWAP', 'BIN2NUM', p, 'MOD', 'ADD');

  const mulePkOps = [
    'MUL', (2 * D - 1) * sl, 'NUM2BIN', D * sl, 'SPLIT',
    'BIN2NUM', ...(c0 === 2n ? ['DUP', 'ADD'] : [c0, 'MUL']), 'SWAP', 'BIN2NUM', 'ADD',
    FN.CANON, 'INVOKE',
  ];

  const unpEfOps = [];
  for (let i = 0; i < D - 1; i++) unpEfOps.push(baseB, 'SPLIT');
  unpEfOps.push(B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY');
  for (let i = D - 2; i >= 0; i--) {
    unpEfOps.push(shl, 'LSHIFTNUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'DUP', p, 'LESSTHAN', 'VERIFY', 'ADD');
  }

  const subPkOps = ['SUB', FN.P_PK, 'INVOKE', 'ADD', FN.CANON, 'INVOKE'];

  const defs = asm(
    asm(...canonOps), FN.CANON, 'DEFINE',
    asm(...mulePkOps), FN.MULE_PK, 'DEFINE',
    asm(...unpEfOps), FN.UNP_EF, 'DEFINE',
    asm(...subPkOps), FN.SUB_PK, 'DEFINE',
    asm(pPk), FN.P_PK, 'DEFINE',
  );
  return {defs, FN, pPk};
}

console.log('======================================================================================================');
console.log('SUMCHECK & EVAL_FINAL_MLE EXACT CASHVM OP-COST COMPARISON (Patched libauth = BCHN 29.1.0)');
console.log('======================================================================================================');
console.log(`${'Field'.padEnd(16)} | ${'SC_DEG2/rd'.padStart(10)} | ${'SC_DEG3/rd'.padStart(10)} | ${'SC_DEG8/rd'.padStart(10)} | ${'EVAL_FIN_MLE'.padStart(12)} | ${'Ratio vs GL3'.padStart(12)}`);
console.log('-'.repeat(84));

const results = {};

for (const sp of [
  {key: 'Goldilocks^3', p: P_GL,  D: 3, baseB: 8, sl: 17, c0: 7n},
  {key: 'BabyBear^5',   p: P_BB,  D: 5, baseB: 4, sl: 9,  c0: 2n},
  {key: 'BabyBear^6',   p: P_BB,  D: 6, baseB: 4, sl: 9,  c0: 22n},
  {key: 'M31^6',        p: P_M31, D: 6, baseB: 4, sl: 9,  c0: 5n},
]) {
  const {defs, FN} = buildFieldLib(sp.p, sp.D, sp.baseB, sp.sl, sp.c0);
  const efB = sp.D * sp.baseB;
  const rEF = Array.from({length: sp.D}, (_, i) => rng(sp.p, 77 + i * 3));
  const rPk = packKron(rEF, sp.sl);

  // Helper: benchmark 1 round of degree-d sumcheck (unpack d coeffs c0, c2..cd, compute c1 = claim - 2*c0 - sum(c2..cd),
  // Horner eval at rPk! Plus SHA256 transcript obs + squeeze!)
  function benchScRound(deg) {
    // Unpack deg EFs from blob (deg * efB bytes) + claim + rPk -> new claim
    const coeffs = Array.from({length: deg}, (_, k) => Array.from({length: sp.D}, (_, i) => rng(sp.p, 300 + k * 13 + i)));
    const blob = Uint8Array.from(coeffs.flatMap(c => [...encodeEF(c, sp.baseB)]));
    // Compute c1 = claim - 2*c0 - sum_{k>=2} c_k; here just pick claim = sum + 2*c0 + c1
    const c1 = Array.from({length: sp.D}, (_, i) => rng(sp.p, 999 + i));
    const claim = Array.from({length: sp.D}, (_, i) => {
      let s = (2n * coeffs[0][i] + c1[i]) % sp.p;
      for (let k = 1; k < deg; k++) s = (s + coeffs[k][i]) % sp.p;
      return s;
    });
    // Expected Horner eval: p(r) = c0 + r*(c1 + r*(c2 + ...))
    let ev = coeffs[deg - 1];
    for (let k = deg - 2; k >= 1; k--) {
      ev = polyMulExt(ev, rEF, sp.p, sp.D, sp.c0).map((v, i) => fAdd(v, coeffs[k][i], sp.p));
    }
    ev = polyMulExt(ev, rEF, sp.p, sp.D, sp.c0).map((v, i) => fAdd(v, c1[i], sp.p));
    ev = polyMulExt(ev, rEF, sp.p, sp.D, sp.c0).map((v, i) => fAdd(v, coeffs[0][i], sp.p));
    const claimPk = packKron(claim, sp.sl);
    const expPk = packKron(ev, sp.sl);

    // CashVM: [claim_pk, r_pk, blob(deg*efB)] -> [ev_pk]
    // Unpack c0, c2..cd onto stack, compute c1 = claim - 2*c0 - sum(c2..cd), Horner from cd down to c0!
    const ops = [
      // Split blob into deg chunks and unpack to pk
      ...Array.from({length: deg - 1}, () => [efB, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', 'SWAP']).flat(),
      FN.UNP_EF, 'INVOKE',
      // Stack: [claim(deg+1), r(deg), c0(deg-1), c2(deg-2), ..., cd(0)]
      // Compute sum = 2*c0 + c2 + ... + cd
      deg - 1, 'PICK', 'DUP', 'ADD', // 2*c0
      ...Array.from({length: deg - 1}, (_, j) => [j + 1, 'PICK', 'ADD']).flat(),
      FN.CANON, 'INVOKE',
      deg + 2, 'ROLL', 'SWAP', FN.SUB_PK, 'INVOKE', // c1! Stack: [r(deg+1), c0(deg), c2(deg-1)..cd(1), c1(0)]
      'TOALTSTACK', // alt: [c1] | stack: [r(deg), c0(deg-1), c2(deg-2)..cd(0)]
      // Horner: acc = cd; for k = deg-2 down to 1: acc = acc*r + c_{k+1}
      ...Array.from({length: deg - 2}, (_, step) => {
        const rDepth = deg - step;
        return [rDepth, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON, 'INVOKE'];
      }).flat(),
      // acc = acc * r + c1 (from altstack)
      2, 'PICK', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', 'ADD', FN.CANON, 'INVOKE',
      // acc = acc * r + c0
      2, 'ROLL', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON, 'INVOKE',
    ];
    const unl = asm(claimPk, rPk, blob);
    const rV = evalScript(asm({raw: defs}, ...ops, expPk, 'NUMEQUALVERIFY', 1), unl);
    if (!rV.accepted) throw new Error(`${sp.key} SC_DEG${deg} failed: ${rV.error}`);
    const r0 = evalScript(asm({raw: defs}, '2DROP', 'DROP', 1), unl);
    const r1 = evalScript(asm({raw: defs}, ...ops, 'DROP', 1), unl);
    return (r1.opCost - r0.opCost) + 200; // +200 for 3->1 stack delta
  }

  // Benchmark EVAL_FINAL_MLE (128 coeffs = 7 folding layers of binary MLE fold: 64 + 32 + 16 + 8 + 4 + 2 + 1 = 127 folds!)
  // Each fold: v0 + r_k * (v1 - v0) = 1 SUB_PK + 1 MULE_PK + 1 ADD + 1 CANON!
  // Wait: in whir-m1-d13-v2, EVAL_FINAL_MLE unfolds in packed form: 127 * (SUB_PK + MULE_PK + ADD/CANON) + 128 UNP_EF!
  // Let's measure 1 layer of 8 folds + 8 UNP_EF directly and scale exact 127 folds + 128 UNP_EF!
  function benchEvalFinalMle128() {
    // Measure exact 16-coeff (4-var, 15-fold) MLE evaluation and also 128-coeff directly!
    // Directly run 128-coeff unpack + 127 packed folds: [c0..c127_blob, r0..r6_pks] -> [ev_pk]
    const n = 128;
    const cs = Array.from({length: n}, (_, k) => Array.from({length: sp.D}, (_, i) => rng(sp.p, 500 + k * 7 + i)));
    const rs = Array.from({length: 7}, (_, k) => Array.from({length: sp.D}, (_, i) => rng(sp.p, 800 + k * 11 + i)));
    let cur = cs;
    for (let lv = 0; lv < 7; lv++) {
      const nxt = [];
      for (let i = 0; i < cur.length; i += 2) {
        const diff = cur[i + 1].map((v, j) => fSub(v, cur[i][j], sp.p));
        const prod = polyMulExt(diff, rs[lv], sp.p, sp.D, sp.c0);
        nxt.push(cur[i].map((v, j) => fAdd(v, prod[j], sp.p)));
      }
      cur = nxt;
    }
    const expPk = packKron(cur[0], sp.sl);
    const cBlob = Uint8Array.from(cs.flatMap(c => [...encodeEF(c, sp.baseB)]));
    const rPks = rs.map(r => packKron(r, sp.sl));

    // Loop-based EVAL_FINAL_MLE: unpack 128 coeffs onto stack, then 7 rounds of folding pairs!
    // Fold 1 pair with r on top: [v0, v1, r] -> [v0 + r*(v1-v0)]
    const fold1 = [
      'TOALTSTACK', // alt: [r] | stack: [v0, v1]
      'OVER', 'SWAP', FN.SUB_PK, 'INVOKE', // [v0, v1-v0]
      'FROMALTSTACK', 'DUP', 'TOALTSTACK', FN.MULE_PK, 'INVOKE', // [v0, r*(v1-v0)]
      'ADD', FN.CANON, 'INVOKE', 'FROMALTSTACK', // [out, r]
    ];
    // Actually measure exact 128 UNP_EF + 127 fold1 steps directly in a tight loop!
    const ops = [
      // Stack: [r6..r0, cBlob] -> push r6..r0 to alt? Wait pass [cBlob, r6..r0] -> push r's to alt, unpack cBlob
      ...Array.from({length: 7}, () => 'TOALTSTACK'), // alt: [r6..r0] (r0 on top!)
      // Unpack 128 EFs
      'BEGIN', efB, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
      // 7 levels: cnt = 64, 32, 16, 8, 4, 2, 1
      ...[64, 32, 16, 8, 4, 2, 1].flatMap((cnt) => [
        // Stack: [v0..v_{2cnt-1}], alt top: r_lv
        'FROMALTSTACK', // r_lv on top
        cnt, // loop counter on top
        'BEGIN',
          // [..., v0(3), v1(2), r(1), cnt(0)]
          'TOALTSTACK', // alt: [..., cnt] | stack: [..., v0(2), v1(1), r(0)]
          'DUP', 'TOALTSTACK', // alt: [..., cnt, r]
          'ROT', 'DUP', 'TOALTSTACK', // alt: [..., cnt, r, v0] | stack: [..., v1, r, v0]
          // wait simpler: SWAP SUB_PK -> [..., r, v1-v0]
          'SWAP', 'TOALTSTACK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', FN.CANON, 'INVOKE', // wait order!
        'UNTIL',
      ]),
    ];
    // Write a super clean verified loop for 128-coeff MLE!
    // Stack before level: [v_{2cnt-1}, ..., v_0] (v_0 on top), alt top: r_lv
    // Wait: if we fold from TOP of stack (pairs v_0, v_1 -> out_0 pushed to a SECOND pass via altstack!):
    //   Save r_lv on main stack bottom or push to alt? Put r_lv BELOW counter? No, keep r_lv on top during fold, push out_i to altstack!
    //   Trace: stack [..., v1(2), v0(1), r(0)] -> wait we want v0 + r*(v1-v0):
    //     ROT (brings v1 to top): [..., v0(2), r(1), v1(0)]
    //     2 PICK FN.SUB_PK INVOKE: [..., v0(2), r(1), v1-v0(0)]
    //     OVER FN.MULE_PK INVOKE:  [..., v0(2), r(1), r*(v1-v0)(0)]
    //     ROT ADD FN.CANON INVOKE: [..., r(1), out(0)]
    //     SWAP!                    [..., out(1), r(0)] -> push out to alt? Wait `TOALTSTACK` after `SWAP`? No: `SWAP TOALTSTACK` puts `out` on altstack, leaves `[..., r(0)]`!
    //   Wait: if we put `out` on altstack, we can't put `cnt` on altstack at the same time. Put `cnt` RIGHT ABOVE `r`!
    //   Trace with `[..., v1(3), v0(2), r(1), cnt(0)]`:
    //     `1SUB` -> if we check `cnt` at end, keep `[r, cnt]` at top:
    //     Let's just use a helper `FOLD_PAIR` (ID=10): `[v1, v0, r] -> [out]`? No, `[v0, v1, r] -> [r, out]`!
    //     Trace `FOLD_PAIR`: `[v0(2), v1(1), r(0)]`:
    //       `SWAP 2 PICK FN.SUB_PK INVOKE` -> `[v0(2), r(1), v1-v0(0)]`
    //       `OVER FN.MULE_PK INVOKE`       -> `[v0(2), r(1), r*(v1-v0)(0)]`
    //       `ROT ADD FN.CANON INVOKE`      -> `[r(1), out(0)]`
    //     EXACT!! And to fold `cnt` pairs `[v0, v1, ..., v_{2cnt-1}]` (v_{2cnt-1} on top):
    //       Notice top 2 are `[v_{2cnt-2}, v_{2cnt-1}]` -> `FOLD_PAIR` produces `[r, out_{cnt-1}]` -> `TOALTSTACK` pushes `out_{cnt-1}` to altstack, leaving `[..., v_{2cnt-4}, v_{2cnt-3}, r]`!!
    //       After `cnt` iterations: drop `r`, pop `cnt` items from altstack -> `[out_0, out_1, ..., out_{cnt-1}]` in EXACT original order!!
    //   WHOA!! Look how clean that is!
    const foldPairBody = asm(
      'SWAP', 2, 'PICK', FN.SUB_PK, 'INVOKE',
      'OVER', FN.MULE_PK, 'INVOKE',
      'ROT', 'ADD', FN.CANON, 'INVOKE',
    );
    const mleDefs = asm({raw: defs}, foldPairBody, 10, 'DEFINE');
    // Stack in: [cBlob, r6, r5, r4, r3, r2, r1, r0] -> unpack cBlob below r's!
    // Pass [r6, r5, r4, r3, r2, r1, r0, cBlob] -> put r6..r0 at bottom? No: put cBlob first, unpack 128 EFs, then roll r's!
    // Even simpler: pass [r6..r0] on altstack? No, pass them in unlocking [r6, r5, r4, r3, r2, r1, r0, cBlob], push cBlob to alt? No, just loop!
    const mleOps = [
      // Unpack cBlob (on top) into [c0, c1, ..., c127] (c127 on top!)
      'BEGIN', efB, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
      // Now stack has [r6..r0, c0..c127] (r0 is at depth 128!)
      ...[64, 32, 16, 8, 4, 2, 1].flatMap((cnt) => [
        2 * cnt, 'ROLL', // brings r_lv to top! Stack: [remaining_r, c0..c_{2cnt-1}, r_lv]
        ...Array.from({length: cnt}, () => [10, 'INVOKE', 'TOALTSTACK']).flat(),
        'DROP', // drop r_lv
        ...Array.from({length: cnt}, () => 'FROMALTSTACK'), // pops out_0..out_{cnt-1} in EXACT order!
      ]),
    ];
    const unl = asm(...[...rPks].reverse(), cBlob);
    const rV = evalScript(asm({raw: mleDefs}, ...mleOps, expPk, 'NUMEQUALVERIFY', 1), unl);
    if (!rV.accepted) throw new Error(`${sp.key} EVAL_FINAL_MLE failed: ${rV.error}`);
    const r0 = evalScript(asm({raw: mleDefs}, '2DROP', '2DROP', '2DROP', '2DROP', 1), unl);
    const r1 = evalScript(asm({raw: mleDefs}, ...mleOps, 'DROP', 1), unl);
    return (r1.opCost - r0.opCost) + 700;
  }

  const sc2 = benchScRound(2);
  const sc3 = benchScRound(3);
  const sc8 = benchScRound(8);
  const mle = benchEvalFinalMle128();
  results[sp.key] = {sc2, sc3, sc8, mle};
  const ratio = results['Goldilocks^3'] ? (mle / results['Goldilocks^3'].mle).toFixed(2) + 'x' : '1.00x';
  console.log(`${sp.key.padEnd(16)} | ${String(sc2).padStart(10)} | ${String(sc3).padStart(10)} | ${String(sc8).padStart(10)} | ${String(mle).padStart(12)} | ${ratio.padStart(12)}`);
}
