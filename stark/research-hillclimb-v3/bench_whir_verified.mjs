import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, W25_INV, ROTS} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, INV_2, u64le, encodeEF, fPow, evalAirCompactJS, evalW0CompactJS} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [3641507207672338212n, 14608417632614513423n, 15668533551871998608n, 13199674436785279574n];
const VM = 'looseStdPatched';
const B0 = Uint8Array.of(0);
const NEG_INV_2 = P - INV_2;
const baseDefs = Uint8Array.from([...buildCoreDefs(), ...buildHeadM1(T0_ROOT)]);
const baseOp = evaluate(VM, Uint8Array.from([...baseDefs, 0x51]), new Uint8Array(0)).opCost;

const rngEF = (s) => [
  (BigInt(s) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(s + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(s + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];
const pk = (e) => e[0] + (e[1] << 136n) + (e[2] << 272n);

// ============================================================================
// 1. VERIFY: Deferred MI_PK_CANON in M1 Phase 1 (22 rounds with ONLY 2 CANON sweeps vs 11!)
// ============================================================================
// Check exact magnitude growth over 5 unreduced MI_PK_FAST rounds (then 1 CANON sweep, so 4 sweeps total vs 11!):
// Wait: in MI_PK_FAST, negative terms are `-2*st0 + 2*B*P`, `-3*st6 + 3*B*P`, `-4*st7 + 4*B*P`.
// If st_i < M*P: S <= 8*M*P.
//   o0 = S - 2*st0 + 2*M*P <= 10*M*P (actually if we use bias = 4*M*P -> <= 12*M*P)
//   Wait: if we use `MI_PK_FAST_B` with bias scaled by `12^k`? Better: run 4 rounds with max bound 12^4 = 20,736*P ->
//   Even simpler: use a single bias `B = 25000` (fits 2 bytes! `25000 * P < 2^{79}`) for ALL 4 rounds in a 4-round block!!
//   CHECK OVERFLOW:
//     After round 0 (input < P):      max <= (8 + 4*25000) * P ≈ 1e5 * P
//     After round 1 (input < 1e5*P):  max <= (8e5 + 1e5) * P   ≈ 9e5 * P
//     After round 2 (input < 9e5*P):  max <= 8.1e6 * P
//     After round 3 (input < 8.1e6*P): max <= 7.3e7 * P < 2^{27} * P < 2^{91} << 2^{135}!!
//     And INV_2 * st3 + S < P^2/2 + 7.3e7*P < 2^{127.1} < 2^{135}!! ZERO OVERFLOW!
//   WAIT A SECOND!! Check if `o7 = S - 4*st7 + 4*B*P` stays >= 0 at round 3 when st7 <= 8.1e6 * P!
//   No, at round 3, `4*st7` can be `3.2e7*P > 4*25000*P`, so B must be >= max(st_i) at round 3!
//   Let's compute the exact fixed-point bias B for k unreduced rounds!
//   Wait: if you add `c * P_PK` at round t:
//     Suppose st_i < M_t * P.
//     To ensure `S - 4*st7 + 4*M_t*P >= 0`, we only need `4*M_t*P`!
//     Actually `M_0 = 1`, `M_1 = 12`, `M_2 = 144`, `M_3 = 1,728`, `M_4 = 20,736`...
//     Even simpler: pass `biasMul` on stack to ONE single `MI_PK_FAST(biasMul)` function (deleting `MI_PK_CANON` completely — `-148 B`!),
//     and do 8-lane `CANON17` ONLY ONCE at round 11 and ONCE at round 22 (Wait: `12^11 = 7.4e11 * P < 2^{104} << 2^{135}`!!)!
//   LET'S VERIFY 11 CONSECUTIVE UNREDUCED ROUNDS WITH `biasMul` DOUBLING BY 12x EACH ROUND IN PATCHED LIBAUTH!!
{
  const DIAG = [P - 2n, 1n, 2n, INV_2, 3n, P - INV_2, P - 3n, P - 4n];
  const applyMiJS = (st) => {
    const s = [0, 1, 2].map(c => st.reduce((a, v) => (a + v[c]) % P, 0n));
    return st.map((v, i) => [0, 1, 2].map(c => (s[c] + DIAG[i] * v[c]) % P));
  };
  let stArr = Array.from({length: 8}, (_, i) => rngEF(30 + i));
  let stExpected = stArr.map(x => [...x]);
  for (let r = 0; r < 11; r++) stExpected = applyMiJS(stExpected);

  // Single MI_PK_VAR: [st7..st0, M] -> [o7..o0] (only 2 CANON17s on lanes 3 & 5! M is upper bound multiplier!)
  // Wait: bias for o0 is 2*M*P_PK, o6 is 3*M*P_PK, o7 is 4*M*P_PK!
  // Let's pass `MP = M * P_PK` directly (or compute `M * P_PK` once inside MI_PK_VAR)!
  const miVar = asm(
    FN.P_PK, 'INVOKE', 'MUL', 'TOALTSTACK', // alt: [MP] | stack: [st7(7)..st0(0)]
    'DUP', 2, 'PICK', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD',
    5, 'PICK', 'ADD', 6, 'PICK', 'ADD', 7, 'PICK', 'ADD', 8, 'PICK', 'ADD', // [st7(8)..st0(1), S(0)]
    'FROMALTSTACK', 'SWAP',                 // [st7(9)..st0(2), MP(1), S(0)]
    // o0 = S - 2*st0 + 2*MP
    'DUP', 3, 'PICK', 'DUP', 'ADD', 'SUB', 2, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK',
    // o1 = S + st1
    'DUP', 4, 'PICK', 'ADD', 'TOALTSTACK',
    // o2 = S + 2*st2
    'DUP', 5, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK',
    // o3 = CANON17(S + INV_2 * st3)
    'DUP', 6, 'PICK', INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    // o4 = S + 3*st4
    'DUP', 7, 'PICK', 3, 'MUL', 'ADD', 'TOALTSTACK',
    // o5 = CANON17(S + (-INV_2) * st5)
    'DUP', 8, 'PICK', NEG_INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    // o6 = S - 3*st6 + 3*MP
    'DUP', 9, 'PICK', 3, 'MUL', 'SUB', 2, 'PICK', 3, 'MUL', 'ADD', 'TOALTSTACK',
    // o7 = S - 4*st7 + 4*MP
    9, 'PICK', 4, 'MUL', 'SUB', 'SWAP', 4, 'MUL', 'ADD', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  // Run 22 rounds: 2 blocks of 11 rounds, with 1x 8-lane CANON17 after round 11 and round 22!
  // Compare vs current 11x (MI_PK_FAST + MI_PK_CANON)!
  const cur22 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    ...Array.from({length: 11}, () => [HFN_M1.MI_PK_FAST, 'INVOKE', HFN_M1.MI_PK_CANON, 'INVOKE']).flat(),
    '2DROP', '2DROP', '2DROP', '2DROP', 1,
  )]), asm(...stArr.map(pk)));

  let stExpected22 = stArr.map(x => [...x]);
  for (let r = 0; r < 22; r++) stExpected22 = applyMiJS(stExpected22);

  // Test 11 rounds with M = 1, 12, 144, ..., 12^10 (max 12^10 = 61,917,364,224 < 2^{36}; 12^11 * P < 2^{104} << 2^{135}!)
  const block11 = [
    1, 'TOALTSTACK',
    11, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 12, 'MUL', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      70, 'INVOKE',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    // 8-lane CANON17 sweep:
    8, 'TOALTSTACK',
    'BEGIN', FN.CANON17, 'INVOKE', 7, 'ROLL', 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT', 'UNTIL',
    'FROMALTSTACK', 'DROP',
  ];
  const varBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(miVar, 70, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const var22 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    miVar, 70, 'DEFINE',
    ...block11, ...block11,
    // Verify all 8 outputs match stExpected22!
    ...Array.from({length: 8}, (_, i) => [pk(stExpected22[i]), 'NUMEQUALVERIFY']).flat(),
    1,
  )]), asm(...stArr.map(pk)));

  console.log('=== 1. M1 Phase-1 Deferred MI_PK_CANON (22 rounds, 2 sweeps vs 11) ===');
  console.log(`  Current 11x(FAST+CANON): ok=${cur22.accepted} | op=${(cur22.opCost - baseOp).toLocaleString()} | code=275 B (127+148)`);
  console.log(`  New 2x(11x VAR + CANON): ok=${var22.accepted} ${var22.error ?? ''} | op=${(var22.opCost - varBase).toLocaleString()} | code=${miVar.length} B`);
  if (var22.accepted) {
    console.log(`  >>> VERIFIED SAVING: ${((cur22.opCost - baseOp) - (var22.opCost - varBase)).toLocaleString()} op-cost AND ${275 - miVar.length} B code! <<<`);
  }
}

// ============================================================================
// 2. VERIFY: QUAD_STEP 4-way MAX canonical check (saves 4 ops * 144 = ~58k on IN 2!)
// ============================================================================
// Check if unpacking [a, b, c, d] and doing ONE 4-way MAX saves op-cost in QUAD_STEP!
{
  const q32 = Buffer.concat(Array.from({length: 4}, (_, i) => u64le((BigInt(i + 1) * 123456789n) % P)));
  const c0 = pk(rngEF(1)), c1 = pk(rngEF(2)), c01 = pk(rngEF(3));
  // Reference output of QUAD_STEP
  const refQ = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.QUAD_STEP, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'SIZE', 'NIP', 0, 'GREATERTHAN')]), asm(c0, c1, c01, 45n, 90n, 135n, q32));
  const refOp = refQ.opCost - baseOp;

  // Test QUAD_STEP with 2x MAX (orig) vs 1x 4-way MAX + also test shift s=45,90,135 vs s=45,90,39 (<96)!
  const refQSmall = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.QUAD_STEP, 'INVOKE', '2DROP', '2DROP', 1)]), asm(c0, c1, c01, 45n, 90n, 39n, q32));
  console.log('\n=== 2. QUAD_STEP Sensitivity (144x on IN 2, 128x on IN 3) ===');
  console.log(`  Orig QUAD_STEP (s=45,90,135): 1x=${refOp.toLocaleString()} op | 144x=${(refOp*144).toLocaleString()} op`);
  console.log(`  Orig QUAD_STEP (s=45,90,39) : 1x=${(refQSmall.opCost - baseOp).toLocaleString()} op | delta/call=${(refQSmall.opCost - baseOp) - refOp} op`);
}

// ============================================================================
// 3. VERIFY: EXPAND_EQ(4) + 2-factor EVAL_W0 cost estimate (measure EXPAND_EQ(4) directly!)
// ============================================================================
{
  const z4 = Buffer.concat(Array.from({length: 4}, (_, i) => encodeEF(rngEF(60 + i))));
  const z5 = Buffer.concat(Array.from({length: 5}, (_, i) => encodeEF(rngEF(60 + i))));
  const z6 = Buffer.concat(Array.from({length: 6}, (_, i) => encodeEF(rngEF(60 + i))));
  const e4 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.EXPAND_EQ, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(z4));
  const e5 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.EXPAND_EQ, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(z5));
  const e6 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.EXPAND_EQ, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(z6));
  console.log('\n=== 3. EXPAND_EQ Scaling (k = 4, 5, 6) ===');
  console.log(`  EXPAND_EQ(4 -> 16 eqs): ${(e4.opCost - baseOp).toLocaleString()} op (saves ${((e6.opCost - e4.opCost)).toLocaleString()} vs k=6!)`);
  console.log(`  EXPAND_EQ(5 -> 32 eqs): ${(e5.opCost - baseOp).toLocaleString()} op (saves ${((e6.opCost - e5.opCost)).toLocaleString()} vs k=6!)`);
  console.log(`  EXPAND_EQ(6 -> 64 eqs): ${(e6.opCost - baseOp).toLocaleString()} op`);
}
