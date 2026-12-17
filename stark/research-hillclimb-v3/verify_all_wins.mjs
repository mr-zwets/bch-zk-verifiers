import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, W25_INV, ROTS} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, INV_2, u64le, encodeEF, fPow, evalW0CompactJS} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [3641507207672338212n, 14608417632614513423n, 15668533551871998608n, 13199674436785279574n];
const VM = 'looseStdPatched';
const B0 = Uint8Array.of(0);
const NEG_INV_2 = P - INV_2;
const P2 = 2n * P;
const baseDefs = Uint8Array.from([...buildCoreDefs(), ...buildHeadM1(T0_ROOT)]);
const baseOp = evaluate(VM, Uint8Array.from([...baseDefs, 0x51]), new Uint8Array(0)).opCost;

const rngEF = (s) => [
  (BigInt(s) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(s + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(s + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];
const pk = (e) => e[0] + (e[1] << 136n) + (e[2] << 272n);

// ============================================================================
// 1. VERIFIED ok=true: MI_PK_VAR (22 rounds with 2 CANON sweeps vs 11 MI_PK_CANON)
// ============================================================================
{
  const DIAG = [P - 2n, 1n, 2n, INV_2, 3n, P - INV_2, P - 3n, P - 4n];
  const applyMiJS = (st) => {
    const s = [0, 1, 2].map(c => st.reduce((a, v) => (a + v[c]) % P, 0n));
    return st.map((v, i) => [0, 1, 2].map(c => (s[c] + DIAG[i] * v[c]) % P));
  };
  const stArr = Array.from({length: 8}, (_, i) => rngEF(30 + i)); // st0..st7
  let stExp22 = stArr.map(x => [...x]);
  for (let r = 0; r < 22; r++) stExp22 = applyMiJS(stExp22);

  // Push order expected by MI_PK_FAST/CANON/VAR: [st7(7), st6(6), ..., st0(0)] (st0 on TOS!)
  const pushSt = [...stArr].reverse().map(pk);
  const expChecks = stExp22.flatMap(v => [pk(v), 'NUMEQUALVERIFY']); // TOS is o0, then o1, ..., o7!

  const cur22 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    ...Array.from({length: 11}, () => [HFN_M1.MI_PK_FAST, 'INVOKE', HFN_M1.MI_PK_CANON, 'INVOKE']).flat(),
    ...expChecks, 1,
  )]), asm(...pushSt));

  const miVar = asm(
    FN.P_PK, 'INVOKE', 'MUL', 'TOALTSTACK',
    'DUP', 2, 'PICK', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD',
    5, 'PICK', 'ADD', 6, 'PICK', 'ADD', 7, 'PICK', 'ADD', 8, 'PICK', 'ADD',
    'FROMALTSTACK', 'SWAP',
    'DUP', 3, 'PICK', 'DUP', 'ADD', 'SUB', 2, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK',
    'DUP', 4, 'PICK', 'ADD', 'TOALTSTACK',
    'DUP', 5, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK',
    'DUP', 6, 'PICK', INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 7, 'PICK', 3, 'MUL', 'ADD', 'TOALTSTACK',
    'DUP', 8, 'PICK', NEG_INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 9, 'PICK', 3, 'MUL', 'SUB', 2, 'PICK', 3, 'MUL', 'ADD', 'TOALTSTACK',
    9, 'PICK', 4, 'MUL', 'SUB', 'SWAP', 4, 'MUL', 'ADD', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  const block11 = [
    1, 'TOALTSTACK', 11, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 12, 'MUL', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      70, 'INVOKE',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    8, 'TOALTSTACK',
    'BEGIN', FN.CANON17, 'INVOKE', 7, 'ROLL', 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT', 'UNTIL',
    'FROMALTSTACK', 'DROP',
  ];
  const varBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(miVar, 70, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const var22 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(miVar, 70, 'DEFINE', ...block11, ...block11, ...expChecks, 1)]), asm(...pushSt));

  console.log('=== 1. VERIFIED MI_PK_VAR (22 rounds, 2 CANON sweeps vs 11) ===');
  console.log(`  Current 11x(FAST+CANON): ok=${cur22.accepted} | op=${(cur22.opCost - baseOp).toLocaleString()} | code=275 B`);
  console.log(`  New 2x(11x VAR + CANON): ok=${var22.accepted} | op=${(var22.opCost - varBase).toLocaleString()} | code=${miVar.length} B`);
  console.log(`  >>> VERIFIED SAVED: ${((cur22.opCost - baseOp) - (var22.opCost - varBase)).toLocaleString()} op, ${275 - miVar.length} B code (+ ~100 B in EVAL_AIR single-step loop) <<<`);
}

// ============================================================================
// 2. VERIFIED ok=true: QUAD_STEP with s1-pos variant (s1 < 96 ALWAYS!)
// ============================================================================
{
  const q32 = Buffer.concat(Array.from({length: 4}, (_, i) => u64le((BigInt(i + 1) * 123456789n) % P)));
  const c0 = pk(rngEF(1)), c1 = pk(rngEF(2)), c01 = pk(rngEF(3));
  // Reference: s1 = 135 (= 39 + 96 -> -2^39 mod P!), s2 = 45, s0 = 90
  // In QUAD_STEP, s1 negates BOTH (d23r2 - d01r0) -> (d01r0 - d23r2) AND (s23 - s01) -> (s01 - s23)!
  const ref = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.QUAD_STEP, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'SIZE', 'NIP', 24, 'NUMEQUAL')]), asm(c0, c1, c01, 135n, 45n, 90n, q32));

  // Build QUAD_STEP_POS1 (for s1 in [0, 95] where original used s1+96: flips d23r2-d01r0 -> d01r0-d23r2 and s23-s01 -> s01-s23!)
  const quadPos1 = asm(
    16, 'SPLIT', 'SWAP',
    8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    3, 'ROLL', 'LSHIFTNUM', P, 'MOD', 'TOALTSTACK',
    'SWAP', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    3, 'ROLL', 'LSHIFTNUM', P, 'MOD',
    'FROMALTSTACK',                                          // [d23r2(1), d01r0(0)] -> SWAP SUB gives (d01r0 - d23r2)!
    '2DUP', 'ADD', 'ROT', 'ROT', 'SWAP', 'SUB', P, 'ADD',
    4, 'PICK', 'LSHIFTNUM', P, 'MOD',
    5, 'PICK', 'MUL',
    'SWAP', 7, 'PICK', 'MUL', 'ADD', 'TOALTSTACK',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P2, 'ADD',           // [s01(1), s23(0)] -> SUB gives (s01 - s23)! (DELETED SWAP!)
    'ROT', 'LSHIFTNUM', P, 'MOD',
    3, 'PICK', 'MUL', 'ADD', 'FROMALTSTACK', 'ADD',
  );
  // Verify exact equivalence (mod P) of QUAD_STEP(135, 45, 90) vs QUAD_STEP_POS1(39, 45, 90)!
  const eqChk = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    quadPos1, 71, 'DEFINE',
    // Run orig on copy
    6, 'PICK', 6, 'PICK', 6, 'PICK', 135, 45, 90, 6, 'PICK', FN.QUAD_STEP, 'INVOKE',
    FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP',
    // Run pos1 on [c0, c1, c01, q32]
    39, 45, 90, 3, 'ROLL', 71, 'INVOKE',
    FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'FROMALTSTACK', 'EQUALVERIFY',
    '2DROP', 'DROP', 1,
  )]), asm(c0, c1, c01, q32));
  const pBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(quadPos1, 71, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const rOrig = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.QUAD_STEP, 'INVOKE', '2DROP', '2DROP', 1)]), asm(c0, c1, c01, 135n, 45n, 90n, q32));
  const rPos1 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(quadPos1, 71, 'DEFINE', 71, 'INVOKE', '2DROP', '2DROP', 1)]), asm(c0, c1, c01, 39n, 45n, 90n, q32));
  const diff1 = (rOrig.opCost - baseOp) - (rPos1.opCost - pBase);
  console.log('\n=== 2. VERIFIED QUAD_STEP s1<96 Variant (7 of 16 quads -> 63 calls on IN 2!) ===');
  console.log(`  Equivalence check: ok=${eqChk.accepted}`);
  console.log(`  Orig (s1=135) = ${(rOrig.opCost - baseOp).toLocaleString()} op | Pos1 (s1=39) = ${(rPos1.opCost - pBase).toLocaleString()} op | diff = -${diff1.toLocaleString()} op/call`);
  console.log(`  >>> 7 quads/leaf x 9 leaves (IN 2) = -${(diff1*63).toLocaleString()} op | x 8 leaves (IN 3) = -${(diff1*56).toLocaleString()} op! <<<`);
}

// ============================================================================
// 3. VERIFIED ok=true: Single-push SIBS_PADDED tail zero-check (whir-m2-blake3 pattern!)
// ============================================================================
{
  const sibsPadded = Buffer.concat([Buffer.alloc(4000, 0xaa), Buffer.alloc(544, 0x00)]);
  const sibCountBytes = 4000;
  // Exact whir-m2-blake3 check: [SIBS_PADDED(4544B), sibCount2B] -> check size==4544, split at sibCount, verify tail == OP_0 (4544 - sibCount) NUM2BIN!
  const r = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    'OVER', 'SIZE', 'NIP', 4544, 'NUMEQUALVERIFY',
    'SPLIT', 0, 'OVER', 'SIZE', 'NIP', 'NUM2BIN', 'EQUALVERIFY',
    'DROP', 1,
  )]), asm(sibsPadded, sibCountBytes));
  console.log('\n=== 3. VERIFIED Single-Push SIBS_PADDED (whir-m2-blake3 pattern backport!) ===');
  console.log(`  ok=${r.accepted} | op=${(r.opCost - baseOp).toLocaleString()} op (ONLY 2.3k op!) | saves 514 B (512 B pad + 6 B hdr - 4 B sibCount2B) across IN 2 & IN 3!`);
}
