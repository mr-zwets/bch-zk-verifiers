// Unit test + BCH-2026 libauth benchmark of core CashVM WHIR kernels on a real M1 proof.
import fs from 'node:fs';
import {asm} from './lib/asm.mjs';
import {evaluate} from './lib/vm.mjs';
import {
  buildCoreDefs, FN, SHK, W19, W20, W24_INV, W23_INV, G1_INV, G1_8, makePow16Table,
} from './lib/kernels.mjs';
import {
  P, efMul, efAdd, efSub, encodeEF, u32le, fPow,
  parseWhirProof, shardPrunedMultiproof, sha256,
} from './lib/js_ref.mjs';

const DEFS = buildCoreDefs();
console.log(`Core OP_DEFINE library size: ${DEFS.length} B`);
const base = evaluate('looseCons', asm({raw: DEFS}, 1), new Uint8Array(0));

function runKernel(label, script) {
  const lock = asm({raw: DEFS}, {raw: script});
  const r = evaluate('looseCons', lock, new Uint8Array(0));
  if (!r.accepted) {
    console.error(`[FAIL] ${label}:`, r);
    process.exit(1);
  }
  const net = r.opCost - base.opCost;
  console.log(`[PASS] ${label.padEnd(48)} | netOp=${String(net).padStart(9)} | iters=${String(r.iters).padStart(4)}`);
  return r;
}

// 1. Field & EF primitives
{
  const a = [12345678901234567n, 9876543210987654n, P - 77n];
  const b = [P - 3n, 42424242424242n, 1111111111111111n];
  runKernel('MULE (Goldilocks^3 mod X^3 - 7)', asm(...a, ...b, FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(efMul(a, b)), 'EQUAL'));
  runKernel('ADDE', asm(...a, ...b, FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(efAdd(a, b)), 'EQUAL'));
  runKernel('SUBE', asm(...a, ...b, FN.SUBE, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(efSub(a, b)), 'EQUAL'));
  runKernel('POW_F (4-bit radix-16, 20-bit exp)', asm(makePow16Table(W19), 345678, FN.POW_F, 'INVOKE', fPow(W19, 345678), 'NUMEQUAL'));
}

// 2. Real proof kernels
const jpath = process.argv[2] || '/tmp/whir-m1-prod-00.json';
const vec = JSON.parse(fs.readFileSync(jpath, 'utf8'));
const proofBytes = Buffer.from(vec.proofHex, 'hex');
const pubIn = {root: vec.root.map(BigInt), nf: vec.nf.map(BigInt), ctx: vec.ctxLanes.map(BigInt)};
const parsed = parseWhirProof(proofBytes, pubIn, {foldPow: vec.foldPow, queryPow: vec.queryPow});
console.log(`\nLoaded M1 proof: ${proofBytes.length} B (u0=${parsed.q0Unique.length}, sib0=${parsed.sib0.length}, u1=${parsed.q1Unique.length}, sib1=${parsed.sib1.length})`);

// 3. Pruned Merkle multiproofs (full + sharded)
{
  const layer0 = Buffer.concat(parsed.t0Leaves.map((l) => Buffer.concat([u32le(l.idx), l.hash])));
  runKernel(`MERKLE_PRUNED Tree 0 full (${parsed.q0Unique.length}q, ${parsed.sib0.length} sibs)`, asm(
    parsed.rt0, 19, layer0, Buffer.concat(parsed.sib0), FN.MERKLE_PRUNED, 'INVOKE', 1,
  ));
  const layer1 = Buffer.concat(parsed.t1Leaves.map((l) => Buffer.concat([u32le(l.idx), l.hash])));
  runKernel(`MERKLE_PRUNED Tree 1 full (${parsed.q1Unique.length}q, ${parsed.sib1.length} sibs)`, asm(
    parsed.rt1, 20, layer1, Buffer.concat(parsed.sib1), FN.MERKLE_PRUNED, 'INVOKE', 1,
  ));
  const s0a = shardPrunedMultiproof(19, parsed.t0Leaves.map((l) => [l.idx, l.hash]), parsed.sib0, parsed.q0Unique.slice(0, 12));
  const layer0a = Buffer.concat(parsed.t0Leaves.slice(0, 12).map((l) => Buffer.concat([u32le(l.idx), l.hash])));
  runKernel(`MERKLE_PRUNED Tree 0p0 (12q, ${s0a.subSibs.length} sibs)`, asm(
    parsed.rt0, 19, layer0a, Buffer.concat(s0a.subSibs), FN.MERKLE_PRUNED, 'INVOKE', 1,
  ));
}

// 4. Hoisted PAIRK FOLD_T0, EQ_POW10, Hoisted PAIRK FOLD_T1 + Kronecker-16 FINAL_EVAL
{
  const l0 = parsed.t0Leaves[0];
  runKernel('FOLD_T0_HOISTED (32 base -> 1 EF, PAIRK)', asm(
    encodeEF(parsed.alphas0[0]), FN.UNP_EF, 'INVOKE', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'ADD',
    ...[1, 2, 3, 4].flatMap((s) => [encodeEF(parsed.alphas0[s]), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE']),
    l0.raw.subarray(0, 256), makePow16Table(W24_INV), l0.idx, FN.POW_F, 'INVOKE',
    FN.FOLD_T0_HOISTED, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(l0.v), 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ));

  runKernel('EQ_POW10 (shift weight eq(pow10(z), r1))', asm(
    l0.z, Buffer.concat(parsed.r1Full.map(encodeEF)), FN.EQ_POW10, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(l0.w), 'EQUAL',
  ));

  const l1 = parsed.t1Leaves[0];
  const zp = (G1_8 * fPow(W20, l1.idx)) % P;
  runKernel('FOLD_T1_HOISTED + PACK_FP + FINAL_EVAL (1q)', asm(
    ...[0, 1, 2].flatMap((s) => [encodeEF(parsed.alphas1[s]), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE']),
    l1.raw.subarray(0, 192), makePow16Table(W23_INV), l1.idx, FN.POW_F, 'INVOKE', G1_INV, 'MUL', P, 'MOD',
    FN.FOLD_T1_HOISTED, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    parsed.finalPoly, FN.PACK_FP, 'INVOKE',
    zp, FN.FINAL_EVAL, 'INVOKE', FN.PK_EF, 'INVOKE', 'FROMALTSTACK', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ));
}

// 5. SQZ_Q_SORTED
{
  const seed = sha256(Buffer.from('test-sqz-q'));
  const raw = [];
  for (let b = 0; b < 3; b++) {
    const h = sha256(seed, Uint8Array.of(2, b));
    for (let j = 0; j < 8 && raw.length < 23; j++) {
      raw.push(new DataView(h.buffer, h.byteOffset + 4 * j, 4).getUint32(0, true) & ((1 << 19) - 1));
    }
  }
  const uniq = [...new Set(raw)].sort((a, b) => a - b);
  runKernel('SQZ_Q_SORTED (23 queries, sort+dedup)', asm(
    seed, 23, 1 << 19, FN.SQZ_Q_SORTED, 'INVOKE',
    Buffer.concat(uniq.map(u32le)), 'EQUALVERIFY',
    sha256(seed, Uint8Array.of(2, 2)), 'EQUAL',
  ));
}

console.log('\nALL CORE CASHVM KERNELS PASSED!');
