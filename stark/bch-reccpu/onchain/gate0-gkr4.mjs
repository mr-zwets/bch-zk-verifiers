// Gate 0a Go/No-Go Prototype & Adversarial Tamper Suite:
// Direct CashVM (BCH-2026) 4-ary GKR-LogUp Verifier for `BCH-RecCPU`
//
// Tests BOTH tree geometries:
//   - logLeaves = 14 (16,384 = 4^7 leaves, 4-ary root, 6,408 B proof)
//   - logLeaves = 15 (32,768 = 2 * 4^7 leaves, binary root, 7,344 B proof)
// Measures REAL patched libauth (`bchStdPatched` AND `bchConsPatched`) including:
//   - Full `blob1` (`buildCoreDefs()` + `buildRecCoreOpsDefs()`) load overhead from `IN 1`
//   - `blob_gkr4` size (`<= 950 B`) + SHA-256 verification + `OP_DEFINE`/`OP_INVOKE`
//   - Full 128 B `PubStmtBytes` binding `(P_pub, Q_pub)` + Layer-0 root check + zero-denom guard
//   - Both bare `IN 2` unlocking size AND realistic `IN 2` (`<= 9,950 B` total input size)
//   - 0 stack leaks (`DEPTH == 0` before pushing `1`, `stackLen == 1`)
//   - 10/10 adversarial tampers REJECTED for BOTH geometries!
import {asm, pushPrefix, pushes, hex} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {buildCoreDefs} from '../../recursive-rv32im/onchain/lib/kernels.mjs';
import {buildRecCoreOpsDefs} from '../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {evaluate, evaluateTx, verifyTx, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';
import {
  P, sha256, u64le, readEF, encodeEF, efAdd, efMul, efEq, efZero, efOne, buildEqTableJS,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  PUB_WORDS, PUB_STMT_BYTES, GFN,
  gkr4Geometry, gkr4DomainInit, makeBalancedGkr4Instance,
  proveGkr4JS, verifyGkr4JS, buildGkr4Blob,
} from './lib/gkr4_cashvm.mjs';

const LOAD_GKR4_ID = -2;
const REALISTIC_IN2_TARGET = 9950; // realistic IN 2 total unlocking size cap in BCH-RecCPU

function makeSamplePubStmt(seed = 0x1337n) {
  const chunks = [];
  for (let i = 0; i < PUB_WORDS; i++) {
    const w = ((seed * 0x9e3779b97f4a7c15n + BigInt(i) * 0x123456789abcdef1n) % P);
    chunks.push(u64le(w));
  }
  return Uint8Array.from(Buffer.concat(chunks));
}

function readAt(inIdx, byteOff, len) {
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE',
    ...(byteOff > 0 ? [byteOff, 'SPLIT', 'NIP'] : []),
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
}

function encLen(n) {
  return pushPrefix(n).length + n;
}

/**
 * Build a real 3-input BCH-2026 transaction verifying `GKR4_VERIFY` on `IN 2`:
 *   - Bare-P2S locking bytecode (<= 80 B <= 201 B) loads full `blob1` from `IN 1` via `SHA256` + `-1 DEFINE -1 INVOKE`
 *   - IN 0: `[stInit(32), pubStmt(128), expectedOutHash(32)]` (head commitment input)
 *   - IN 1: `[blob1]` (shared core library: `buildCoreDefs()` + `buildRecCoreOpsDefs()` + role dispatch)
 *   - IN 2: `[blob_gkr4, gkrProof]` (+ optional realistic companion shard `companionBytes` to model `IN 2 <= 9,950 B`)
 */
function buildGate0Tx({logLeaves, stInit, pubStmt, gkrProof, expectedOutHash, companionLen = 0}) {
  const coreDefs = buildCoreDefs();
  const recCoreDefs = buildRecCoreOpsDefs();
  const {blob: gkr4Blob, bytes: gkr4Bytes, defsMeta, geometry} = buildGkr4Blob({logLeaves});
  const hGkr4 = sha256(gkr4Blob);

  // Exact byte offsets inside IN 0: [stInit(32), pubStmt(128), expectedOutHash(32)]
  const offSt = 0;
  const offPub = encLen(32);
  const offExp = encLen(32) + encLen(PUB_STMT_BYTES);

  // Role IN 0: verify exact 3 items and clean exit
  const role0 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    '2DROP', 'DROP', 1,
  );
  // Role IN 1: verify exact 1 item (`blob1`) and clean exit
  const role1 = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'DROP', 1,
  );

  // Role IN 2: verify GKR4_VERIFY with full blob_gkr4 load + PubStmt binding + exact output hash check + 0 stack leaks!
  const hasCompanion = companionLen > 0;
  const expectedDepth = hasCompanion ? 3 : 2;
  const role2 = asm(
    'DEPTH', expectedDepth, 'NUMEQUALVERIFY',
    ...(hasCompanion ? ['DROP'] : []),                                    // drop realistic companion shard (e.g. WHIR/Merkle shard)
    // Stack: [blob_gkr4, gkrProof]
    'SWAP', 'DUP', 'SHA256', hGkr4, 'EQUALVERIFY',                        // pin blob_gkr4 hash
    LOAD_GKR4_ID, 'DEFINE', LOAD_GKR4_ID, 'INVOKE',                       // define all GFN.* functions
    // Read stInit (32 B) and pubStmt (128 B) from IN 0
    ...readAt(0, offSt, 32),
    ...readAt(0, offPub, PUB_STMT_BYTES),
    'ROT',                                                                // [stInit, pubStmt, gkrProof]
    GFN.GKR4_VERIFY, 'INVOKE',                                            // [stFinal, rLeaf, finalClaim, lamFinal]
    // Bind all 4 outputs via SHA256(stFinal || rLeaf || finalClaim || lamFinal) == expectedOutHash (from IN 0)
    'CAT', 'CAT', 'CAT', 'SHA256',
    ...readAt(0, offExp, 32), 'EQUALVERIFY',
    'DEPTH', 0, 'NUMEQUALVERIFY',                                         // strict 0 stack leaks!
    1,
  );

  // Role dispatch on INPUTINDEX
  const dispatch = asm(
    'INPUTINDEX', 'DUP', 0, 'NUMEQUAL', 'IF', 'DROP', {raw: role0}, 'ELSE',
      1, 'NUMEQUAL', 'IF', {raw: role1}, 'ELSE', {raw: role2}, 'ENDIF',
    'ENDIF',
  );

  const blob1 = Uint8Array.from([...coreDefs, ...recCoreDefs, ...dispatch]);
  const hBlob1 = sha256(blob1);
  const pBlob1 = pushPrefix(blob1.length);

  // Bare-P2S locking bytecode (identical pattern to production tx.mjs!)
  const locking = asm(
    'TXINPUTCOUNT', 3, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', 3, 'NUMEQUAL',
    'UNTIL', 'DROP',
    1, 'INPUTBYTECODE', pBlob1.length, 'SPLIT', 'SWAP', pBlob1, 'EQUALVERIFY',
    blob1.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', hBlob1, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );
  if (locking.length > 201) throw new Error(`locking ${locking.length} B > 201 B`);

  const in2Items = hasCompanion
    ? [gkr4Blob, gkrProof, new Uint8Array(companionLen)]
    : [gkr4Blob, gkrProof];

  const unl = [
    pushes([stInit, pubStmt, expectedOutHash]),
    pushes([blob1]),
    pushes(in2Items),
  ];

  const sourceOutputs = unl.map(() => ({lockingBytecode: locking, valueSatoshis: 100_000n}));
  const transaction = {
    version: 2,
    locktime: 0,
    inputs: unl.map((u, i) => ({
      outpointTransactionHash: new Uint8Array(32).fill(0x10 + i),
      outpointIndex: i,
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs: [{lockingBytecode: locking, valueSatoshis: 290_000n}],
  };

  return {
    tx: {sourceOutputs, transaction},
    lockingBytes: locking.length,
    blob1Bytes: blob1.length,
    gkr4Bytes,
    defsMeta,
    geometry,
    in2UnlockingBytes: unl[2].length,
  };
}

function computeOutHash(res) {
  return sha256(res.stFinal, res.rLeafBytes, res.finalClaimBytes, res.lamFinalBytes);
}

function flipBit(buf, byteOff, bit = 0) {
  const out = Uint8Array.from(buf);
  out[byteOff] ^= (1 << bit);
  return out;
}

function runSuiteForGeometry(logLeaves) {
  const geo = gkr4Geometry(logLeaves);
  console.log(`\n======================================================================`);
  console.log(`  Gate 0a: 4-ary GKR-LogUp — logLeaves=${logLeaves} (${geo.nLeaves} leaves, ${geo.rootIs4 ? '4-ary' : 'binary'} root)`);
  console.log(`  Proof: ${geo.proofBytes} B = Layer0(${geo.rootBytes} B) + ${geo.totalScRounds} SC(${geo.scBytes} B) + ${geo.nLayers} children(${geo.childBytes} B)`);
  console.log(`======================================================================`);

  const rt0 = sha256(Buffer.from(`bch-reccpu-rt0-${logLeaves}`));
  const stInit = gkr4DomainInit(logLeaves, rt0);
  const pubStmt = makeSamplePubStmt(BigInt(logLeaves) * 777n + 1n);

  const t0 = Date.now();
  const {pLeaves, qLeaves} = makeBalancedGkr4Instance(logLeaves, pubStmt, stInit);
  const proved = proveGkr4JS(logLeaves, pLeaves, qLeaves, pubStmt, stInit);
  const verified = verifyGkr4JS(logLeaves, proved.proofBytes, pubStmt, stInit);
  const dtMs = Date.now() - t0;

  // Bit-exact prover vs verifier & direct MLE check
  if (hex(proved.stFinal) !== hex(verified.stFinal)) throw new Error('stFinal mismatch!');
  if (hex(proved.rLeafBytes) !== hex(verified.rLeafBytes)) throw new Error('rLeaf mismatch!');
  if (hex(proved.finalClaimBytes) !== hex(verified.finalClaimBytes)) throw new Error('finalClaim mismatch!');
  if (hex(proved.lamFinalBytes) !== hex(verified.lamFinalBytes)) throw new Error('lamFinal mismatch!');

  // Direct MLE(pLeaves)(rLeaf) & MLE(qLeaves)(rLeaf) verification
  const eqLeaf = buildEqTableJS(verified.rLeaf);
  let pMle = efZero(), qMle = efZero();
  for (let i = 0; i < geo.nLeaves; i++) {
    pMle = efAdd(pMle, efMul(eqLeaf[i], pLeaves[i]));
    qMle = efAdd(qMle, efMul(eqLeaf[i], qLeaves[i]));
  }
  if (!efEq(verified.pLeaf, pMle)) throw new Error('pLeaf != MLE(pLeaves)(rLeaf)!');
  if (!efEq(verified.qLeaf, qMle)) throw new Error('qLeaf != MLE(qLeaves)(rLeaf)!');
  if (!efEq(verified.finalClaim, efAdd(pMle, efMul(verified.lamFinal, qMle)))) {
    throw new Error('finalClaim != pMle + lamFinal * qMle!');
  }
  console.log(`  JS Prover+Verifier+MLE check: PASS (${dtMs} ms, r_leaf[${logLeaves}] exact!)`);

  const expectedOutHash = computeOutHash(verified);

  // 1. Bare IN 2 (zero companion bytes)
  const bare = buildGate0Tx({
    logLeaves,
    stInit,
    pubStmt,
    gkrProof: proved.proofBytes,
    expectedOutHash,
    companionLen: 0,
  });

  // 2. Realistic IN 2 (carrying companion shard up to 9,950 B total unlocking size)
  const companionLen = Math.max(0, REALISTIC_IN2_TARGET - bare.in2UnlockingBytes - 3);
  const real = buildGate0Tx({
    logLeaves,
    stInit,
    pubStmt,
    gkrProof: proved.proofBytes,
    expectedOutHash,
    companionLen,
  });
  if (real.in2UnlockingBytes > REALISTIC_IN2_TARGET) {
    throw new Error(`real IN 2 ${real.in2UnlockingBytes} > ${REALISTIC_IN2_TARGET}`);
  }

  console.log(`  Locking script: ${bare.lockingBytes} B (<= 201 B) | blob1: ${bare.blob1Bytes} B | blob_gkr4: ${bare.gkr4Bytes} B (cap <= 950 B)`);
  console.log(`  blob_gkr4 breakdown: ${bare.defsMeta.map((d) => `${d.name}=${d.totalBytes}B`).join(', ')}`);

  // Evaluate on BOTH bchStdPatched and bchConsPatched!
  for (const [label, bundle] of [
    ['Bare IN 2 (no companion)', bare],
    [`Realistic IN 2 (${bundleLenLabel(real.in2UnlockingBytes)})`, real],
  ]) {
    for (const vmName of ['bchStdPatched', 'bchConsPatched']) {
      const txRes = evaluateTx(bundle.tx, vmName);
      const in2 = txRes[2];
      const vFull = verifyTx(vmName, bundle.tx);
      const allOk = txRes.every((r) => r.accepted && r.stackLen === 1) && vFull === true;
      console.log(
        `  [${label} | ${vmName}] ok=${allOk} unl=${in2.unlocking} B ` +
        `ops=${in2.opCost.toLocaleString()} / ${in2.budget.toLocaleString()} (${in2.opPct}%) ` +
        `[instr=${in2.instr.toLocaleString()} arith=${in2.arith.toLocaleString()} push=${in2.pushed.toLocaleString()}] ` +
        `hash=${in2.iters}/${in2.hashBudget} (${in2.hashPct}%) stack=${in2.stackLen}`,
      );
      if (!allOk) {
        console.error('  FAILURE DETAILS:', {vFull, in2});
        throw new Error(`Honest verification FAILED on ${label} / ${vmName}!`);
      }
    }
  }

  // Check strict Pass Criteria!
  const realStdIn2 = evaluateTx(real.tx, 'bchStdPatched')[2];
  const bareStdIn2 = evaluateTx(bare.tx, 'bchStdPatched')[2];
  const maxOps = logLeaves === 14 ? 6_200_000 : 6_800_000;
  const maxOpPct = logLeaves === 14 ? 80.0 : 88.0;
  if (bare.gkr4Bytes > 950) throw new Error(`FAIL: blob_gkr4 ${bare.gkr4Bytes} B > 950 B`);
  if (realStdIn2.opCost > maxOps) throw new Error(`FAIL: opCost ${realStdIn2.opCost} > ${maxOps}`);
  if (realStdIn2.opPct >= maxOpPct) throw new Error(`FAIL: opPct ${realStdIn2.opPct}% >= ${maxOpPct}%`);
  if (realStdIn2.hashPct >= 20.0) throw new Error(`FAIL: hashPct ${realStdIn2.hashPct}% >= 20%`);
  if (realStdIn2.stackLen !== 1) throw new Error(`FAIL: stackLen ${realStdIn2.stackLen} != 1`);

  // =========================================================================
  // 10/10 Adversarial Tamper Suite (tested on bchStdPatched AND verifyGkr4JS!)
  // =========================================================================
  // Locate layer 3 round 0 SC offset and layer 2 child offset
  const layer1ScBytes = geo.layerVars[0] * 120;
  const layer2ScBytes = geo.layerVars[1] * 120;
  const layer2ChildOff = geo.rootBytes + layer1ScBytes + 192 + layer2ScBytes;
  const layer3ScOff = layer2ChildOff + 192;

  // Build genuine zero-denominator 0/0 forged proof (p_leaves[123] = 0, q_leaves[123] = 0 => p_root = 0, q_root = 0!)
  const pZero = pLeaves.slice();
  const qZero = qLeaves.slice();
  pZero[123] = efZero();
  qZero[123] = efZero();
  const forgedZeroDen = proveGkr4JS(logLeaves, pZero, qZero, pubStmt, stInit, {forceInvDen0: efOne()});

  // Build genuine non-zero root sum proof (p_leaves[16] += 1 => root sum != 0, valid inv_den0!)
  const pBadSum = pLeaves.slice();
  pBadSum[16] = efAdd(pBadSum[16], efOne());
  const forgedBadSum = proveGkr4JS(logLeaves, pBadSum, qLeaves, pubStmt, stInit);

  // Build non-canonical >= P limb proof (set first limb of SC round 0 c0 to P = 0xffffffff00000001!)
  const nonCanonProof = Uint8Array.from(proved.proofBytes);
  nonCanonProof.set(u64le(P), geo.rootBytes);

  const tampers = [
    {
      name: '1. Layer-0 root sum != 0',
      pub: pubStmt,
      proof: forgedBadSum.proofBytes,
      expHash: computeOutHash(forgedBadSum),
    },
    {
      name: '2. Zero-denom q=0 (0/0 forgery)',
      pub: pubStmt,
      proof: forgedZeroDen.proofBytes,
      expHash: computeOutHash(forgedZeroDen),
    },
    {
      name: '3. inv_den0 bit flip',
      pub: pubStmt,
      proof: flipBit(proved.proofBytes, geo.rootChildBytes + 3, 2),
      expHash: expectedOutHash,
    },
    {
      name: '4. PubStmtBytes bit flip',
      pub: flipBit(pubStmt, 40, 1),
      proof: proved.proofBytes,
      expHash: expectedOutHash,
    },
    {
      name: '5. Deg-5 SC coeff bit flip',
      pub: pubStmt,
      proof: flipBit(proved.proofBytes, layer3ScOff + 24, 0),
      expHash: expectedOutHash,
    },
    {
      name: '6. Child p_j/q_j bit flip',
      pub: pubStmt,
      proof: flipBit(proved.proofBytes, layer2ChildOff + 48, 4),
      expHash: expectedOutHash,
    },
    {
      name: '7. r_leaf / final_claim mismatch',
      pub: pubStmt,
      proof: proved.proofBytes,
      expHash: flipBit(expectedOutHash, 0, 0),
    },
    {
      name: '8. Non-canonical >= P limb',
      pub: pubStmt,
      proof: nonCanonProof,
      expHash: expectedOutHash,
    },
    {
      name: '9. Truncated proof (-1 B)',
      pub: pubStmt,
      proof: proved.proofBytes.subarray(0, proved.proofBytes.length - 1),
      expHash: expectedOutHash,
    },
    {
      name: '10. Trailing garbage byte (+1 B)',
      pub: pubStmt,
      proof: Uint8Array.from([...proved.proofBytes, 0x00]),
      expHash: expectedOutHash,
    },
  ];

  let rejected = 0;
  for (const t of tampers) {
    // Check JS verifier rejects (for #7, JS verify passes but output hash disagrees!)
    let jsRejected = false;
    try {
      const rJs = verifyGkr4JS(logLeaves, t.proof, t.pub, stInit);
      if (hex(computeOutHash(rJs)) !== hex(t.expHash)) jsRejected = true;
    } catch {
      jsRejected = true;
    }

    const tBundle = buildGate0Tx({
      logLeaves,
      stInit,
      pubStmt: t.pub,
      gkrProof: t.proof,
      expectedOutHash: t.expHash,
      companionLen,
    });
    const in2Std = evaluateTx(tBundle.tx, 'bchStdPatched')[2];
    const in2Cons = evaluateTx(tBundle.tx, 'bchConsPatched')[2];
    const vmRejected = !in2Std.accepted && !in2Cons.accepted;
    if (!jsRejected || !vmRejected) {
      throw new Error(`TAMPER NOT REJECTED (${t.name}): jsRejected=${jsRejected}, vmRejected=${vmRejected}`);
    }
    rejected++;
    console.log(`  [TAMPER PASS] ${t.name.padEnd(34)} -> REJECTED (${in2Std.error ?? 'eval=false'})`);
  }
  console.log(`  Adversarial Tampers: ${rejected}/${tampers.length} REJECTED (both bchStdPatched & bchConsPatched)`);

  return {
    logLeaves,
    proofBytes: geo.proofBytes,
    blob1Bytes: bare.blob1Bytes,
    blobGkr4Bytes: bare.gkr4Bytes,
    bareIn2Bytes: bareStdIn2.unlocking,
    bareOpCost: bareStdIn2.opCost,
    bareOpPct: bareStdIn2.opPct,
    realIn2Bytes: realStdIn2.unlocking,
    realOpCost: realStdIn2.opCost,
    realOpPct: realStdIn2.opPct,
    realHashIters: realStdIn2.iters,
    realHashBudget: realStdIn2.hashBudget,
    realHashPct: realStdIn2.hashPct,
    tampersRejected: rejected,
    tampersTotal: tampers.length,
  };
}

function bundleLenLabel(n) {
  return `${n} B <= ${REALISTIC_IN2_TARGET} B`;
}

// =========================================================================
// Main Entrypoint
// =========================================================================
if (!hasPatchedLibauth) {
  throw new Error('Patched libauth not found! Expected zk-verifier-bench/node_modules/@bitauth/libauth');
}
console.log(`Patched @bitauth/libauth loaded: ${hasPatchedLibauth} (bchStdPatched + bchConsPatched)`);

const r14 = runSuiteForGeometry(14);
const r15 = runSuiteForGeometry(15);

console.log('\n========================= GATE 0a SUMMARY =========================');
for (const r of [r14, r15]) {
  console.log(
    `logLeaves=${r.logLeaves} | proof=${r.proofBytes} B | blob_gkr4=${r.blobGkr4Bytes} B | blob1=${r.blob1Bytes} B | ` +
    `bare(${r.bareIn2Bytes} B)=${r.bareOpCost.toLocaleString()} ops (${r.bareOpPct}%) | ` +
    `IN2(${r.realIn2Bytes} B)=${r.realOpCost.toLocaleString()} ops (${r.realOpPct}%) | ` +
    `hash=${r.realHashIters}/${r.realHashBudget} (${r.realHashPct}%) | ` +
    `tampers=${r.tampersRejected}/${r.tampersTotal}`,
  );
}
console.log('ALL GATE 0a GO/NO-GO CRITERIA PASSED!');
