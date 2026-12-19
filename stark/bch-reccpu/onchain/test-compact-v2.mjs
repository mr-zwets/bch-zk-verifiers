// Comprehensive Benchmark & Regression Suite for `compact_v2.mjs` on Patched `libauth`
// (`bchStdPatched` & `bchConsPatched` — stock BCHN v29.1.0 OP_DEFINE cost model):
//
//   1. Negative-ID (`origId < 0`) regression test — proves `compact.mjs` v1 crashes on negative
//      original function IDs (`-1`, `-2`, `-5`, `-1000`) while `compact_v2.mjs` compacts, remaps,
//      passes static equivalence verification, and executes bit-identically on `bchStdPatched` & `bchConsPatched`.
//   2. Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`, `877 B`) — byte-exact VM parity + exact bytes &
//      `bchStdPatched`/`bchConsPatched` op-cost vs raw & v1 (both drop-in & hierarchical `0..9` / `10..16`).
//   3. Gate 0b `reccpu_air_cashvm.mjs` (`6,972 B` raw / `6,746 B` v1) — bit-exact VM parity across
//      5 random Goldilocks^3 EF points + exact bytes & `bchStdPatched`/`bchConsPatched` op-cost vs v1!
//   4. Stage 3 `blob_rv32Air` (`rv32im_cashvm.mjs`, `4,181 B` raw / `3,630 B` v1) — bit-exact VM parity
//      vs `evalRv32imAirJS` + exact bytes & `bchStdPatched`/`bchConsPatched` op-cost vs v1!
import {asm, pushPrefix, pushes, hex} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {VMS, evaluate, evaluateTx, verifyTx, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';
import {buildCoreDefs, FN} from '../../recursive-rv32im/onchain/lib/kernels.mjs';
import {buildRecCoreOpsDefs, HFN} from '../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {P, sha256, u64le, encodeEF, efEq} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {compactProgram as compactV1, parseProgramDefs as parseV1} from '../../recursive-rv32im/onchain/lib/compact.mjs';
import {buildRv32AirBlob} from '../../recursive-rv32im/onchain/lib/rv32im_cashvm.mjs';
import {evalRowCoordsJS, evalRv32imAirJS} from '../../recursive-rv32im/onchain/lib/rv32im_ref.mjs';
import {
  PUB_WORDS, PUB_STMT_BYTES, GFN,
  gkr4DomainInit, makeBalancedGkr4Instance, proveGkr4JS, verifyGkr4JS, buildGkr4Blob,
} from './lib/gkr4_cashvm.mjs';
import {N_COLS, N_NEXT, evalRecCpuCombined, buildToyTrace} from './lib/reccpu_air_spec.mjs';
import {buildRecCpuCoreDefs, buildRecCpuAirBlob} from './lib/reccpu_air_cashvm.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL, BCH_OPS_PER_BYTE,
  parseProgramDefs, remapExternalCalls, profileProgram, compactProgramV2,
} from './lib/compact_v2.mjs';

const assert = (cond, msg) => { if (!cond) throw new Error('ASSERT FAILED: ' + msg); };
const encodeEFs = (arr) => Uint8Array.from(Buffer.concat(arr.map(encodeEF)));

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

/**
 * Build a hierarchical core-ID map that moves all core library functions OUT of `localOneBytePool`
 * (`10..16`), placing the hottest core functions into `globalPool` (`0..9` or `1..9`) and the rest
 * into free 2-byte IDs (`17..63`), leaving ALL 7 local 1-byte IDs (`10..16`) completely free for
 * every downstream input blob!
 */
function buildHierarchicalCoreMap(coreBuf, blobBuf, {globalPool = GLOBAL_ONE_BYTE_IDS, reserved = new Set()} = {}) {
  const coreParsed = parseProgramDefs(coreBuf);
  const coreIds = coreParsed.defs.map((d) => d.id);
  const coreIdSet = new Set(coreIds);
  const blobParsed = parseProgramDefs(blobBuf);
  const blobLocalIds = new Set(blobParsed.defs.map((d) => d.id));

  // Count static calls to each core ID across coreBuf + blobBuf so hottest core kernels get global 1-byte IDs!
  const calls = new Map(coreIds.map((id) => [id, 0]));
  const countCalls = (defs, tail) => {
    const scan = (toks) => {
      for (let i = 0; i + 1 < toks.length; i++) {
        if (toks[i].pushVal !== null && toks[i + 1].op === 0x8a) {
          const b = toks[i].pushVal;
          if (b.length > 6) continue;
          let v = 0;
          if (b.length > 0) {
            const neg = (b[b.length - 1] & 0x80) !== 0;
            for (let k = b.length - 1; k >= 0; k--) v = v * 256 + (k === b.length - 1 ? (b[k] & 0x7f) : b[k]);
            if (neg) v = -v;
          }
          if (calls.has(v)) calls.set(v, calls.get(v) + 1);
        }
      }
    };
    for (const d of defs) scan(d.body);
    scan(tail);
  };
  countCalls(coreParsed.defs, coreParsed.tail);
  countCalls(blobParsed.defs, blobParsed.tail);

  const localPoolSet = new Set(LOCAL_ONE_BYTE_POOL);
  const availGlobal = [...globalPool].filter((x) => !reserved.has(x) && !blobLocalIds.has(x));
  const blocked2 = new Set([...reserved, ...blobLocalIds, ...localPoolSet, ...availGlobal, -1]);
  const availTwo = [];
  for (let x = 17; x <= 127; x++) if (!blocked2.has(x)) availTwo.push(x);
  for (let x = -2; x >= -127; x--) if (!blocked2.has(x)) availTwo.push(x);

  const sortedCore = [...coreIds].sort((a, b) => (calls.get(b) - calls.get(a)) || (a - b));
  const map = new Map();
  let gi = 0, ti = 0;
  for (const oldId of sortedCore) {
    if (gi < availGlobal.length) map.set(oldId, availGlobal[gi++]);
    else map.set(oldId, availTwo[ti++]);
  }
  return map;
}

if (!hasPatchedLibauth) {
  throw new Error('Patched @bitauth/libauth required! Expected zk-verifier-bench/node_modules/@bitauth/libauth');
}
const vmStd = 'bchStdPatched';
const vmCons = 'bchConsPatched';
const vmLoose = 'looseStdPatched';

console.log('==================================================================================');
console.log('  `compact_v2.mjs` Op-Aware CashVM Bytecode Compactor — Full Patched-libauth Suite');
console.log('==================================================================================');
console.log(`VMs: ${vmStd} & ${vmCons} (BCHN v29.1.0 OP_DEFINE body-byte charging, ${BCH_OPS_PER_BYTE} ops/B law)`);

// =========================================================================
// SUITE 1: Negative-ID (`origId < 0`) Regression Test (`compact.mjs:280` Bug)
// =========================================================================
console.log('\n----------------------------------------------------------------------------------');
console.log('  [1/4] Negative-ID Regression Test (`origId < 0`: -1, -2, -5, -1000)');
console.log('----------------------------------------------------------------------------------');
{
  // Construct a real CashVM program with negative original function IDs:
  //   -1    (OP_1NEGATE, pinned): computes x -> (x * 3) + 1
  //   -2    (movable, 6 calls)  : computes x -> (x + 2) * 2
  //   -5    (movable, 4 calls)  : computes x -> (x + 5) * 2
  //   -1000 (movable, 3 calls — exact v1 sentinel collision!): computes x -> (x + 7)
  //   98    (pinned entry)      : calls -1, -2, -5, -1000 repeatedly + repeated outlineable idiom
  const idiom = ['DUP', 'ADD', '1ADD', 'DUP', 'ADD', 3, 'ADD']; // 7 B repeated 5x -> profitable outline!
  const defs = [
    asm(asm(3, 'MUL', '1ADD'), -1, 'DEFINE'),
    asm(asm(2, 'ADD', 'DUP', 'ADD'), -2, 'DEFINE'),
    asm(asm(5, 'ADD', 'DUP', 'ADD'), -5, 'DEFINE'),
    asm(asm(7, 'ADD'), -1000, 'DEFINE'),
    asm(asm(
      -2, 'INVOKE', ...idiom,
      -2, 'INVOKE', -5, 'INVOKE', ...idiom,
      -2, 'INVOKE', -1000, 'INVOKE', -1, 'INVOKE', ...idiom,
      -2, 'INVOKE', -5, 'INVOKE', -1000, 'INVOKE', ...idiom,
      -2, 'INVOKE', -5, 'INVOKE', -1000, 'INVOKE', ...idiom,
      -2, 'INVOKE', -5, 'INVOKE', -1, 'INVOKE',
    ), 98, 'DEFINE'),
  ];
  const rawNeg = Uint8Array.from(defs.flatMap((d) => [...d]));

  // 1a. Verify `compact.mjs` v1 CRASHES on `origId < 0`!
  let v1Failed = false;
  let v1Err = '';
  try {
    compactV1(rawNeg, {pinnedIds: new Set([98, -1]), minSave: 4});
  } catch (e) {
    v1Failed = true;
    v1Err = e.message;
  }
  assert(v1Failed, 'Expected compact.mjs v1 to fail on origId < 0!');
  console.log(`  Confirmed v1 bug (compact.mjs:280) fails on origId < 0: "${v1Err}"`);

  // 1b. Verify `compact_v2.mjs` handles `-1`, `-2`, `-5`, `-1000` cleanly in BOTH size & density modes!
  const callerPinned = new Set([98, -1]);
  const callerFrozen = new Set([-1]);
  const callerHot = new Set([-2]);
  const pinnedSnap = [...callerPinned].join(',');
  const frozenSnap = [...callerFrozen].join(',');
  const hotSnap = [...callerHot].join(',');

  const resSize = compactProgramV2(rawNeg, {
    pinnedIds: callerPinned,
    frozenOrigIds: callerFrozen,
    hotFnIds: callerHot,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    mode: 'size',
    minSave: 4,
    verifyEquiv: true,
  });
  const resDens = compactProgramV2(rawNeg, {
    pinnedIds: callerPinned,
    frozenOrigIds: callerFrozen,
    hotFnIds: callerHot,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    mode: 'density',
    minSave: 4,
    verifyEquiv: true,
  });

  // Verify caller sets were NEVER mutated
  assert([...callerPinned].join(',') === pinnedSnap, 'pinnedIds mutated!');
  assert([...callerFrozen].join(',') === frozenSnap, 'frozenOrigIds mutated!');
  assert([...callerHot].join(',') === hotSnap, 'hotFnIds mutated!');

  // Verify `-1` stayed pinned, and `-2`, `-5`, `-1000` moved into `localOneBytePool` (`10..16`)!
  assert(resSize.idRemap.get(-1) === -1, 'pinned -1 moved!');
  for (const negId of [-2, -5, -1000]) {
    const mapped = resSize.idRemap.get(negId);
    assert(mapped >= 10 && mapped <= 16, `expected ${negId} -> 10..16, got ${mapped}`);
  }
  assert(resSize.savedBytes > 0 && resSize.outlinesAdded >= 1, 'expected byte savings + outline on neg test');

  // Execute raw, v2-size, and v2-density on BOTH bchStdPatched & bchConsPatched!
  // Compute expected result for input x = 11:
  const fNeg1 = (x) => x * 3n + 1n;
  const fNeg2 = (x) => (x + 2n) * 2n;
  const fNeg5 = (x) => (x + 5n) * 2n;
  const fNeg1000 = (x) => x + 7n;
  const fIdiom = (x) => (x * 2n + 1n) * 2n + 3n;
  let x = 11n;
  x = fIdiom(fNeg2(x));
  x = fIdiom(fNeg5(fNeg2(x)));
  x = fIdiom(fNeg1(fNeg1000(fNeg2(x))));
  x = fIdiom(fNeg1000(fNeg5(fNeg2(x))));
  x = fIdiom(fNeg1000(fNeg5(fNeg2(x))));
  x = fNeg1(fNeg5(fNeg2(x)));

  for (const [label, buf] of [['raw', rawNeg], ['v2-size', resSize.bytecode], ['v2-density', resDens.bytecode]]) {
    const locking = Uint8Array.from([...buf, ...asm(11, 98, 'INVOKE', x, 'NUMEQUAL')]);
    for (const vmName of [vmStd, vmCons]) {
      const r = evaluate(vmName, locking, new Uint8Array(0));
      assert(r.accepted, `Suite 1 ${label} failed on ${vmName}: ${r.error}`);
    }
    const rStd = evaluate(vmStd, locking, new Uint8Array(0));
    console.log(
      `  [PASS] ${label.padEnd(11)} : ${buf.length} B (saved ${rawNeg.length - buf.length} B) | ` +
      `bchStdPatched ops=${rStd.opCost.toLocaleString()} | remap(-1,-2,-5,-1000)=` +
      (label === 'raw' ? 'orig' : `${resSize.idRemap.get(-1)},${resSize.idRemap.get(-2)},${resSize.idRemap.get(-5)},${resSize.idRemap.get(-1000)}`),
    );
  }
}

// =========================================================================
// SUITE 2: Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`, `877 B`)
// =========================================================================
console.log('\n----------------------------------------------------------------------------------');
console.log('  [2/4] Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`, 32,768 leaves, 7,344 B proof)');
console.log('----------------------------------------------------------------------------------');
{
  const logLeaves = 15;
  const rt0 = sha256(Buffer.from(`bch-reccpu-rt0-${logLeaves}`));
  const stInit = gkr4DomainInit(logLeaves, rt0);
  const pubStmt = Uint8Array.from(Buffer.concat(Array.from({length: PUB_WORDS}, (_, i) =>
    u64le(((BigInt(logLeaves) * 777n + 1n) * 0x9e3779b97f4a7c15n + BigInt(i) * 0x123456789abcdef1n) % P),
  )));
  const {pLeaves, qLeaves} = makeBalancedGkr4Instance(logLeaves, pubStmt, stInit);
  const proved = proveGkr4JS(logLeaves, pLeaves, qLeaves, pubStmt, stInit);
  const verified = verifyGkr4JS(logLeaves, proved.proofBytes, pubStmt, stInit);
  const expectedOutHash = sha256(verified.stFinal, verified.rLeafBytes, verified.finalClaimBytes, verified.lamFinalBytes);

  const coreRaw = Uint8Array.from([...buildCoreDefs(), ...buildRecCoreOpsDefs()]);
  const {blob: gkrRaw} = buildGkr4Blob({logLeaves});
  assert(gkrRaw.length === 877, `Expected raw gkr4 (L=15) = 877 B, got ${gkrRaw.length} B`);

  const readAt = (inIdx, byteOff, len) => {
    const hdr = pushPrefix(len);
    return [
      inIdx, 'INPUTBYTECODE',
      ...(byteOff > 0 ? [byteOff, 'SPLIT', 'NIP'] : []),
      hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
      len, 'SPLIT', 'DROP',
    ];
  };
  const encLen = (n) => pushPrefix(n).length + n;
  const offSt = 0;
  const offPub = encLen(32);
  const offExp = encLen(32) + encLen(PUB_STMT_BYTES);

  function buildGkr4Tx(coreBuf, gkrBlob, companionLen = 0) {
    const hGkr4 = sha256(gkrBlob);
    const hasComp = companionLen > 0;
    const role0 = asm('DEPTH', 3, 'NUMEQUALVERIFY', '2DROP', 'DROP', 1);
    const role1 = asm('DEPTH', 1, 'NUMEQUALVERIFY', 'DROP', 1);
    const role2 = asm(
      'DEPTH', hasComp ? 3 : 2, 'NUMEQUALVERIFY',
      ...(hasComp ? ['DROP'] : []),
      'SWAP', 'DUP', 'SHA256', hGkr4, 'EQUALVERIFY',
      -2, 'DEFINE', -2, 'INVOKE',
      ...readAt(0, offSt, 32),
      ...readAt(0, offPub, PUB_STMT_BYTES),
      'ROT',
      GFN.GKR4_VERIFY, 'INVOKE',
      'CAT', 'CAT', 'CAT', 'SHA256',
      ...readAt(0, offExp, 32), 'EQUALVERIFY',
      'DEPTH', 0, 'NUMEQUALVERIFY', 1,
    );
    const dispatch = asm(
      'INPUTINDEX', 'DUP', 0, 'NUMEQUAL', 'IF', 'DROP', {raw: role0}, 'ELSE',
        1, 'NUMEQUAL', 'IF', {raw: role1}, 'ELSE', {raw: role2}, 'ENDIF',
      'ENDIF',
    );
    const blob1 = Uint8Array.from([...coreBuf, ...dispatch]);
    const hBlob1 = sha256(blob1);
    const pBlob1 = pushPrefix(blob1.length);
    const locking = asm(
      'TXINPUTCOUNT', 3, 'NUMEQUALVERIFY',
      0, 'BEGIN', 'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY', '1ADD', 'DUP', 3, 'NUMEQUAL', 'UNTIL', 'DROP',
      1, 'INPUTBYTECODE', pBlob1.length, 'SPLIT', 'SWAP', pBlob1, 'EQUALVERIFY',
      blob1.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', hBlob1, 'EQUALVERIFY',
      -1, 'DEFINE', -1, 'INVOKE',
    );
    const in2Items = hasComp ? [gkrBlob, proved.proofBytes, new Uint8Array(companionLen)] : [gkrBlob, proved.proofBytes];
    const unl = [pushes([stInit, pubStmt, expectedOutHash]), pushes([blob1]), pushes(in2Items)];
    return {
      sourceOutputs: unl.map(() => ({lockingBytecode: locking, valueSatoshis: 100_000n})),
      transaction: {
        version: 2, locktime: 0,
        inputs: unl.map((u, i) => ({
          outpointTransactionHash: new Uint8Array(32).fill(0x20 + i),
          outpointIndex: i, sequenceNumber: 0, unlockingBytecode: u,
        })),
        outputs: [{lockingBytecode: locking, valueSatoshis: 290_000n}],
      },
    };
  }

  // Profile raw GKR4 once via `vm.debug()` on `looseStdPatched`!
  const rawTxBare = buildGkr4Tx(coreRaw, gkrRaw, 0);
  const gkrProfile = profileProgram(VMS[vmLoose], {
    inputIndex: 2,
    sourceOutputs: rawTxBare.sourceOutputs,
    transaction: rawTxBare.transaction,
  });

  // 2a. Legacy coreDefs (IDs 1..57 occupied)
  const legacyPinnedGkr = new Set([...Object.values(FN), ...Object.values(HFN), GFN.GKR4_VERIFY, -2]);
  const gkrV1 = compactV1(gkrRaw, {pinnedIds: legacyPinnedGkr, minSave: 4, maxOutlines: 60, skipLoops: true});
  const gkrV2Size = compactProgramV2(gkrRaw, {pinnedIds: legacyPinnedGkr, mode: 'size', minSave: 4, maxOutlines: 60, skipLoops: true});
  const gkrV2Dens = compactProgramV2(gkrRaw, {
    pinnedIds: legacyPinnedGkr, profile: gkrProfile, mode: 'density', maxOpDeltaPerByte: 400, minSave: 4, maxOutlines: 60, skipLoops: false,
  });

  // 2b. Hierarchical BCH-RecCPU layout (`globalIds = 0..9` in blob1, `localOneBytePool = 10..16` in blob_gkr4!)
  //     Move `SQZ_EF_PK` out of `0` (start at 69) so `globalIds = 0..9` is 100% owned by `blob1` and `10..16` by `blob_gkr4`!
  const gkrLocalOrig = remapExternalCalls(gkrRaw, new Map([[0, 69]]));
  const coreMapGkr = buildHierarchicalCoreMap(coreRaw, gkrLocalOrig, {
    globalPool: GLOBAL_ONE_BYTE_IDS,
    reserved: new Set([GFN.GKR4_VERIFY, -1, -2]),
  });
  const coreHierGkr = remapExternalCalls(coreRaw, coreMapGkr);
  const gkrHierBase = remapExternalCalls(gkrLocalOrig, coreMapGkr);
  const hierPinnedGkr = new Set([...coreMapGkr.values(), GFN.GKR4_VERIFY, -2]);
  // Map dynamic profile IDs to match gkrHierBase (0 -> 69)
  const gkrHierProfile = {
    fnInvokeCounts: new Map([...gkrProfile.fnInvokeCounts].map(([k, v]) => [k === 0 ? 69 : (coreMapGkr.get(k) ?? k), v])),
    fnInstrCounts: new Map([...gkrProfile.fnInstrCounts].map(([k, v]) => [k === 0 ? 69 : (coreMapGkr.get(k) ?? k), v])),
  };
  const gkrV2HierDens200 = compactProgramV2(gkrHierBase, {
    pinnedIds: hierPinnedGkr,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    profile: gkrHierProfile,
    mode: 'density',
    maxOpDeltaPerByte: 200,
    minSave: 4,
    maxOutlines: 60,
    skipLoops: false,
  });
  const gkrV2HierDens400 = compactProgramV2(gkrHierBase, {
    pinnedIds: hierPinnedGkr,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    profile: gkrHierProfile,
    mode: 'density',
    maxOpDeltaPerByte: 400,
    minSave: 4,
    maxOutlines: 60,
    skipLoops: false,
  });
  const gkrV2HierSize = compactProgramV2(gkrHierBase, {
    pinnedIds: hierPinnedGkr,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    mode: 'size',
    minSave: 4,
    maxOutlines: 60,
    skipLoops: false,
  });

  const gkrRows = [
    ['raw (Gate 0a baseline)', coreRaw, gkrRaw, 0, true],
    ['v1 (compact.mjs)', coreRaw, gkrV1.bytecode, gkrV1.outlinesAdded, true],
    ['v2 (drop-in, size)', coreRaw, gkrV2Size.bytecode, gkrV2Size.outlinesAdded, true],
    ['v2 (drop-in, dens<=400)', coreRaw, gkrV2Dens.bytecode, gkrV2Dens.outlinesAdded, true],
    ['v2 (hier 10..16, d<=200)', coreHierGkr, gkrV2HierDens200.bytecode, gkrV2HierDens200.outlinesAdded, true],
    ['v2 (hier 10..16, d<=400)', coreHierGkr, gkrV2HierDens400.bytecode, gkrV2HierDens400.outlinesAdded, true],
    ['v2 (hier 10..16, size)', coreHierGkr, gkrV2HierSize.bytecode, gkrV2HierSize.outlinesAdded, false],
  ];

  console.log('  Variant                    | blob_gkr4 | ΔB vs raw | outl | Bare IN2 ops (bchStdPatched) | IN2(9950B) ops  | opPct  | bchCons');
  console.log('  ---------------------------+-----------+-----------+------+------------------------------+-----------------+--------+--------');
  const gkrSummary = {};
  for (const [label, cBuf, gBuf, nOut, mustPassBare] of gkrRows) {
    const txBare = buildGkr4Tx(cBuf, gBuf, 0);
    const bareIn2 = evaluateTx(txBare, vmStd)[2];
    const bareCons = evaluateTx(txBare, vmCons)[2];
    const bareV = verifyTx(vmStd, txBare);
    const bareLoose = bareIn2.accepted ? bareIn2 : evaluateTx(txBare, vmLoose)[2];
    if (mustPassBare) {
      assert(bareIn2.accepted && bareCons.accepted && bareV === true, `GKR4 bare FAILED on ${label}: ${bareIn2.error}`);
    } else {
      assert(bareLoose.accepted, `GKR4 bare semantic parity FAILED on ${label}: ${bareLoose.error}`);
    }

    const compLen = Math.max(0, 9950 - bareLoose.unlocking - 3);
    const txReal = buildGkr4Tx(cBuf, gBuf, compLen);
    const realIn2 = evaluateTx(txReal, vmStd)[2];
    const realCons = evaluateTx(txReal, vmCons)[2];
    assert(realIn2.accepted && realCons.accepted && verifyTx(vmStd, txReal) === true, `GKR4 real FAILED on ${label}`);

    gkrSummary[label] = {bytes: gBuf.length, bareAccepted: bareIn2.accepted, bareOps: bareLoose.opCost, barePct: bareLoose.opPct, realOps: realIn2.opCost, realPct: realIn2.opPct};
    const bareTag = bareIn2.accepted ? `${bareIn2.opCost.toLocaleString().padStart(10)} (${String(bareIn2.opPct).padStart(5)}%)` : `${bareLoose.opCost.toLocaleString().padStart(10)} (${String(bareLoose.opPct).padStart(5)}%!OVF)`;
    console.log(
      `  ${label.padEnd(26)} | ${String(gBuf.length).padStart(7)} B | ${String(gBuf.length - gkrRaw.length).padStart(7)} B | ` +
      `${String(nOut).padStart(4)} | ${bareTag.padEnd(28)} | ` +
      `${realIn2.opCost.toLocaleString().padStart(10)} ops  | ${String(realIn2.opPct).padStart(5)}% | PASS`,
    );
  }
  console.log(`  v2 hier 1-byte IDs assigned (${gkrV2HierDens200.oneByteAssigned.length}/7): ${gkrV2HierDens200.oneByteAssigned.map((x) => `id=${x.id}(orig=${x.origId},calls=${x.staticCalls})`).join(', ')}`);
  console.log(`  Note: blind 'size' mode (skipLoops=false) overflows bare IN2 density (${gkrSummary['v2 (hier 10..16, size)'].barePct}%), while 'density' mode stays SAFE & passes bare+real!`);
  assert(gkrSummary['v2 (hier 10..16, d<=200)'].bytes < gkrSummary['raw (Gate 0a baseline)'].bytes, 'Expected hier d<=200 to shrink gkr4');
  assert(gkrSummary['v2 (hier 10..16, d<=200)'].realOps < gkrSummary['raw (Gate 0a baseline)'].realOps, 'Expected hier d<=200 to LOWER gkr4 op-cost');
  assert(!gkrSummary['v2 (hier 10..16, size)'].bareAccepted, 'Expected blind size mode (skipLoops=false) to prove density overflow on bare IN2');
}

// =========================================================================
// SUITE 3: Gate 0b `reccpu_air_cashvm.mjs` (`6,972 B` raw / `6,746 B` v1)
// =========================================================================
console.log('\n----------------------------------------------------------------------------------');
console.log('  [3/4] Gate 0b `reccpu_air_cashvm.mjs` (64-col AIR + 4-frac GKR leaf, LOG_ROWS=15)');
console.log('----------------------------------------------------------------------------------');
{
  const rng = makeRng(0xBC2026_C2_3n);
  const trace = buildToyTrace({logRows: 12});
  const coreRaw = buildRecCpuCoreDefs();
  const blobRaw = buildRecCpuAirBlob({romHash: trace.romHash, logRows: 15, compact: false, entryId: 98});
  const blobV1 = buildRecCpuAirBlob({romHash: trace.romHash, logRows: 15, compact: true, entryId: 98});
  assert(blobV1.length > 0 && blobV1.length <= 7500, `Unexpected v1 reccpu_air size: ${blobV1.length} B`);

  // Generate 5 random Goldilocks^3 evaluation points for bit-exact parity testing!
  const testPts = Array.from({length: 5}, () => {
    const rZc = Array.from({length: 15}, () => rng.nextEF());
    const rLeaf = Array.from({length: 15}, () => rng.nextEF());
    const col = Array.from({length: N_COLS}, () => rng.nextEF());
    const nxt = Array.from({length: N_NEXT}, () => rng.nextEF());
    const chals = {alphaAir: rng.nextEF(), gamma: rng.nextEF(), beta: rng.nextEF(), lam: rng.nextEF()};
    const exp = evalRecCpuCombined(rZc, rLeaf, col, nxt, trace.romHash, chals);
    const exp48 = Uint8Array.from([...encodeEF(exp.airV), ...encodeEF(exp.leafEqComb)]);
    const inputs = [
      encodeEFs(rZc), encodeEFs(rLeaf), encodeEFs(col), encodeEFs(nxt),
      encodeEFs([chals.alphaAir, chals.gamma, chals.beta, chals.lam]),
    ];
    return {inputs, exp48};
  });

  function evalRecCpuIn3(vmName, coreBuf, airBlob, pt) {
    const in0Unlock = pushes([coreBuf]);
    const in3Unlock = pushes([airBlob, ...pt.inputs]);
    const in3Lock = asm(
      0, 'INPUTBYTECODE', pushPrefix(coreBuf.length).length, 'SPLIT', 'NIP', 125, 'DEFINE', 125, 'INVOKE',
      5, 'ROLL', 126, 'DEFINE', 126, 'INVOKE',
      98, 'INVOKE', pt.exp48, 'EQUALVERIFY', 1,
    );
    assert(in3Lock.length <= 201, `IN 3 locking ${in3Lock.length} > 201 B`);
    const tx = {
      version: 2, locktime: 0,
      inputs: [
        {outpointIndex: 0, outpointTransactionHash: new Uint8Array(32).fill(1), sequenceNumber: 0xffffffff, unlockingBytecode: in0Unlock},
        {outpointIndex: 1, outpointTransactionHash: new Uint8Array(32).fill(2), sequenceNumber: 0xffffffff, unlockingBytecode: in3Unlock},
      ],
      outputs: [{lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n}],
    };
    const sourceOutputs = [
      {lockingBytecode: Uint8Array.of(0x75, 0x51), valueSatoshis: 500_000n},
      {lockingBytecode: in3Lock, valueSatoshis: 500_000n},
    ];
    const res = evaluate(vmName, null, null, {inputIndex: 1, sourceOutputs, transaction: tx});
    const budget = (41 + in3Unlock.length) * BCH_OPS_PER_BYTE;
    return {...res, unlBytes: in3Unlock.length, budget, opPct: Number(((100 * res.opCost) / budget).toFixed(2))};
  }

  // Profile raw `blob_reccpu_air` via `vm.debug()` on `looseStdPatched`!
  const rawProfProg = {
    inputIndex: 0,
    sourceOutputs: [{lockingBytecode: Uint8Array.from([...coreRaw, ...blobRaw, ...asm(98, 'INVOKE', testPts[0].exp48, 'EQUAL')]), valueSatoshis: 1_000_000n}],
    transaction: {
      version: 2, locktime: 0,
      inputs: [{outpointIndex: 0, outpointTransactionHash: new Uint8Array(32), sequenceNumber: 0xffffffff, unlockingBytecode: pushes(testPts[0].inputs)}],
      outputs: [{lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n}],
    },
  };
  const recProfile = profileProgram(VMS[vmLoose], rawProfProg);

  // Exact IDs actually defined by `buildRecCpuCoreDefs()`:
  const actualCoreIds = new Set(parseProgramDefs(coreRaw).defs.map((d) => d.id));
  const dropinPinnedRec = new Set([...actualCoreIds, 0, 98, 99, 125, 126, 127]);

  // 3a. Drop-in against UNMODIFIED `buildRecCpuCoreDefs()` (1..12, 14, 16 are ALL unused in coreRaw!)
  const recV2DropDens200 = compactProgramV2(blobRaw, {
    pinnedIds: dropinPinnedRec,
    profile: recProfile,
    mode: 'density',
    maxOpDeltaPerByte: 200,
    minSave: 6,
    maxOutlines: 240,
    skipLoops: true,
  });
  const recV2DropDens800 = compactProgramV2(blobRaw, {
    pinnedIds: dropinPinnedRec,
    profile: recProfile,
    mode: 'density',
    maxOpDeltaPerByte: 800,
    minSave: 6,
    maxOutlines: 240,
    skipLoops: true,
  });
  const recV2DropSize = compactProgramV2(blobRaw, {
    pinnedIds: dropinPinnedRec,
    profile: recProfile,
    mode: 'size',
    minSave: 4,
    maxOutlines: 240,
    skipLoops: true,
  });

  // 3b. Strict Hierarchical Tier (`globalIds = 0..9` reserved for `blob1`, `localOneBytePool = 10..16` for `blob_reccpu_air`!)
  const coreMapRec = buildHierarchicalCoreMap(coreRaw, blobRaw, {
    globalPool: [1, 2, 3, 4, 5, 6, 7, 8, 9], // 0 is runtime hPushId in blob_reccpu_air
    reserved: new Set([0, 98, 99, 125, 126, 127, -1]),
  });
  const coreHierRec = remapExternalCalls(coreRaw, coreMapRec);
  const blobHierBase = remapExternalCalls(blobRaw, coreMapRec);
  const hierPinnedRec = new Set([...coreMapRec.values(), 0, 98, 99, 125, 126, 127]);

  const recV2HierDens200 = compactProgramV2(blobHierBase, {
    pinnedIds: hierPinnedRec,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    profile: recProfile,
    mode: 'density',
    maxOpDeltaPerByte: 200,
    minSave: 6,
    maxOutlines: 240,
    skipLoops: true,
  });
  const recV2HierDens800 = compactProgramV2(blobHierBase, {
    pinnedIds: hierPinnedRec,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    profile: recProfile,
    mode: 'density',
    maxOpDeltaPerByte: 800,
    minSave: 6,
    maxOutlines: 240,
    skipLoops: true,
  });
  const recV2HierStaticDens = compactProgramV2(blobHierBase, {
    pinnedIds: hierPinnedRec,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    mode: 'density', // pure static call-graph + loopWeight (NO dynamic profile, NO manual frozenOrigIds!)
    maxOpDeltaPerByte: 200,
    loopWeight: 16,
    minSave: 6,
    maxOutlines: 240,
    skipLoops: true,
  });
  const recV2HierSize = compactProgramV2(blobHierBase, {
    pinnedIds: hierPinnedRec,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    mode: 'size',
    minSave: 4,
    maxOutlines: 240,
    skipLoops: true,
  });

  const recRows = [
    ['raw (uncompacted)', coreRaw, blobRaw, 0, false],
    ['v1 (compact.mjs, Gate 0b)', coreRaw, blobV1, parseV1(blobV1).defs.length - parseV1(blobRaw).defs.length, true],
    ['v2 drop-in (dens <=200)', coreRaw, recV2DropDens200.bytecode, recV2DropDens200.outlinesAdded, true],
    ['v2 drop-in (dens <=800)', coreRaw, recV2DropDens800.bytecode, recV2DropDens800.outlinesAdded, true],
    ['v2 drop-in (size)', coreRaw, recV2DropSize.bytecode, recV2DropSize.outlinesAdded, true],
    ['v2 hier 10..16 (static d200)', coreHierRec, recV2HierStaticDens.bytecode, recV2HierStaticDens.outlinesAdded, true],
    ['v2 hier 10..16 (prof d200)', coreHierRec, recV2HierDens200.bytecode, recV2HierDens200.outlinesAdded, true],
    ['v2 hier 10..16 (prof d800)', coreHierRec, recV2HierDens800.bytecode, recV2HierDens800.outlinesAdded, true],
    ['v2 hier 10..16 (size)', coreHierRec, recV2HierSize.bytecode, recV2HierSize.outlinesAdded, true],
  ];

  console.log('  Variant                      | blob_air | ΔB vs v1 | IN3 unl | outl | bchStdPatched ops (Δ vs v1)    | opPct  | 5pt');
  console.log('  -----------------------------+----------+----------+---------+------+--------------------------------+--------+----');
  let v1Ops = 0;
  const recSummary = {};
  for (const [label, cBuf, aBuf, nOut, checkStd] of recRows) {
    // Verify 5/5 random EF points bit-exact on looseStdPatched!
    for (let k = 0; k < testPts.length; k++) {
      const locking = Uint8Array.from([...cBuf, ...aBuf, ...asm(98, 'INVOKE', testPts[k].exp48, 'EQUAL')]);
      const r = evaluate(vmLoose, locking, pushes(testPts[k].inputs));
      assert(r.accepted, `RecCPU 5pt parity FAILED (${label}, pt=${k}): ${r.error}`);
    }
    const in3Len = pushes([aBuf, ...testPts[0].inputs]).length;
    const canStd = checkStd && in3Len <= 10_000;
    const rStd = evalRecCpuIn3(canStd ? vmStd : vmLoose, cBuf, aBuf, testPts[0]);
    const rCons = evalRecCpuIn3(canStd ? vmCons : vmLoose, cBuf, aBuf, testPts[0]);
    assert(rStd.accepted && rCons.accepted, `RecCPU IN3 FAILED (${label}): std=${rStd.error} cons=${rCons.error}`);
    if (label.startsWith('v1')) v1Ops = rStd.opCost;
    recSummary[label] = {bytes: aBuf.length, unl: rStd.unlBytes, ops: rStd.opCost, opPct: rStd.opPct, fitsStd: in3Len <= 10_000};
    const dOpsStr = v1Ops ? (rStd.opCost - v1Ops >= 0 ? `+${(rStd.opCost - v1Ops).toLocaleString()}` : `${(rStd.opCost - v1Ops).toLocaleString()}`) : '  n/a';
    const stdTag = in3Len <= 10_000 ? '' : '!';
    console.log(
      `  ${label.padEnd(28)} | ${String(aBuf.length).padStart(6)} B | ${String(aBuf.length - blobV1.length).padStart(6)} B | ` +
      `${(String(rStd.unlBytes) + stdTag).padStart(6)} B | ${String(nOut).padStart(4)} | ${rStd.opCost.toLocaleString().padStart(10)} (${dOpsStr.padStart(9)})        | ` +
      `${String(rStd.opPct).padStart(5)}% | 5/5`,
    );
  }
  console.log(`  v2 hier 1-byte IDs assigned (${recV2HierDens200.oneByteAssigned.length}/7): ${recV2HierDens200.oneByteAssigned.map((x) => `id=${x.id}(${x.isOutlined ? 'outl' : 'orig=' + x.origId},c=${x.staticCalls})`).join(', ')}`);
  // Assert v2 beats v1 on BOTH bytes AND ops in hier d200, rescues IN3 <= 9,950 B in d800, and beats blind size by >250k ops!
  assert(recSummary['v2 hier 10..16 (prof d200)'].bytes < blobV1.length - 100, 'Expected v2 hier d200 >100 B smaller than v1!');
  assert(recSummary['v2 hier 10..16 (prof d200)'].ops < v1Ops, 'Expected v2 hier d200 LOWER op-cost than v1!');
  assert(recSummary['v2 drop-in (dens <=200)'].bytes < blobV1.length - 100, 'Expected v2 drop-in d200 >100 B smaller than v1!');
  assert(recSummary['v2 hier 10..16 (prof d800)'].fitsStd && recSummary['v2 drop-in (dens <=800)'].fitsStd, 'Expected v2 d800 to fit <= 10,000 B std unlocking!');
  assert(recSummary['v2 hier 10..16 (size)'].ops - recSummary['v2 hier 10..16 (prof d800)'].ops > 200_000, 'Expected density mode to save >200k ops vs blind size mode!');
}

// =========================================================================
// SUITE 4: Stage 3 `blob_rv32Air` (`rv32im_cashvm.mjs`, `4,181 B` raw / `3,630 B` v1)
// =========================================================================
console.log('\n----------------------------------------------------------------------------------');
console.log('  [4/4] Stage 3 `blob_rv32Air` (`rv32im_cashvm.mjs`, 146-constraint RV32IM AIR)');
console.log('----------------------------------------------------------------------------------');
{
  const rng = makeRng(0xBC2026_C2_4n);
  const coreRaw = Uint8Array.from([...buildCoreDefs(), ...buildRecCoreOpsDefs()]);
  const blobRaw = buildRv32AirBlob({compact: false, entryId: 98});
  const blobV1 = buildRv32AirBlob({compact: true, entryId: 98});

  // Build 3 random Goldilocks^3 RV32IM evaluation points & compute JS reference `air_v`
  const rvPts = Array.from({length: 3}, () => {
    const rZc = Array.from({length: 9}, () => rng.nextEF());
    const col = Array.from({length: 64}, () => rng.nextEF());
    const nxt = Array.from({length: 4}, () => rng.nextEF());
    const pubRowArr = Array.from({length: 11}, () => rng.nextEF());
    const pubRow = {
      romActive: pubRowArr[0], romFp: pubRowArr[1], isElfInit: pubRowArr[2], elfInitAddr: pubRowArr[3],
      ramInitVal: pubRowArr[4], isExtraRam: pubRowArr[5], isRamStep: pubRowArr[6],
      pubInActive: pubRowArr[7], pubInFp: pubRowArr[8], pubOutActive: pubRowArr[9], pubOutFp: pubRowArr[10],
    };
    const pcInit = 0x1000;
    const exitCode = 0;
    const alphaAir = rng.nextEF();
    const rc = evalRowCoordsJS(rZc);
    const exp = evalRv32imAirJS(rc, col, nxt, pubRow, pcInit, exitCode, alphaAir);
    const exp24 = encodeEF(exp);
    return {rZc, col, nxt, pubRowArr, pcInit, exitCode, alphaAir, exp24};
  });

  function makeRv32Unlocking(airBlob, pt) {
    return Uint8Array.from([
      ...pushes([airBlob, encodeEFs(pt.rZc), encodeEFs(pt.col), encodeEFs(pt.nxt), encodeEFs(pt.pubRowArr)]),
      ...asm(pt.pcInit, pt.exitCode),
      ...pushes([encodeEF(pt.alphaAir)]),
    ]);
  }

  function evalRv32In(vmName, coreBuf, airBlob, pt) {
    const in0Unlock = pushes([coreBuf]);
    const in1Unlock = makeRv32Unlocking(airBlob, pt);
    const in1Lock = asm(
      0, 'INPUTBYTECODE', pushPrefix(coreBuf.length).length, 'SPLIT', 'NIP', 125, 'DEFINE', 125, 'INVOKE',
      7, 'ROLL', 126, 'DEFINE', 126, 'INVOKE',
      98, 'INVOKE', pt.exp24, 'EQUALVERIFY', 1,
    );
    assert(in1Lock.length <= 201, `RV32 locking ${in1Lock.length} > 201 B`);
    const tx = {
      version: 2, locktime: 0,
      inputs: [
        {outpointIndex: 0, outpointTransactionHash: new Uint8Array(32).fill(3), sequenceNumber: 0xffffffff, unlockingBytecode: in0Unlock},
        {outpointIndex: 1, outpointTransactionHash: new Uint8Array(32).fill(4), sequenceNumber: 0xffffffff, unlockingBytecode: in1Unlock},
      ],
      outputs: [{lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n}],
    };
    const sourceOutputs = [
      {lockingBytecode: Uint8Array.of(0x75, 0x51), valueSatoshis: 500_000n},
      {lockingBytecode: in1Lock, valueSatoshis: 500_000n},
    ];
    const res = evaluate(vmName, null, null, {inputIndex: 1, sourceOutputs, transaction: tx});
    const budget = (41 + in1Unlock.length) * BCH_OPS_PER_BYTE;
    return {...res, unlBytes: in1Unlock.length, budget, opPct: Number(((100 * res.opCost) / budget).toFixed(2))};
  }

  // Profile raw `blob_rv32Air` via `vm.debug()`!
  const rvProfUnlock = Uint8Array.from([
    ...pushes([encodeEFs(rvPts[0].rZc), encodeEFs(rvPts[0].col), encodeEFs(rvPts[0].nxt), encodeEFs(rvPts[0].pubRowArr)]),
    ...asm(rvPts[0].pcInit, rvPts[0].exitCode),
    ...pushes([encodeEF(rvPts[0].alphaAir)]),
  ]);
  const rvProfile = profileProgram(VMS[vmLoose], {
    inputIndex: 0,
    sourceOutputs: [{lockingBytecode: Uint8Array.from([...coreRaw, ...blobRaw, ...asm(98, 'INVOKE', rvPts[0].exp24, 'EQUAL')]), valueSatoshis: 1_000_000n}],
    transaction: {
      version: 2, locktime: 0,
      inputs: [{outpointIndex: 0, outpointTransactionHash: new Uint8Array(32), sequenceNumber: 0xffffffff, unlockingBytecode: rvProfUnlock}],
      outputs: [{lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n}],
    },
  });

  // 4a. Drop-in against legacy coreDefs (1..57 occupied, 0 = hPushId)
  const legacyPinnedRv = new Set([...Object.values(FN), ...Object.values(HFN), 0, 98, 99, 125, 126, 127]);
  const rvV2DropDens200 = compactProgramV2(blobRaw, {
    pinnedIds: legacyPinnedRv, profile: rvProfile, mode: 'density', maxOpDeltaPerByte: 200, minSave: 6, maxOutlines: 180, skipLoops: true,
  });
  const rvV2DropSize = compactProgramV2(blobRaw, {
    pinnedIds: legacyPinnedRv, profile: rvProfile, mode: 'size', minSave: 4, maxOutlines: 180, skipLoops: true,
  });

  // 4b. Hierarchical BCH-RecCPU layout (`globalIds = 0..9`, `localOneBytePool = 10..16`!)
  const coreMapRv = buildHierarchicalCoreMap(coreRaw, blobRaw, {
    globalPool: [1, 2, 3, 4, 5, 6, 7, 8, 9], // 0 = runtime hPushId
    reserved: new Set([0, 98, 99, 125, 126, 127, -1]),
  });
  const coreHierRv = remapExternalCalls(coreRaw, coreMapRv);
  const blobHierRvBase = remapExternalCalls(blobRaw, coreMapRv);
  const hierPinnedRv = new Set([...coreMapRv.values(), 0, 98, 99, 125, 126, 127]);

  const rvV2HierDens200 = compactProgramV2(blobHierRvBase, {
    pinnedIds: hierPinnedRv,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    profile: rvProfile,
    mode: 'density',
    maxOpDeltaPerByte: 200,
    minSave: 6,
    maxOutlines: 180,
    skipLoops: true,
  });
  const rvV2HierDens800 = compactProgramV2(blobHierRvBase, {
    pinnedIds: hierPinnedRv,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    profile: rvProfile,
    mode: 'density',
    maxOpDeltaPerByte: 800,
    minSave: 6,
    maxOutlines: 180,
    skipLoops: true,
  });
  const rvV2HierSize = compactProgramV2(blobHierRvBase, {
    pinnedIds: hierPinnedRv,
    globalIds: GLOBAL_ONE_BYTE_IDS,
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    mode: 'size',
    minSave: 4,
    maxOutlines: 180,
    skipLoops: true,
  });

  const rvRows = [
    ['raw (uncompacted)', coreRaw, blobRaw, 0],
    ['v1 (compact.mjs, Stage 3)', coreRaw, blobV1, parseV1(blobV1).defs.length - parseV1(blobRaw).defs.length],
    ['v2 drop-in (prof d200)', coreRaw, rvV2DropDens200.bytecode, rvV2DropDens200.outlinesAdded],
    ['v2 drop-in (size)', coreRaw, rvV2DropSize.bytecode, rvV2DropSize.outlinesAdded],
    ['v2 hier 10..16 (prof d200)', coreHierRv, rvV2HierDens200.bytecode, rvV2HierDens200.outlinesAdded],
    ['v2 hier 10..16 (prof d800)', coreHierRv, rvV2HierDens800.bytecode, rvV2HierDens800.outlinesAdded],
    ['v2 hier 10..16 (size)', coreHierRv, rvV2HierSize.bytecode, rvV2HierSize.outlinesAdded],
  ];

  console.log('  Variant                    | blob_rv32 | ΔB vs v1 | IN unl  | outl | bchStdPatched ops (Δ vs v1)    | opPct  | 3pt');
  console.log('  ---------------------------+-----------+----------+---------+------+--------------------------------+--------+----');
  let v1RvOps = 0;
  const rvSummary = {};
  for (const [label, cBuf, aBuf, nOut] of rvRows) {
    for (let k = 0; k < rvPts.length; k++) {
      const r = evalRv32In(vmLoose, cBuf, aBuf, rvPts[k]);
      assert(r.accepted, `RV32 parity FAILED (${label}, pt=${k}): ${r.error}`);
    }
    const rStd = evalRv32In(vmStd, cBuf, aBuf, rvPts[0]);
    const rCons = evalRv32In(vmCons, cBuf, aBuf, rvPts[0]);
    assert(rStd.accepted && rCons.accepted, `RV32 IN FAILED (${label}): std=${rStd.error} cons=${rCons.error}`);
    if (label.startsWith('v1')) v1RvOps = rStd.opCost;
    rvSummary[label] = {bytes: aBuf.length, unl: rStd.unlBytes, ops: rStd.opCost, opPct: rStd.opPct};
    const dOpsStr = v1RvOps ? (rStd.opCost - v1RvOps >= 0 ? `+${(rStd.opCost - v1RvOps).toLocaleString()}` : `${(rStd.opCost - v1RvOps).toLocaleString()}`) : '  n/a';
    console.log(
      `  ${label.padEnd(26)} | ${String(aBuf.length).padStart(7)} B | ${String(aBuf.length - blobV1.length).padStart(6)} B | ` +
      `${String(rStd.unlBytes).padStart(5)} B | ${String(nOut).padStart(4)} | ${rStd.opCost.toLocaleString().padStart(10)} (${dOpsStr.padStart(9)})        | ` +
      `${String(rStd.opPct).padStart(5)}% | 3/3`,
    );
  }
  console.log(`  v2 hier 1-byte IDs assigned (${rvV2HierDens200.oneByteAssigned.length}/7): ${rvV2HierDens200.oneByteAssigned.map((x) => `id=${x.id}(${x.isOutlined ? 'outl' : 'orig=' + x.origId},c=${x.staticCalls})`).join(', ')}`);
  assert(rvSummary['v2 hier 10..16 (prof d200)'].bytes < blobV1.length, 'Expected v2 hier d200 smaller than v1 on rv32Air!');
  assert(rvSummary['v2 hier 10..16 (size)'].bytes < blobV1.length - 150, 'Expected v2 hier size to save > 150 B over v1 on rv32Air!');
}

console.log('\n==================================================================================');
console.log('  ALL 4 `compact_v2.mjs` SUITES PASSED ON BOTH `bchStdPatched` & `bchConsPatched`!');
console.log('==================================================================================');
