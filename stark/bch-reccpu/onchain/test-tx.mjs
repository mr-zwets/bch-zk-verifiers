// Comprehensive Kernel + 4-VM E2E Real-Proof + 55-Case Adversarial Tamper Test Suite
// for the 1-Hop `L0a (RV32IM) -> L1_PLONK` 11-Input <= 96 KB Standard BCH-2026 CashVM Verifier
// with On-Chain `PROG_HASH_GL16` Pinning in `R` (`120 B <= 201 B`) and Unsharded 4-Tree Merkle Multiproofs.
//
// Usage: node bch-zk-verifiers/stark/bch-reccpu/onchain/test-tx.mjs
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {asm, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';
import {ctxOf} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {
  P, encodeEF, efAdd, efMul, evalEqJS, fPow, sha256,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  FN_M21, HFN_M21, buildCoreDefsM21, buildRecCoreOpsDefsM21,
} from './lib/outer_kernels_m21.mjs';
import {parseProgramDefs, remapExternalCalls} from './lib/compact_v2.mjs';
import {GFN} from './lib/gkr4_cashvm.mjs';
import {
  PLONK_PROD_CFG, PLONK_DEV8_CFG, INV_8, W28_INV,
  evalRowLo9JS, evalL1PlonkAirJS, evalL1PlonkLeafJS, evalL1PlonkCombinedJS,
  evalW0PlonkJS, foldLeafBaseK3PlonkJS, evalFinalPoly128RevJS,
  domainHeaderPlonk, parseOuterPlonkProof,
  buildFoldT0BaseK3Ops, buildEvalW0PlonkOps,
  buildPackFp128Ops, buildFinalEval128Ops,
} from './lib/l1_plonk_air_cashvm.mjs';
import {
  buildProgram, buildSpendTx, headOffsetsPlonk,
  N_INPUTS, INPUT_LABELS, RT_PRE_PROD_HEX,
  PROG_HASH_ROLLUP_HEX, PROG_HASH_FIB_HEX,
  PROG_HASH_3B_HEX, RT_PRE_3B_PROD_HEX, RT_PRE_3B_DEV8_HEX,
  PROG_HASH_3B_P2_HEX, RT_PRE_3B_P2_PROD_HEX, RT_PRE_3B_P2_DEV8_HEX,
} from './tx.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/bch-reccpu-prover');
const FIXTURES_DIR = path.join(__dirname, 'fixtures');

const u64le = (v) => {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v), true);
  return b;
};
const hex = (b) => Buffer.from(b).toString('hex');
const fromHex = (h) => Uint8Array.from(Buffer.from(h, 'hex'));

// Optional targeted CLI mode: `node onchain/test-tx.mjs --stage 3b|3b-p2|5 --program <name> [--prod|--dev8] [--token]`
function parseTargetedCli(argv) {
  if (!argv.includes('--stage')) return null;
  const opts = {stage: null, program: null, mode: 'dev8', token: false};
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--stage' && i + 1 < argv.length) opts.stage = argv[++i];
    else if (a === '--program' && i + 1 < argv.length) opts.program = argv[++i];
    else if (a === '--prod') opts.mode = 'prod';
    else if (a === '--dev8' || a === '--dev' || a === '--fast') opts.mode = 'dev8';
    else if (a === '--token') opts.token = true;
    else throw new Error(`Unknown CLI arg in test-tx.mjs: ${a}`);
  }
  const validStages = {
    '3b':    {subCmd: 'prove-3b',    def: 'sha256',               progs: ['sha256', 'rust_sha256', 'rust_rollup_compact']},
    '3b-p2': {subCmd: 'prove-3b-p2', def: 'rust_rollup_pq_signed', progs: ['rust_rollup_p2', 'rust_rollup_pq_signed']},
    '5':     {subCmd: 'prove-5',     def: 'private_pool',         progs: ['private_pool', 'private_rollup', 'fib', 'rollup']},
  };
  const spec = validStages[opts.stage];
  if (!spec) {
    throw new Error(`test-tx.mjs targeted CLI supports --stage 3b | 3b-p2 | 5 (got "${opts.stage}")`);
  }
  if (!opts.program) opts.program = spec.def;
  if (!spec.progs.includes(opts.program)) {
    throw new Error(`Unsupported Stage ${opts.stage} --program "${opts.program}" (expected ${spec.progs.join(' | ')})`);
  }
  return {...opts, subCmd: spec.subCmd};
}

const targetedCli = parseTargetedCli(process.argv.slice(2));
if (targetedCli) {
  assert.equal(hasPatchedLibauth, true, 'Patched libauth VMs must be available!');
  const isProd = targetedCli.mode === 'prod';
  const cfg = isProd ? PLONK_PROD_CFG : PLONK_DEV8_CFG;
  const powMode = isProd ? 'prod' : 'dev8';
  const ALL_4_VMS = ['bchStdPatched', 'bchConsPatched', 'bchStd', 'bchCons'];
  const outs = [{
    lockingBytecode: fromHex('76a91411223344556677889900aabbccddeeff1122334488ac'),
    valueSatoshis: 190_000n,
    ...(targetedCli.token ? {
      token: {
        amount: 42_000_000n,
        category: new Uint8Array(32).fill(0x5a),
        nft: {capability: 'mutable', commitment: fromHex('deadbeefcafebabe01020304')},
      },
    } : {}),
  }];
  const liveCtx = ctxOf(outs);
  const liveCtxHex = hex(liveCtx.bytes);
  const outDir = path.join(os.tmpdir(), `l1plonk-test-stage${targetedCli.stage}-${targetedCli.program}-${powMode}${targetedCli.token ? '-token' : ''}-${liveCtxHex.slice(0, 12)}`);
  fs.mkdirSync(outDir, {recursive: true});
  if (!fs.existsSync(path.join(outDir, 'outer_proof.bin')) ||
      !fs.existsSync(path.join(outDir, 'rt_pre.json')) ||
      hex(fs.readFileSync(path.join(outDir, 'pub_stmt.bin')).subarray(96, 128)) !== liveCtxHex) {
    console.log(`Generating Stage ${targetedCli.stage.toUpperCase()} proof (${targetedCli.program}, ${powMode}${targetedCli.token ? ', CashToken CTX' : ''}) -> ${outDir}...`);
    execFileSync(PROVER_BIN, [
      targetedCli.subCmd, '--program', targetedCli.program, '--pow', powMode, '--ctx', liveCtxHex, '--out', outDir,
    ], {stdio: 'inherit'});
  }
  const proof = fs.readFileSync(path.join(outDir, 'outer_proof.bin'));
  const pub = fs.readFileSync(path.join(outDir, 'pub_stmt.bin'));
  const rtMeta = JSON.parse(fs.readFileSync(path.join(outDir, 'rt_pre.json'), 'utf8'));
  const progHashHex = hex(pub.subarray(0, 40));
  if (targetedCli.stage === '3b') {
    assert.equal(progHashHex, PROG_HASH_3B_HEX[targetedCli.program], 'Stage 3B PROG_HASH mismatch');
    assert.equal(rtMeta.rt_pre, isProd ? RT_PRE_3B_PROD_HEX : RT_PRE_3B_DEV8_HEX, 'Stage 3B RT_PRE mismatch');
  } else if (targetedCli.stage === '3b-p2') {
    assert.equal(progHashHex, PROG_HASH_3B_P2_HEX[targetedCli.program], 'Stage 3B-P2 PROG_HASH mismatch');
    assert.equal(rtMeta.rt_pre, isProd ? RT_PRE_3B_P2_PROD_HEX : RT_PRE_3B_P2_DEV8_HEX, 'Stage 3B-P2 RT_PRE mismatch');
  }
  const prog = buildProgram(cfg, {progHash: progHashHex, rtPre: rtMeta.rt_pre});
  const built = buildSpendTx(prog, proof, pub, outs);

  assert.ok(prog.locking.length <= 201, `R=${prog.locking.length} B > 201 B`);
  assert.ok(built.txBytes <= 100_000, `txBytes=${built.txBytes} B > 100,000 B`);
  for (let i = 0; i < N_INPUTS; i++) {
    assert.ok(built.unl[i].length <= 10_000, `IN ${i} unl=${built.unl[i].length} B > 10,000 B`);
  }

  let maxOpPct = 0;
  let maxUnl = 0;
  let totalOp = 0;
  for (const vmName of ALL_4_VMS) {
    for (let i = 0; i < N_INPUTS; i++) {
      const r = evaluate(vmName, built.sourceOutputs[i].lockingBytecode, built.transaction.inputs[i].unlockingBytecode, {
        inputIndex: i, sourceOutputs: built.sourceOutputs, transaction: built.transaction,
      });
      assert.equal(r.accepted, true, `Stage ${targetedCli.stage} ${targetedCli.program} [${vmName}] IN ${i} (${INPUT_LABELS[i]}) FAILED: ${r.error}`);
      if (vmName === 'bchStdPatched') {
        const uLen = built.unl[i].length;
        const pct = (r.opCost / ((uLen + 41) * 800)) * 100;
        assert.ok(pct < 96.0, `IN ${i} op=${pct.toFixed(2)}% >= 96%`);
        maxOpPct = Math.max(maxOpPct, pct);
        maxUnl = Math.max(maxUnl, uLen);
        totalOp += r.opCost;
      }
    }
  }
  console.log('========================================================================');
  console.log(`[STAGE ${targetedCli.stage.toUpperCase()} 4/4 VMs PASS] program=${targetedCli.program} mode=${powMode}${targetedCli.token ? ' + CashToken CTX' : ''}`);
  console.log(`  tx=${built.txBytes} B  R=${prog.locking.length} B  blob1=${prog.codeCoreBlob.length} B  maxUnl=${maxUnl} B  maxOp=${maxOpPct.toFixed(2)}%  totalOp=${totalOp.toLocaleString()}`);
  console.log(`  PROG_HASH=${progHashHex}`);
  console.log(`  RT_PRE   =${rtMeta.rt_pre}${rtMeta.used_rows !== undefined ? ` (used_rows=${rtMeta.used_rows}/${rtMeta.total_rows})` : ''}`);

  // Tamper sweep: flip 1 bit in every pushed item across all N_INPUTS inputs + live CTX output tamper!
  const flipB = (buf, idx) => { const c = Uint8Array.from(buf); c[idx] ^= 1; return c; };
  let itemCount = 0;
  for (let i = 0; i < N_INPUTS; i++) {
    for (let j = 0; j < built.items[i].length; j++) {
      const items = built.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
      items[i][j] = flipB(items[i][j], items[i][j].length >> 1);
      const unl = items.map((its) => pushes(its));
      const tx = {...built.transaction, inputs: built.transaction.inputs.map((inp, idx) => ({...inp, unlockingBytecode: unl[idx]}))};
      for (const vm of ['bchStdPatched', 'bchConsPatched']) {
        let allOk = true;
        for (let k = 0; k < N_INPUTS; k++) {
          const r = evaluate(vm, built.sourceOutputs[k].lockingBytecode, tx.inputs[k].unlockingBytecode, {
            inputIndex: k, sourceOutputs: built.sourceOutputs, transaction: tx,
          });
          if (!r.accepted) { allOk = false; break; }
        }
        assert.equal(allOk, false, `Stage ${targetedCli.stage} tamper IN ${i} push ${j} unexpectedly accepted on ${vm}`);
      }
      itemCount++;
    }
  }
  // Live CTX tamper (+1 sat on output 0)
  const badOuts = outs.map((o, idx) => (idx === 0 ? {...o, valueSatoshis: o.valueSatoshis + 1n} : o));
  const txBadCtx = {...built.transaction, outputs: badOuts};
  for (const vm of ['bchStdPatched', 'bchConsPatched']) {
    let allOk = true;
    for (let k = 0; k < N_INPUTS; k++) {
      const r = evaluate(vm, built.sourceOutputs[k].lockingBytecode, txBadCtx.inputs[k].unlockingBytecode, {
        inputIndex: k, sourceOutputs: built.sourceOutputs, transaction: txBadCtx,
      });
      if (!r.accepted) { allOk = false; break; }
    }
    assert.equal(allOk, false, `Stage ${targetedCli.stage} live CTX tamper accepted on ${vm}`);
  }
  console.log(`  [REJECTED] ${itemCount}/${itemCount} pushed-item tampers + live CTX tamper rejected on bchStdPatched & bchConsPatched!`);
  console.log('========================================================================');
  process.exit(0);
}

function runKernel(lockBytes, unlBytes, vms = ['bchStdPatched', 'bchConsPatched']) {
  let out = null;
  for (const vm of vms) {
    const r = evaluate(vm, lockBytes, unlBytes);
    assert.equal(r.accepted, true, `Kernel failed on ${vm}: ${r.error} (opCost=${r.opCost})`);
    out = r;
  }
  return out;
}

function evalTxAllInputs(vmName, built) {
  const perIn = [];
  let accepted = true;
  for (let i = 0; i < built.transaction.inputs.length; i++) {
    const u = built.transaction.inputs[i].unlockingBytecode;
    const r = evaluate(vmName, built.sourceOutputs[i].lockingBytecode, u, {
      inputIndex: i,
      sourceOutputs: built.sourceOutputs,
      transaction: built.transaction,
    });
    perIn.push(r);
    if (!r.accepted) accepted = false;
  }
  return {accepted, perIn};
}

// =========================================================================
// 1. KERNEL UNIT TESTS & UNIVERSAL BLOB1 / PROG_HASH PINNING INVARIANTS
// =========================================================================
console.log('========================================================================');
console.log('[1/3] KERNEL UNIT TESTS & PROG_HASH_GL16 PINNING INVARIANTS');
console.log('========================================================================');

// 1.0 API invariant: buildProgram MUST reject omitted/invalid progHash, and blob1 MUST be 100% universal across ELFs!
assert.throws(() => buildProgram(PLONK_PROD_CFG), /progHash.*REQUIRED/i, 'buildProgram must require progHash');
assert.throws(() => buildProgram(PLONK_PROD_CFG, {progHash: new Uint8Array(32)}), /40 bytes/, 'buildProgram must require 40-byte progHash');

const prodProgRollup = buildProgram(PLONK_PROD_CFG, {progHash: PROG_HASH_ROLLUP_HEX});
const prodProgFib    = buildProgram(PLONK_PROD_CFG, {progHash: PROG_HASH_FIB_HEX});
assert.equal(hex(prodProgRollup.h0), hex(prodProgFib.h0), 'blob1 (CODE_CORE) must be 100% universal across ELFs!');
assert.equal(hex(prodProgRollup.codeCoreBlob), hex(prodProgFib.codeCoreBlob), 'codeCoreBlob must be bit-exact across ELFs!');
assert.notEqual(hex(prodProgRollup.locking), hex(prodProgFib.locking), 'R must differ between different PROG_HASH_GL16!');
assert.equal(prodProgRollup.locking.length, prodProgFib.locking.length, 'R length must be identical across ELFs');
assert.ok(prodProgRollup.locking.length <= 201, `R=${prodProgRollup.locking.length} B > 201 B`);
console.log(`  [PASS] Universal blob1 + R pinning  : R=${prodProgRollup.locking.length} B (<=201 B), universal h0=${hex(prodProgRollup.h0).slice(0, 16)}...`);

const prodProg = prodProgRollup;
const coreIdMap = prodProg.coreIdMap;
const idOf = (orig) => coreIdMap.get(orig);

// Build a raw core loader for standalone kernel unit tests (remapped with coreIdMap)
function buildTestCoreRaw() {
  const coreRaw0 = buildCoreDefsM21({finalEvalVariant: 'looped16'});
  const recOpsRaw0 = buildRecCoreOpsDefsM21();
  const parsed0 = parseProgramDefs(Uint8Array.from([...coreRaw0, ...recOpsRaw0]));
  const replaceMap = new Map([
    [FN_M21.PACK_FP, asm(...buildPackFp128Ops(FN_M21.PACK_FP_64))],
    [FN_M21.FINAL_EVAL, asm(...buildFinalEval128Ops((x) => x, 'looped8'))],
    [FN_M21.EVAL_W0_M21, asm(...buildEvalW0PlonkOps((x) => x))],
  ]);
  const unusedBaseIds = new Set([FN_M21.SQE, FN_M21.SUBE, HFN_M21.SUB_PK, HFN_M21.ADD_PK, HFN_M21.UNP_FWD_PK, HFN_M21.UNPF_FAST]);
  const defs = [];
  for (const d of parsed0.defs) {
    if (unusedBaseIds.has(d.id)) continue;
    const body = replaceMap.has(d.id) ? replaceMap.get(d.id) : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    defs.push(asm(body, d.id, 'DEFINE'));
  }
  defs.push(asm(asm(...buildFoldT0BaseK3Ops((x) => x)), 55, 'DEFINE'));
  return remapExternalCalls(Uint8Array.from(defs.flatMap((x) => [...x])), coreIdMap);
}
const testCoreRaw = buildTestCoreRaw();

// 1a. L1_PLONK AIR + 4-frac leaf CashVM parity on ALL 4 real Rust parity vectors!
const fixtureSpecs = [
  ['fib_dev8',    PLONK_DEV8_CFG, PROG_HASH_FIB_HEX],
  ['rollup_dev8', PLONK_DEV8_CFG, PROG_HASH_ROLLUP_HEX],
  ['fib_prod',    PLONK_PROD_CFG, PROG_HASH_FIB_HEX],
  ['rollup_prod', PLONK_PROD_CFG, PROG_HASH_ROLLUP_HEX],
];

const efFromHex = (h) => {
  const b = fromHex(h);
  const dv = new DataView(b.buffer, b.byteOffset, b.byteLength);
  return [dv.getBigUint64(0, true), dv.getBigUint64(8, true), dv.getBigUint64(16, true)];
};

for (const [name] of fixtureSpecs) {
  const pjson = JSON.parse(fs.readFileSync(path.join(FIXTURES_DIR, name, 'parity.json'), 'utf8'));
  const rZc = pjson.r_zc.map(efFromHex);
  const rLeaf = pjson.r_leaf.map(efFromHex);
  const wE = pjson.w_eval.map(efFromHex);
  const pE = pjson.p_eval.map(efFromHex);
  const wnE = pjson.w_next_eval.map(efFromHex);
  const alphaAir = efFromHex(pjson.alpha_air);
  const gammaAir = efFromHex(pjson.gamma_air);
  const betaAir = efFromHex(pjson.beta_air);
  const lamAir = efFromHex(pjson.lam_air);

  const rowLo9 = evalRowLo9JS(rZc);
  const jsAir = evalL1PlonkAirJS(wE, wnE, pE, rowLo9, alphaAir);
  const {pLeaf, qLeaf} = evalL1PlonkLeafJS(wE, pE, betaAir, gammaAir);
  const tauZc = pjson.tau_zc.map(efFromHex);
  const alphaLu = efFromHex(pjson.alpha_lu);
  const eqTau = evalEqJS(tauZc, rZc);
  const eqLeaf = evalEqJS(rLeaf, rZc);
  const jsComb = evalL1PlonkCombinedJS(wE, wnE, pE, rZc, eqTau, eqLeaf, alphaAir, alphaLu, betaAir, gammaAir, lamAir);
  assert.deepEqual(rowLo9, efFromHex(pjson.row_lo9), `${name}: JS row_lo9 mismatch`);
  assert.deepEqual(jsAir, efFromHex(pjson.air_eval), `${name}: JS air_eval mismatch`);
  assert.deepEqual(pLeaf, efFromHex(pjson.p_leaf_eval), `${name}: JS p_leaf_eval mismatch`);
  assert.deepEqual(qLeaf, efFromHex(pjson.q_leaf_eval), `${name}: JS q_leaf_eval mismatch`);
  assert.deepEqual(jsComb, efFromHex(pjson.zc_combined_eval), `${name}: JS zc_combined_eval mismatch`);
  const leafEqComb = efMul(eqLeaf, efAdd(pLeaf, efMul(lamAir, qLeaf)));
  const exp48 = Uint8Array.from(Buffer.concat([encodeEF(jsAir), encodeEF(leafEqComb)]));
  const rZcB = Uint8Array.from(Buffer.concat(rZc.map(encodeEF)));
  const rLeafB = Uint8Array.from(Buffer.concat(rLeaf.map(encodeEF)));
  const outEvalsB = Uint8Array.from(Buffer.concat([...wE, ...pE, ...wnE].map(encodeEF)));
  const chalsB = Uint8Array.from(Buffer.concat([alphaAir, gammaAir, betaAir, lamAir].map(encodeEF)));

  const lock = asm(
    'DROP',
    testCoreRaw, -1, 'DEFINE', -1, 'INVOKE',
    -2, 'DEFINE', -2, 'INVOKE',
    98, 'INVOKE',
    exp48, 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const unl = pushes([rZcB, rLeafB, outEvalsB, chalsB, prodProg.blobs.air, new Uint8Array(4000)]);
  const r = runKernel(lock, unl);
  console.log(`  [PASS] L1_PLONK_AIR parity (${name.padEnd(11)}) : JS==Rust==CashVM bit-exact (op=${r.opCost.toLocaleString()})`);
}

// 1b. Worst-case (P-1, 0, 1) overflow/canonicalization stress tests on L1_PLONK AIR
for (const [label, fill] of [['ALL_P_MINUS_1', P - 1n], ['ALL_ZERO', 0n], ['ALL_ONE', 1n]]) {
  const ef = [fill, fill, fill];
  const rZc = Array.from({length: 15}, () => ef);
  const rLeaf = Array.from({length: 15}, () => ef);
  const wE = Array.from({length: 32}, () => ef);
  const pE = Array.from({length: 8}, () => ef);
  const wnE = Array.from({length: 16}, () => ef);
  const rowLo9 = evalRowLo9JS(rZc);
  const jsAir = evalL1PlonkAirJS(wE, wnE, pE, rowLo9, ef);
  const {pLeaf, qLeaf} = evalL1PlonkLeafJS(wE, pE, ef, ef);
  const eqLeaf = evalEqJS(rLeaf, rZc);
  const leafEqComb = efMul(eqLeaf, efAdd(pLeaf, efMul(ef, qLeaf)));
  const exp48 = Uint8Array.from(Buffer.concat([encodeEF(jsAir), encodeEF(leafEqComb)]));
  const rZcB = Uint8Array.from(Buffer.concat(rZc.map(encodeEF)));
  const rLeafB = Uint8Array.from(Buffer.concat(rLeaf.map(encodeEF)));
  const outEvalsB = Uint8Array.from(Buffer.concat([...wE, ...pE, ...wnE].map(encodeEF)));
  const chalsB = Uint8Array.from(Buffer.concat([ef, ef, ef, ef].map(encodeEF)));
  const lock = asm(
    'DROP',
    testCoreRaw, -1, 'DEFINE', -1, 'INVOKE',
    -2, 'DEFINE', -2, 'INVOKE',
    98, 'INVOKE',
    exp48, 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const unl = pushes([rZcB, rLeafB, outEvalsB, chalsB, prodProg.blobs.air, new Uint8Array(4000)]);
  const r = runKernel(lock, unl);
  console.log(`  [PASS] L1_PLONK_AIR stress (${label.padEnd(13)}) : bit-exact (op=${r.opCost.toLocaleString()})`);
}

// 1c. FOLD_T0_BASE_K3 unit test (random + worst-case P-1)
for (const [label, vals, a0, a1, a2, leafIdx] of [
  ['normal', [11n, 22n, 33n, 44n, 55n, 66n, 77n, 88n], [3n, 5n, 7n], [11n, 13n, 17n], [19n, 23n, 29n], 12345],
  ['P-1',    Array(8).fill(P - 1n), [P - 1n, P - 1n, P - 1n], [P - 1n, P - 1n, P - 1n], [P - 1n, P - 1n, P - 1n], (1 << 25) - 1],
]) {
  const leaf64 = Uint8Array.from(Buffer.concat(vals.map(u64le)));
  const ybi = fPow(W28_INV, leafIdx);
  const expFold = foldLeafBaseK3PlonkJS(leaf64, leafIdx, [a0, a1, a2]);
  const unl = pushes([encodeEF(a0), encodeEF(a1), encodeEF(a2), leaf64, u64le(ybi), testCoreRaw]);
  const lock2 = asm(
    -1, 'DEFINE', -1, 'INVOKE',
    4, 'ROLL', idOf(FN_M21.UNP_EF), 'INVOKE', 136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD',
    4, 'ROLL', idOf(FN_M21.UNP_EF), 'INVOKE', 136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD',
    4, 'ROLL', idOf(FN_M21.UNP_EF), 'INVOKE', idOf(FN_M21.COLSK), 'INVOKE',
    6, 'ROLL', 6, 'ROLL', Uint8Array.of(0), 'CAT', 'BIN2NUM',
    idOf(55), 'INVOKE',
    idOf(FN_M21.CANON17), 'INVOKE',
    INV_8, 'MUL', idOf(FN_M21.CANON17), 'INVOKE',
    idOf(HFN_M21.PK17_TO_24), 'INVOKE',
    encodeEF(expFold), 'EQUALVERIFY',
    '2DROP', '2DROP', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const r = runKernel(lock2, unl);
  console.log(`  [PASS] FOLD_T0_BASE_K3 (${label.padEnd(6)})      : bit-exact (op=${r.opCost.toLocaleString()})`);
}

// 1c-bis. UNP_PK_CANON (used for sigma_shift_pre and GKR values): accepts limbs up to P-1, refuses P
for (let limb = 0; limb < 3; limb++) {
  for (const [v, ok] of [[P - 1n, true], [P, false]]) {
    const enc = Uint8Array.from(Buffer.concat([0, 1, 2].map((i) => u64le(i === limb ? v : 5n))));
    const lock = asm(-1, 'DEFINE', -1, 'INVOKE', idOf(HFN_M21.UNP_PK_CANON), 'INVOKE', 'DROP', 'DEPTH', 'NOT', 'VERIFY', 1);
    for (const vm of ['bchStdPatched', 'bchConsPatched']) {
      const r = evaluate(vm, lock, pushes([enc, testCoreRaw]));
      assert.equal(r.accepted, ok, `UNP_PK_CANON limb ${limb} = ${v}: ${r.error}`);
    }
  }
}
console.log('  [PASS] UNP_PK_CANON                : accepts P-1, refuses P, on each limb');

// 1d. EVAL_W0_PLONK + PACK_FP_128 + FINAL_EVAL_128(looped8) + GKR4(logLeaves=15) on real fib_prod proof!
const fibProdProof = fs.readFileSync(path.join(FIXTURES_DIR, 'fib_prod', 'outer_proof.bin'));
const fibProdPub = fs.readFileSync(path.join(FIXTURES_DIR, 'fib_prod', 'pub_stmt.bin'));
const fibParsed = parseOuterPlonkProof(fibProdProof, fromHex(RT_PRE_PROD_HEX), fibProdPub, PLONK_PROD_CFG);

{
  const expW0 = evalW0PlonkJS(fibParsed.zFull, fibParsed.rZc, fibParsed.rSh, fibParsed.gammaCol, fibParsed.betaSh, fibParsed.eta);
  const lock = asm(
    -1, 'DEFINE', -1, 'INVOKE',
    idOf(FN_M21.EVAL_W0_M21), 'INVOKE',
    idOf(FN_M21.PK_EF), 'INVOKE',
    encodeEF(expW0), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const unl = pushes([
    Uint8Array.from(Buffer.concat(fibParsed.zFull.map(encodeEF))),
    Uint8Array.from(Buffer.concat(fibParsed.rZc.map(encodeEF))),
    Uint8Array.from(Buffer.concat(fibParsed.rSh.map(encodeEF))),
    encodeEF(fibParsed.gammaCol),
    encodeEF(fibParsed.betaSh),
    encodeEF(fibParsed.eta),
    testCoreRaw,
  ]);
  const r = runKernel(lock, unl);
  console.log(`  [PASS] EVAL_W0_PLONK (fib_prod)    : bit-exact (op=${r.opCost.toLocaleString()})`);
}

{
  const u = 12345678901234567n % P;
  const {val: expFinVal, uPow127: expUPow127} = evalFinalPoly128RevJS(fibParsed.aFinal, u);
  const lock = asm(
    -1, 'DEFINE', -1, 'INVOKE',
    idOf(FN_M21.PACK_FP), 'INVOKE',
    128, 'ROLL', Uint8Array.of(0), 'CAT', 'BIN2NUM',
    idOf(FN_M21.FINAL_EVAL), 'INVOKE',
    idOf(FN_M21.PK_EF), 'INVOKE', encodeEF(expFinVal), 'EQUALVERIFY',
    expUPow127, 'NUMEQUALVERIFY',
    128, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const unl = pushes([u64le(u), fibParsed.aFinalBytes, testCoreRaw]);
  const r = runKernel(lock, unl);
  console.log(`  [PASS] PACK_FP_128 + FINAL_EVAL_128: bit-exact (op=${r.opCost.toLocaleString()})`);
}

{
  const initSt = sha256(sha256(domainHeaderPlonk(PLONK_PROD_CFG)), Uint8Array.of(0), fromHex(RT_PRE_PROD_HEX));
  const stGkrInit = sha256(initSt, Uint8Array.of(0), fibParsed.rtW);
  const expGkr = Uint8Array.from(Buffer.concat([
    fibParsed.gkrV.stFinal, fibParsed.gkrV.rLeafBytes, fibParsed.gkrV.finalClaimBytes, fibParsed.gkrV.lamFinalBytes,
  ]));
  const lock = asm(
    'DROP',
    testCoreRaw, -1, 'DEFINE', -1, 'INVOKE',
    -2, 'DEFINE', -2, 'INVOKE',
    GFN.GKR4_VERIFY, 'INVOKE',
    'CAT', 'CAT', 'CAT', expGkr, 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const unl = pushes([stGkrInit, fibProdPub, fibParsed.gkr4Bytes, prodProg.blobs.gkr4, new Uint8Array(1200)]);
  const r = runKernel(lock, unl);
  console.log(`  [PASS] GKR4(logLeaves=15, fib_prod): bit-exact (op=${r.opCost.toLocaleString()})`);
}

// =========================================================================
// 2. FULL 4-VM E2E REAL-PROOF MATRIX (ALL 4 RUST PROOFS + LIVE CASHTOKEN CTX!)
// =========================================================================
console.log('\n========================================================================');
console.log('[2/3] FULL 4-VM E2E REAL-PROOF MATRIX (bchStdPatched, bchConsPatched, bchStd, bchCons)');
console.log('========================================================================');
assert.equal(hasPatchedLibauth, true, 'Patched libauth VMs must be available!');

const ALL_4_VMS = ['bchStdPatched', 'bchConsPatched', 'bchStd', 'bchCons'];
const liveOutputs = [{
  lockingBytecode: fromHex('76a91411223344556677889900aabbccddeeff1122334488ac'),
  valueSatoshis: 190_000n,
  token: {
    amount: 42_000_000n,
    category: new Uint8Array(32).fill(0x5a),
    nft: {
      capability: 'mutable',
      commitment: fromHex('deadbeefcafebabe01020304'),
    },
  },
}];
const liveCtx = ctxOf(liveOutputs);
const liveCtxBytesHex = hex(liveCtx.bytes);

// Check/generate cached live CashToken-CTX dev8 proof so we test 100% unmodified ctxCode() + all 7 CTX tampers!
const liveFixture = path.join(FIXTURES_DIR, 'fib_dev8_live_ctx');
const liveProofDir = hex(fs.readFileSync(path.join(liveFixture, 'pub_stmt.bin')).subarray(96, 128)) === liveCtxBytesHex
  ? liveFixture
  : path.join(os.tmpdir(), `l1plonk-test-live-ctx-${liveCtxBytesHex.slice(0, 12)}`);
if (!fs.existsSync(path.join(liveProofDir, 'outer_proof.bin')) ||
    hex(fs.readFileSync(path.join(liveProofDir, 'pub_stmt.bin')).subarray(96, 128)) !== liveCtxBytesHex) {
  fs.mkdirSync(liveProofDir, {recursive: true});
  console.log(`  Generating cached live CashToken-CTX dev8 proof -> ${liveProofDir}...`);
  execFileSync(PROVER_BIN, [
    'prove-1hop', '--program', 'fib', '--pow', 'dev8', '--ctx', liveCtxBytesHex, '--out', liveProofDir,
  ], {stdio: 'pipe'});
}

const e2eCases = [
  ...fixtureSpecs.map(([name, cfg, progHash]) => ({
    name,
    dir: path.join(FIXTURES_DIR, name),
    cfg,
    progHash,
    liveCtx: false,
  })),
  {
    name: 'fib_dev8_LIVE_TOKEN_CTX',
    dir: liveProofDir,
    cfg: PLONK_DEV8_CFG,
    progHash: PROG_HASH_FIB_HEX,
    liveCtx: true,
  },
  {
    name: 'sha256_3b_prod',
    dir: path.join(FIXTURES_DIR, 'sha256_3b_prod'),
    cfg: PLONK_PROD_CFG,
    progHash: PROG_HASH_3B_HEX.sha256,
    rtPre: RT_PRE_3B_PROD_HEX,
    liveCtx: false,
  },
];

let totalVmChecks = 0;
let builtFibProd = null;
let builtRollupProd = null;
let builtLiveCtx = null;
let built3b = null;

for (const tc of e2eCases) {
  const proof = fs.readFileSync(path.join(tc.dir, 'outer_proof.bin'));
  const pub = fs.readFileSync(path.join(tc.dir, 'pub_stmt.bin'));
  const prog = buildProgram(tc.cfg, {
    progHash: tc.progHash,
    ...(tc.rtPre ? {rtPre: tc.rtPre} : {}),
    ...(tc.liveCtx ? {} : {testStaticCtx: pub.subarray(96, 128)}),
  });
  const built = buildSpendTx(prog, proof, pub, liveOutputs);

  assert.ok(prog.locking.length <= 201, `${tc.name}: R=${prog.locking.length} B > 201 B`);
  assert.ok(built.txBytes <= 100_000, `${tc.name}: txBytes=${built.txBytes} B > 100,000 B`);
  for (let i = 0; i < N_INPUTS; i++) {
    assert.ok(built.unl[i].length <= 10_000, `${tc.name}: IN ${i} unl=${built.unl[i].length} B > 10,000 B`);
  }

  let maxOpPct = 0;
  let maxUnl = 0;
  let totalOp = 0;
  for (const vmName of ALL_4_VMS) {
    const res = evalTxAllInputs(vmName, built);
    for (let i = 0; i < N_INPUTS; i++) {
      assert.equal(res.perIn[i].accepted, true, `${tc.name} [${vmName}] IN ${i} (${INPUT_LABELS[i]}) FAILED: ${res.perIn[i].error}`);
      if (vmName === 'bchStdPatched') {
        const uLen = built.unl[i].length;
        const pct = (res.perIn[i].opCost / ((uLen + 41) * 800)) * 100;
        assert.ok(pct < 96.0, `${tc.name} IN ${i} op=${pct.toFixed(2)}% >= 96%`);
        maxOpPct = Math.max(maxOpPct, pct);
        maxUnl = Math.max(maxUnl, uLen);
        totalOp += res.perIn[i].opCost;
      }
    }
    totalVmChecks++;
  }
  console.log(
    `  [4/4 VMs PASS] ${tc.name.padEnd(24)} tx=${String(built.txBytes).padStart(6)} B  R=${prog.locking.length} B  blob1=${prog.codeCoreBlob.length} B  maxUnl=${maxUnl} B  maxOp=${maxOpPct.toFixed(2)}%  totalOp=${totalOp.toLocaleString()}`,
  );

  if (tc.name === 'fib_prod' || tc.name === 'rollup_prod') {
    const stdRes = evalTxAllInputs('bchStdPatched', built);
    for (let i = 0; i < N_INPUTS; i++) {
      const uLen = built.unl[i].length;
      const pct = (stdRes.perIn[i].opCost / ((uLen + 41) * 800)) * 100;
      console.log(`      IN ${String(i).padStart(2)} ${INPUT_LABELS[i].padEnd(15)} unl=${String(uLen).padStart(5)} B  op=${String(stdRes.perIn[i].opCost).padStart(7)} (${pct.toFixed(2).padStart(5)}%)  PASS`);
    }
  }
  if (tc.name === 'fib_prod') builtFibProd = {prog, built, proof, pub};
  if (tc.name === 'rollup_prod') builtRollupProd = {prog, built, proof, pub};
  if (tc.name === 'sha256_3b_prod') built3b = {prog, built, proof, pub};
  if (tc.name === 'fib_dev8_LIVE_TOKEN_CTX') builtLiveCtx = {prog, built, proof, pub};
}

// Verify production buildProgram(PLONK_PROD_CFG) with LIVE ctxCode() stays well below 96 KB!
{
  const liveProdBuilt = buildSpendTx(prodProgFib, builtFibProd.proof, builtFibProd.pub, liveOutputs);
  assert.ok(liveProdBuilt.txBytes <= 96_000, `LIVE-CTX prod tx ${liveProdBuilt.txBytes} B > 96,000 B!`);
  console.log(`  [SIZE CHECK]   fib_prod (LIVE ctxCode)    tx=${String(liveProdBuilt.txBytes).padStart(6)} B  R=${prodProgFib.locking.length} B  blob1=${prodProgFib.codeCoreBlob.length} B  blob_air=${prodProgFib.blobs.air.length} B (headroom=${100_000 - liveProdBuilt.txBytes} B)`);
}

// Optional pin of the whole public statement (program, entry point, exit code, input/output hash) in R
for (const [name, b, rtPre] of [['fib_prod', builtFibProd, undefined], ['sha256_3b_prod', built3b, RT_PRE_3B_PROD_HEX]]) {
  const stmt96 = Uint8Array.from(b.pub.subarray(0, 96));
  const opts = {progHash: stmt96.subarray(0, 40), ...(rtPre ? {rtPre} : {}), testStaticCtx: b.pub.subarray(96, 128)};
  const pinned = buildProgram(PLONK_PROD_CFG, {...opts, pinnedStatement: stmt96});
  assert.equal(hex(pinned.h0), hex(b.prog.h0), `${name}: pinning the statement must not change blob1`);
  assert.ok(pinned.locking.length <= 201, `${name}: pinned R=${pinned.locking.length} B > 201 B`);
  const tx = buildSpendTx(pinned, b.proof, b.pub, liveOutputs);
  for (const vm of ALL_4_VMS) assert.equal(evalTxAllInputs(vm, tx).accepted, true, `${name}: pinned statement refused on ${vm}`);
  // R pinned to other inputs/outputs, another entry point or another exit code must refuse this proof
  for (const off of [40, 48, 56, 95]) {
    const other = buildProgram(PLONK_PROD_CFG, {...opts, pinnedStatement: flipByte(stmt96, off)});
    const res = evalTxAllInputs('bchStdPatched', buildSpendTx(other, b.proof, b.pub, liveOutputs));
    assert.equal(res.accepted, false, `${name}: proof accepted for a different pinned statement (byte ${off})`);
  }
  console.log(`  [PASS] pinned statement (${name}): R=${pinned.locking.length} B, tx=${tx.txBytes} B, same blob1; 4 other statements refused`);
}
function flipByte(buf, i) {
  const out = Uint8Array.from(buf);
  out[i] ^= 1;
  return out;
}

// =========================================================================
// 3. COMPREHENSIVE ADVERSARIAL TAMPER SUITE (55 LIVE TAMPERS!)
// =========================================================================
console.log('\n========================================================================');
console.log('[3/3] ADVERSARIAL TAMPER SUITE (55 TAMPERS x bchStdPatched & bchConsPatched)');
console.log('========================================================================');

const flipBit = (buf, idx, mask = 1) => {
  const out = Uint8Array.from(buf);
  out[idx] ^= mask;
  return out;
};

function mutateItem(base, inIdx, itemIdx, fn) {
  const items = base.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  items[inIdx][itemIdx] = fn(items[inIdx][itemIdx]);
  const unl = items.map((its) => pushes(its));
  const transaction = {
    ...base.transaction,
    inputs: base.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: unl[i]})),
  };
  return {...base, items, unl, transaction};
}

function mutateOutputs(base, fn) {
  const outputs = fn(base.transaction.outputs.map((o) => ({
    ...o,
    lockingBytecode: Uint8Array.from(o.lockingBytecode),
    ...(o.token ? {
      token: {
        ...o.token,
        category: Uint8Array.from(o.token.category),
        ...(o.token.nft ? {nft: {...o.token.nft, commitment: Uint8Array.from(o.token.nft.commitment)}} : {}),
      },
    } : {}),
  })));
  return {...base, transaction: {...base.transaction, outputs}};
}

const offProd = headOffsetsPlonk(PLONK_PROD_CFG);
const pheadZcOff = offProd.rtWLen;                             // 32
const pheadShOff = pheadZcOff + offProd.zcLen;                 // 3,272
const pheadSigShOff = pheadShOff + 15 * 48;                    // 3,992
const pheadSigShPreOff = pheadSigShOff + 24;                   // 4,016
const pheadR0Off = pheadShOff + offProd.shLen;                 // 4,040
const pheadR0FoldPowOff = pheadR0Off + 5 * 48;                 // 4,280
const pheadRt1Off = pheadR0FoldPowOff + 8;                     // 4,288
const pheadYOod0Off = pheadRt1Off + 32;                        // 4,320
const pheadR1Off = pheadR0Off + offProd.r0Len;                 // 4,352
const pheadRt2Off = pheadR1Off + 4 * 48 + 8;                   // 4,552

const L = builtLiveCtx.built;
const F = builtFibProd.built;
const Rl = builtRollupProd.built;

const tampers = [
  // --- CTX Output Introspection (7 live CashToken NFT+FT tampers) ---
  {name: '01. CTX: output 0 value (+1 sat)', tx: mutateOutputs(L, (os) => { os[0].valueSatoshis += 1n; return os; })},
  {name: '02. CTX: CashToken category bit flip', tx: mutateOutputs(L, (os) => { os[0].token.category[0] ^= 1; return os; })},
  {name: '03. CTX: CashToken NFT capability (mutable->minting)', tx: mutateOutputs(L, (os) => { os[0].token.nft.capability = 'minting'; return os; })},
  {name: '04. CTX: CashToken NFT commitment bit flip', tx: mutateOutputs(L, (os) => { os[0].token.nft.commitment[0] ^= 1; return os; })},
  {name: '05. CTX: CashToken FT amount (+1)', tx: mutateOutputs(L, (os) => { os[0].token.amount += 1n; return os; })},
  {name: '06. CTX: output 0 locking bytecode bit flip', tx: mutateOutputs(L, (os) => { os[0].lockingBytecode[5] ^= 1; return os; })},
  {name: '07. CTX: extra dust output appended (TXOUTPUTCOUNT 1->2)', tx: mutateOutputs(L, (os) => [...os, {lockingBytecode: os[0].lockingBytecode, valueSatoshis: 1000n}])},

  // --- Cross-Program Fund-Guarding Pinning (2 REAL valid cross-ELF attacks!) ---
  {
    name: '07b. CROSS-PROGRAM: valid fib proof vs rollup-locked UTXOs',
    tx: (() => {
      // Lock UTXOs to rollup_transfer.elf's PROG_HASH_GL16 (with fib's static ctx for isolation),
      // and attempt to spend with a 100% VALID fibonacci.elf proof!
      const rollupLocked = buildProgram(PLONK_PROD_CFG, {
        progHash: PROG_HASH_ROLLUP_HEX,
        testStaticCtx: builtFibProd.pub.subarray(96, 128),
      });
      return buildSpendTx(rollupLocked, builtFibProd.proof, builtFibProd.pub, liveOutputs, {allowProgHashMismatch: true});
    })(),
  },
  {
    name: '07c. CROSS-PROGRAM: valid rollup proof vs fib-locked UTXOs',
    tx: (() => {
      const fibLocked = buildProgram(PLONK_PROD_CFG, {
        progHash: PROG_HASH_FIB_HEX,
        testStaticCtx: builtRollupProd.pub.subarray(96, 128),
      });
      return buildSpendTx(fibLocked, builtRollupProd.proof, builtRollupProd.pub, liveOutputs, {allowProgHashMismatch: true});
    })(),
  },

  // --- PubStmtBytes & exit_code == 0 (5 tampers on live fib_prod) ---
  {name: '08. PubStmt: PROG_HASH bit flip (byte 0, rejected in R!)', tx: mutateItem(F, 0, 0, (b) => flipBit(b, 0))},
  {name: '09. PubStmt: pc_init bit flip (byte 40)', tx: mutateItem(F, 0, 0, (b) => flipBit(b, 40))},
  {name: '10. PubStmt: exit_code != 0 (byte 48, rejected in IN0+2+3)', tx: mutateItem(F, 0, 0, (b) => flipBit(b, 48))},
  {name: '11. PubStmt: pub_in/pub_out/io_hash bit flip (byte 64)', tx: mutateItem(F, 0, 0, (b) => flipBit(b, 64))},

  // --- Code Blobs & Roots (8 tampers) ---
  {name: '12. blob1 (CODE_CORE) bit flip', tx: mutateItem(F, 1, 0, (b) => flipBit(b, 12))},
  {name: '13. blob_gkr4 bit flip', tx: mutateItem(F, 2, 0, (b) => flipBit(b, 12))},
  {name: '14. blob_air bit flip', tx: mutateItem(F, 3, 0, (b) => flipBit(b, 12))},
  {
    name: '15. RT_PRE mismatch (wrong hardcoded RT_PRE in R)',
    tx: (() => {
      const badRtPre = flipBit(fromHex(RT_PRE_PROD_HEX), 0);
      const badProg = buildProgram(PLONK_PROD_CFG, {
        progHash: PROG_HASH_FIB_HEX, rtPre: badRtPre, testStaticCtx: builtFibProd.pub.subarray(96, 128),
      });
      return {
        ...F,
        sourceOutputs: F.sourceOutputs.map((so) => ({...so, lockingBytecode: badProg.locking})),
      };
    })(),
  },
  {
    name: '15b. RT_PRE mismatch (matching blob1 -> Merkle/transcript reject)',
    tx: (() => {
      const badRtPre = flipBit(fromHex(RT_PRE_PROD_HEX), 0);
      const badProg = buildProgram(PLONK_PROD_CFG, {
        progHash: PROG_HASH_FIB_HEX, rtPre: badRtPre, testStaticCtx: builtFibProd.pub.subarray(96, 128),
      });
      const m = mutateItem(F, 1, 0, () => badProg.codeCoreBlob);
      return {
        ...m,
        sourceOutputs: m.sourceOutputs.map((so) => ({...so, lockingBytecode: badProg.locking})),
      };
    })(),
  },
  {name: '16. rt_w bit flip (proofHead)', tx: mutateItem(F, 0, 1, (b) => flipBit(b, 0))},
  {name: '17. rt1 bit flip (proofHead)', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadRt1Off))},
  {name: '18. rt2 bit flip (proofHead)', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadRt2Off))},

  // --- GKR4 LogUp (4 tampers) ---
  {name: '19. GKR4: root/layer-0 bit flip (byte 0)', tx: mutateItem(F, 2, 1, (b) => flipBit(b, 0))},
  {name: '20. GKR4: inv_den0 / SC coeff bit flip (byte 1200)', tx: mutateItem(F, 2, 1, (b) => flipBit(b, 1200))},
  {name: '21. GKR4: child p_j/q_j bit flip (last 24 B)', tx: mutateItem(F, 2, 1, (b) => flipBit(b, b.length - 16))},
  {
    name: '22. GKR4: non-canonical u64le limb >= P (0xFF..FF)',
    tx: mutateItem(F, 2, 1, (b) => { const c = Uint8Array.from(b); c.fill(0xff, 0, 8); return c; }),
  },

  // --- Zerocheck, AIR outEvals, Shift SC (7 tampers) ---
  {name: '23. Zerocheck SC coeff bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadZcOff + 8))},
  {name: '24. outEvals: w_eval bit flip', tx: mutateItem(F, 3, 1, (b) => flipBit(b, 0))},
  {name: '25. outEvals: p_eval bit flip', tx: mutateItem(F, 3, 1, (b) => flipBit(b, 32 * 24))},
  {name: '26. outEvals: w_next_eval bit flip', tx: mutateItem(F, 3, 1, (b) => flipBit(b, 40 * 24))},
  {name: '27. Shift SC coeff bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadShOff + 8))},
  {name: '28. sigma_shift bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadSigShOff))},
  {name: '29. sigma_shift_pre bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadSigShPreOff))},

  // --- WHIR Fold, PoW, OOD, a_final, & All 4 Unsharded Merkle Trees (12 tampers) ---
  {name: '30. WHIR R0 fold SC coeff bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadR0Off + 4))},
  {name: '31. WHIR R0 fold PoW nonce bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadR0FoldPowOff))},
  {name: '32. WHIR y_ood_0 bit flip', tx: mutateItem(F, 0, 1, (b) => flipBit(b, pheadYOod0Off))},
  {name: '33. a_final polynomial coeff bit flip', tx: mutateItem(F, 3, 3, (b) => flipBit(b, 0))},
  {name: '34. Tree_w leaf bit flip (IN 5 push 2)', tx: mutateItem(F, 5, 2, (b) => flipBit(b, 0))},
  {name: '35. Tree_w Merkle sibling A bit flip (IN 4 push 2)', tx: mutateItem(F, 4, 2, (b) => flipBit(b, 0))},
  {name: '35b. Tree_w Merkle sibling B bit flip (IN 5 push 1)', tx: mutateItem(F, 5, 1, (b) => flipBit(b, 0))},
  {name: '36. Tree_pre leaf bit flip (IN 1 push 2)', tx: mutateItem(F, 1, 2, (b) => flipBit(b, 0))},
  {name: '37. Tree_pre Merkle sibling A bit flip (IN 7 push 2)', tx: mutateItem(F, 7, 2, (b) => flipBit(b, 0))},
  {name: '37b. Tree_pre Merkle sibling B bit flip (IN 9 push 1)', tx: mutateItem(F, 9, 1, (b) => flipBit(b, 0))},
  {name: '38. Tree1 leaf bit flip (IN 7 push 3)', tx: mutateItem(F, 7, 3, (b) => flipBit(b, 0))},
  {name: '39. Tree1 Merkle sibling A bit flip (IN 6 push 2)', tx: mutateItem(F, 6, 2, (b) => flipBit(b, 0))},
  {name: '39b. Tree1 Merkle sibling B bit flip (IN 8 push 2)', tx: mutateItem(F, 8, 2, (b) => flipBit(b, 0))},
  {name: '40. Tree2 leaf bit flip (IN 9 push 2)', tx: mutateItem(F, 9, 2, (b) => flipBit(b, 0))},
  {name: '41. Tree2 Merkle sibling bit flip (IN 8 push 1)', tx: mutateItem(F, 8, 1, (b) => flipBit(b, 0))},

  // --- Partial Sums, Zero-Pad Malleability, DEPTH, & TXINPUTCOUNT (10 tampers) ---
  {name: '42. AUX_OUT partial sum bit flip (IN 1 push 1)', tx: mutateItem(F, 1, 1, (b) => flipBit(b, 0))},
  {name: '43. GKR_OUT bit flip (IN 2 push 2)', tx: mutateItem(F, 2, 2, (b) => flipBit(b, 0))},
  {name: '44. AIR_OUT bit flip (IN 3 push 2)', tx: mutateItem(F, 3, 2, (b) => flipBit(b, 0))},
  {name: '45. OUT48 partial sum bit flip (IN 4 push 0)', tx: mutateItem(F, 4, 0, (b) => flipBit(b, 0))},
  {name: '46. OUT24 partial sum bit flip (IN 9 push 0)', tx: mutateItem(F, 9, 0, (b) => flipBit(b, 0))},
  {name: '47. Zero-pad byte malleability (IN 5 sibs_w_B tail)', tx: mutateItem(F, 5, 1, (b) => flipBit(b, b.length - 1))},
  {name: '47b. Zero-pad byte malleability (IN 9 sibs_pre_B tail)', tx: mutateItem(F, 9, 1, (b) => flipBit(b, b.length - 1))},
  {
    name: '48. Extra push / DEPTH malleability (IN 1)',
    tx: (() => {
      const items = F.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
      items[1].push(Uint8Array.of(0));
      const unl = items.map((its) => pushes(its));
      const transaction = {...F.transaction, inputs: F.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: unl[i]}))};
      return {...F, items, unl, transaction};
    })(),
  },
  {
    name: `49. TXINPUTCOUNT != ${N_INPUTS} (extra input appended)`,
    tx: (() => {
      const extraIn = {
        outpointTransactionHash: new Uint8Array(32).fill(0x99),
        outpointIndex: 0,
        sequenceNumber: 0,
        unlockingBytecode: Uint8Array.of(0x51),
      };
      const extraSo = {lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n};
      return {
        ...F,
        sourceOutputs: [...F.sourceOutputs, extraSo],
        transaction: {...F.transaction, inputs: [...F.transaction.inputs, extraIn]},
      };
    })(),
  },
];

let rejectedCount = 0;
for (const tc of tampers) {
  const rStd = evalTxAllInputs('bchStdPatched', tc.tx);
  const rCons = evalTxAllInputs('bchConsPatched', tc.tx);
  assert.equal(rStd.accepted, false, `SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED on bchStdPatched!`);
  assert.equal(rCons.accepted, false, `SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED on bchConsPatched!`);
  const failedIns = rStd.perIn.map((r, i) => (r.accepted ? null : `IN${i}`)).filter(Boolean).join(',');
  rejectedCount++;
  console.log(`  [REJECTED] ${tc.name.padEnd(58)} -> ${failedIns}`);
}

// Stage 3B: change one byte in every pushed item of every input
let items3b = 0;
for (let i = 0; i < N_INPUTS; i++) {
  for (let j = 0; j < built3b.built.items[i].length; j++) {
    const tx = mutateItem(built3b.built, i, j, (b) => flipBit(b, b.length >> 1));
    for (const vm of ['bchStdPatched', 'bchConsPatched']) {
      assert.equal(evalTxAllInputs(vm, tx).accepted, false, `Stage 3B: changed item accepted (IN ${i} push ${j}) on ${vm}`);
    }
    items3b++;
  }
}
console.log(`  [REJECTED] Stage 3B: ${items3b}/${items3b} pushed items, one changed byte each`);

// Wave C: Pattern A (+13 B) Stateful Vault CashToken NFT Commitment Binding (`{bindNftCommitment: true}`)
{
  const progNft = buildProgram(PLONK_PROD_CFG, {
    progHash: PROG_HASH_FIB_HEX,
    rtPre: RT_PRE_PROD_HEX,
    bindNftCommitment: true,
    testStaticCtx: builtFibProd.pub.subarray(96, 128),
  });
  assert.equal(progNft.locking.length, 133, `Expected 133 B R with bindNftCommitment=true (got ${progNft.locking.length})`);
  const ioHash40 = builtFibProd.pub.subarray(56, 96);
  const builtNft = buildSpendTx(progNft, builtFibProd.proof, builtFibProd.pub, builtFibProd.built.transaction.outputs, {
    vaultNftCommitment: ioHash40,
  });
  for (const vm of ALL_4_VMS) {
    const r = evalTxAllInputs(vm, builtNft);
    assert.equal(r.accepted, true, `bindNftCommitment honest tx FAILED on ${vm}`);
  }
  const badNftCommit = {
    ...builtNft,
    sourceOutputs: builtNft.sourceOutputs.map((so, i) => (
      i === 0 ? {...so, token: {...so.token, nft: {...so.token.nft, commitment: flipBit(ioHash40, 0)}}} : so
    )),
  };
  for (const vm of ['bchStdPatched', 'bchConsPatched']) {
    assert.equal(evalTxAllInputs(vm, badNftCommit).accepted, false, `bindNftCommitment 1-bit tamper ACCEPTED on ${vm}!`);
  }
  console.log(`  [PASS NFT-BIND] {bindNftCommitment: true} R=${progNft.locking.length} B (+13 B <= 201 B): 4/4 VMs PASS + 1-bit commitment tamper REJECTED!`);
}

console.log('\n========================================================================');
console.log(`ALL L1_PLONK TESTS PASSED!`);
console.log(`  Kernels : 100% bit-exact parity (4/4 Rust vectors + 3 stress + K3/W0/FIN128/GKR4)`);
console.log(`  4-VM E2E: ${totalVmChecks}/${e2eCases.length * ALL_4_VMS.length} VM-runs PASS (${e2eCases.length} real proofs x 4 VMs)`);
console.log(`  Tampers : ${rejectedCount}/${tampers.length} REJECTED on BOTH bchStdPatched & bchConsPatched (incl. 2/2 CROSS-PROGRAM!)`);
console.log('========================================================================');
