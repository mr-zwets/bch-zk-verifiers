// End-to-End `bch-spec` (`100 KB` Per-Input Script Limit) Measurement & Adversarial Test Suite
// for Stage 3 (`REC3-RV32IM-v1`) on Patched `@bitauth/libauth` `createVirtualMachineBchSpec(false)`.
//
// Evaluates BOTH `rollup_transfer.elf` and `fibonacci.elf` (`--prod --token`, 128.63-bit conservative
// `[BCIKS20]` Johnson soundness), writes `onchain/out/R_bchspec.hex`, reports exact `txBytes`,
// `N_INPUTS`, `R_bchspec` bytes, per-input unlocking bytes, `0 B` dummy padding, `0 B` malleability,
// per-input & total `opCost` vs BOTH `bch-spec` (`base = 10,000`) AND `TXv5-as-written` (`base = 41`),
// `hashIters`, and runs 12 adversarial tampers (100% REJECTED on `createVirtualMachineBchSpec(false)`).
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {
  bigIntToVmNumber, decodeAuthenticationInstructions, authenticationInstructionIsMalformed,
  encodeAuthenticationInstruction, encodeDataPush, encodeTransaction, hash160,
  hashTransactionUiOrder, secp256k1, sha256 as libSha256,
} from '@bitauth/libauth';
import {
  buildBchSpecProgram, buildBchSpecSpendTx, BCHSPEC_N_INPUTS, AUX_OFF,
  T0_SIB_PAD_TARGET, T1_SIB_PAD_TARGET, T2_SIB_PAD_TARGET,
} from './tx-bchspec.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {pushes} from './lib/asm.mjs';
import {PROD_POW_CFG} from './lib/js_ref.mjs';
import {INNER_PROD_CFG} from './lib/outer_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/recursive-rv32im-prover');
const R_OUT_PATH = path.resolve(__dirname, 'out/R_bchspec.hex');

// Load patched `@bitauth/libauth` (charges OP_DEFINE body bytes as in stock BCHN 29.1.0)
const PATCHED_PATH = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/node_modules/@bitauth/libauth/build/index.js';
if (!fs.existsSync(PATCHED_PATH)) {
  throw new Error(`Patched @bitauth/libauth not found at ${PATCHED_PATH}`);
}
const patchedLibauth = await import(PATCHED_PATH);
const vmSpecCons = patchedLibauth.createVirtualMachineBchSpec(false);
const vmSpecStd  = patchedLibauth.createVirtualMachineBchSpec(true);
const vmLoose    = patchedLibauth.createVirtualMachine(
  patchedLibauth.createInstructionSetBch2026(false, {
    consensus: {
      ...patchedLibauth.ConsensusBch2025,
      baseInstructionCost: 100,
      maximumFunctionIdentifierLength: 7,
      maximumMemorySlots: 1000,
      maximumStandardLockingBytecodeLength: -1,
      maximumStandardUnlockingBytecodeLength: Number.MAX_SAFE_INTEGER,
      maximumTokenCommitmentLength: 128,
      operationCostBudgetPerByte: Number.MAX_SAFE_INTEGER,
      maximumStackItemLength: 100_000,
      maximumVmNumberByteLength: 100_000,
      maximumStackDepth: 1000,
      maximumControlStackDepth: 100,
      maximumBytecodeLength: 100_000,
      maximumOperationCount: Number.MAX_SAFE_INTEGER,
      hashDigestIterationsPerByteStandard: Number.MAX_SAFE_INTEGER,
      hashDigestIterationsPerByteNonstandard: Number.MAX_SAFE_INTEGER,
    },
    ripemd160: patchedLibauth.ripemd160,
    secp256k1: patchedLibauth.secp256k1,
    sha1: patchedLibauth.sha1,
    sha256: patchedLibauth.sha256,
  }),
);

// Guard: verify patched OP_DEFINE body charge on bch-spec VM!
{
  const opCostFor = (k) => {
    const prog = patchedLibauth.createTestAuthenticationProgramBch({
      lockingBytecode: patchedLibauth.flattenBinArray([
        encodeDataPush(new Uint8Array(k).fill(0x61)),
        Uint8Array.of(0x51, 0x89, 0x51),
      ]),
      unlockingBytecode: Uint8Array.of(),
      valueSatoshis: 1000n,
    });
    const st = vmSpecCons.evaluate(prog);
    if (st.error) throw new Error(`OP_DEFINE guard failed: ${st.error}`);
    return st.metrics.operationCost;
  };
  const diff = opCostFor(200) - opCostFor(100);
  if (diff !== 200) throw new Error(`Patched OP_DEFINE guard failed: expected 200, got ${diff}`);
}

const LABELS = [
  'HEAD+WHIR+W0+CHK_IC+P3_P/1/2',
  'CORE+RV32+INPUB+T+H64+H32',
  'P2bc(PRE_EQ8/W/SP+ROM0/1+INIT)',
  'P0a+P0b+P1a+P1b+P2a',
  'P3b(P3_5+P3_6+P3_7+P3_8)',
  'P3_3+P3_4+TREE-2(13)',
  'TREE-0(23)+TREE-1(16)',
];

const utf8 = (s) => new TextEncoder().encode(s);
const cat = (...a) => Uint8Array.from(a.flatMap((x) => [...x]));
const bytesToHex = (b) => Buffer.from(b).toString('hex');
const hexToBytes = (h) => Uint8Array.from(Buffer.from(h, 'hex'));

const scriptNum = (n) => (
  n === 0 ? Uint8Array.of(0)
    : n <= 16 ? Uint8Array.of(0x50 + n)
      : encodeDataPush(bigIntToVmNumber(BigInt(n)))
);
const subsidy = (h) => 5_000_000_000n >> BigInt(Math.floor(h / 150));

// Deterministic outputs matching node-smoke.mjs / test-tx.mjs so PROD proof caches are reused!
const RIG_KEY = libSha256.hash(utf8('recursive-rv32im node-smoke rig key v1'));
const RIG_PUBKEY = secp256k1.derivePublicKeyCompressed(RIG_KEY);
const RIG_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RIG_PUBKEY), Uint8Array.of(0x88, 0xac));
const RECIPIENT_KEY = libSha256.hash(utf8('recursive-rv32im node-smoke recipient v1'));
const RECIPIENT_PUBKEY = secp256k1.derivePublicKeyCompressed(RECIPIENT_KEY);
const RECIPIENT_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RECIPIENT_PUBKEY), Uint8Array.of(0x88, 0xac));
const COINBASE_TAG = utf8('recursive-rv32im-smoke');
const rigCoinbase = (h) => encodeTransaction({
  version: 2, locktime: 0,
  inputs: [{
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: 0xffffffff,
    sequenceNumber: 0xffffffff,
    unlockingBytecode: cat(scriptNum(h), encodeDataPush(COINBASE_TAG)),
  }],
  outputs: [{lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h)}],
});
const RIG_CATEGORY = hashTransactionUiOrder(rigCoinbase(1));

function make1OutTokenOutputs() {
  return [{
    lockingBytecode: RECIPIENT_LOCKING,
    valueSatoshis: 190_000n,
    token: {
      amount: 42_000_000n,
      category: RIG_CATEGORY,
      nft: {capability: 'mutable', commitment: hexToBytes('deadbeefcafebabe01020304')},
    },
  }];
}

function loadOrProve(program, outputs) {
  const ctx = ctxOf(outputs);
  const candidates = [
    path.join(os.tmpdir(), `rec3-smoke-${program}-prod-token-${ctx.hex.slice(0, 12)}`),
    path.join(os.tmpdir(), `rec3_${program}_prod`),
  ];
  for (const dir of candidates) {
    if (fs.existsSync(path.join(dir, 'outer_proof.bin')) && fs.existsSync(path.join(dir, 'ctx32.bin'))) {
      if (bytesToHex(fs.readFileSync(path.join(dir, 'ctx32.bin'))) === bytesToHex(ctx.bytes)) {
        return {
          proofBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'outer_proof.bin'))),
          pubStmtBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'pub_stmt.bin'))),
          innerChalBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'inner_chal.bin'))),
          dir,
          cached: true,
        };
      }
    }
  }
  const dir = candidates[0];
  fs.mkdirSync(dir, {recursive: true});
  console.log(`  [prover] Generating ${program} (prod, ctx=${ctx.hex.slice(0, 12)}...) -> ${dir}`);
  execFileSync(PROVER_BIN, [
    'prove-recursive', '--program', program, '--pow', 'prod', '--ctx', ctx.hex, '--out', dir,
  ], {stdio: 'inherit'});
  return {
    proofBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'outer_proof.bin'))),
    pubStmtBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'pub_stmt.bin'))),
    innerChalBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'inner_chal.bin'))),
    dir,
    cached: false,
  };
}

// Same zero-pad detector as zk-verifier-bench/src/harness/benchmark.ts!
function zeroPadBytes(script) {
  let total = 0;
  for (const ins of decodeAuthenticationInstructions(script)) {
    if (authenticationInstructionIsMalformed(ins) || !('data' in ins)) continue;
    const data = ins.data;
    if (data.length === 0 || data.some((b) => b !== 0)) continue;
    total += encodeAuthenticationInstruction(ins).length;
  }
  return total;
}

function evalInput(vm, tx, i) {
  const st = vm.evaluate({
    inputIndex: i,
    sourceOutputs: tx.sourceOutputs,
    transaction: tx.transaction,
  });
  const top = st.stack[st.stack.length - 1];
  const accepted = st.error === undefined && st.stack.length === 1 && top?.length === 1 && top[0] === 1;
  return {
    accepted,
    error: st.error,
    opCost: st.metrics.operationCost,
    instr: st.metrics.evaluatedInstructionCount,
    iters: st.metrics.hashDigestIterations,
    stackLen: st.stack.length,
  };
}

function evaluateAllInputs(tx, label) {
  console.log(`\n=== ${label} ===`);
  console.log(`  txBytes=${tx.txBytes.toLocaleString('en-US')} B | N_INPUTS=${tx.transaction.inputs.length} | R_bchspec=${tx.sourceOutputs[0].lockingBytecode.length} B`);
  let totalUnl = 0, totalOp = 0, totalSpecBud = 0, totalTxv5Bud = 0, totalIters = 0, totalZeroPad = 0;
  let maxUnl = 0, maxSpecPct = 0, maxTxv5Pct = 0;
  let allSpecConsPass = true, allSpecStdPass = true, allTxv5Pass = true;
  const rows = [];

  for (let i = 0; i < tx.transaction.inputs.length; i++) {
    const u = tx.transaction.inputs[i].unlockingBytecode;
    const uLen = u.length;
    const zPad = zeroPadBytes(u);
    const rCons = evalInput(vmSpecCons, tx, i);
    const rStd  = evalInput(vmSpecStd, tx, i);
    const rDiag = rCons.accepted ? rCons : evalInput(vmLoose, tx, i);

    const specBud = (10_000 + uLen) * 800;
    const txv5Bud = (41 + uLen) * 800;
    const specHashBud = Math.floor((10_000 + uLen) * 3.5);
    const op = rDiag.opCost;
    const iters = rDiag.iters;
    const specPct = (100 * op) / specBud;
    const txv5Pct = (100 * op) / txv5Bud;
    const hashPct = (100 * iters) / specHashBud;

    if (!rCons.accepted) allSpecConsPass = false;
    if (!rStd.accepted) allSpecStdPass = false;
    if (op > txv5Bud) allTxv5Pass = false;

    totalUnl += uLen;
    totalOp += op;
    totalSpecBud += specBud;
    totalTxv5Bud += txv5Bud;
    totalIters += iters;
    totalZeroPad += zPad;
    if (uLen > maxUnl) maxUnl = uLen;
    if (specPct > maxSpecPct) maxSpecPct = specPct;
    if (txv5Pct > maxTxv5Pct) maxTxv5Pct = txv5Pct;

    rows.push({
      i, label: LABELS[i], uLen, zPad, op, iters,
      specBud, specPct, txv5Bud, txv5Pct, hashPct,
      consOk: rCons.accepted, stdOk: rStd.accepted, err: rCons.error ?? rDiag.error,
    });
    console.log(
      `  IN ${i} [${LABELS[i].padEnd(30)}] unl=${String(uLen).padStart(6)} B | ` +
      `op=${op.toLocaleString('en-US').padStart(10)} | ` +
      `bch-spec=${specPct.toFixed(2).padStart(6)}% | ` +
      `TXv5(41)=${txv5Pct.toFixed(2).padStart(6)}% | ` +
      `hash=${String(iters).padStart(5)} (${hashPct.toFixed(1)}%) | ` +
      `cons=${rCons.accepted ? 'PASS' : 'FAIL'} std=${rStd.accepted ? 'PASS' : 'FAIL'}` +
      (rCons.error ? ` [${rCons.error}]` : ''),
    );
  }
  const totSpecPct = (100 * totalOp) / totalSpecBud;
  const totTxv5Pct = (100 * totalOp) / totalTxv5Bud;
  const minTxv5FloorBytes = Math.ceil(totalOp / 800) - 41 * tx.transaction.inputs.length;
  console.log(
    `  TOTAL: unl=${totalUnl.toLocaleString('en-US')} B (max=${maxUnl.toLocaleString('en-US')} B <= 100,000 B) | ` +
    `zeroPad=${totalZeroPad} B | op=${totalOp.toLocaleString('en-US')} | ` +
    `bch-spec=${totSpecPct.toFixed(2)}% (max=${maxSpecPct.toFixed(2)}%) | ` +
    `TXv5(41)=${totTxv5Pct.toFixed(2)}% (max=${maxTxv5Pct.toFixed(2)}%, floor=${minTxv5FloorBytes.toLocaleString('en-US')} B) | ` +
    `hash=${totalIters}`,
  );
  const vCons = vmSpecCons.verify({sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
  const vStd  = vmSpecStd.verify({sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
  if (vCons !== true) allSpecConsPass = false;
  if (vStd !== true) allSpecStdPass = false;
  console.log(`  VERDICT: bch-spec(false)=${allSpecConsPass ? 'PASS' : 'FAIL'} (verify=${vCons}) | bch-spec(true)=${allSpecStdPass ? 'PASS' : 'FAIL'} (verify=${vStd}) | TXv5(41)=${allTxv5Pass ? 'PASS' : 'EXCEEDS_DENSITY_FLOOR'}`);
  return {
    rows, totalUnl, maxUnl, totalOp, totalSpecBud, totalTxv5Bud,
    totSpecPct, maxSpecPct, totTxv5Pct, maxTxv5Pct, totalIters, totalZeroPad,
    allSpecConsPass, allSpecStdPass, allTxv5Pass,
  };
}

function cloneTx(tx) {
  return {
    transaction: {
      ...tx.transaction,
      inputs: tx.transaction.inputs.map((inp) => ({
        ...inp,
        unlockingBytecode: Uint8Array.from(inp.unlockingBytecode),
      })),
      outputs: tx.transaction.outputs.map((o) => ({
        ...o,
        lockingBytecode: Uint8Array.from(o.lockingBytecode),
        ...(o.token ? {
          token: {
            ...o.token,
            category: Uint8Array.from(o.token.category),
            ...(o.token.nft ? {
              nft: {...o.token.nft, commitment: Uint8Array.from(o.token.nft.commitment)},
            } : {}),
          },
        } : {}),
      })),
    },
    sourceOutputs: tx.sourceOutputs.map((s) => ({...s})),
    items: tx.items.map((arr) => arr.map((b) => Uint8Array.from(b))),
  };
}

function rebuildUnl(c, inIdx) {
  c.transaction.inputs[inIdx].unlockingBytecode = pushes(c.items[inIdx]);
}

function txRejectedOnSpec(c) {
  for (let i = 0; i < c.transaction.inputs.length; i++) {
    const r = evalInput(vmSpecCons, c, i);
    if (!r.accepted) return {rejected: true, input: i, error: r.error ?? 'non-truthy stack'};
  }
  return {rejected: false};
}

function runTamperSuite(tx) {
  console.log('\n=== Adversarial Tamper Suite on createVirtualMachineBchSpec(false) ===');
  const tampers = [
    ['1. CTX output value (+1 sat)', (c) => { c.transaction.outputs[0].valueSatoshis += 1n; }],
    ['2. CashToken NFT commitment flip', (c) => { c.transaction.outputs[0].token.nft.commitment[0] ^= 1; }],
    ['3. PROG_HASH_GL16 flip (pubStmt[0])', (c) => { c.items[0][0][0] ^= 1; rebuildUnl(c, 0); }],
    ['4. pub_out flip (pubStmt[84])', (c) => { c.items[0][0][84] ^= 1; rebuildUnl(c, 0); }],
    ['5. code_core flip (IN 1)', (c) => { c.items[1][0][100] ^= 1; rebuildUnl(c, 1); }],
    ['6. INNER_CHAL flip (IN 0)', (c) => { c.items[0][5][16] ^= 1; rebuildUnl(c, 0); }],
    ['7. outEvals flip (IN 0)', (c) => { c.items[0][4][8] ^= 1; rebuildUnl(c, 0); }],
    ['8. Tree 0 Merkle sibling flip (IN 3)', (c) => { c.items[3][4][0] ^= 1; rebuildUnl(c, 3); }],
    ['9. Tree 0 trailing zero-pad byte flip (0 B malleability)', (c) => {
      c.items[3][4][T0_SIB_PAD_TARGET - 1] ^= 1; rebuildUnl(c, 3);
    }],
    ['10. Tree 1 trailing zero-pad byte flip (0 B malleability)', (c) => {
      c.items[3][5][T1_SIB_PAD_TARGET - 1] ^= 1; rebuildUnl(c, 3);
    }],
    ['11. Tree 2 Merkle sibling flip (IN 5)', (c) => { c.items[5][2][0] ^= 1; rebuildUnl(c, 5); }],
    ['12. Pinned blob_p0a flip (IN 3)', (c) => { c.items[3][0][10] ^= 1; rebuildUnl(c, 3); }],
    ['13. AUX p012a flip (IN 0)', (c) => { c.items[0][3][AUX_OFF.P012A] ^= 1; rebuildUnl(c, 0); }],
  ];
  let rejectedCount = 0;
  for (const [name, mutate] of tampers) {
    const c = cloneTx(tx);
    mutate(c);
    const res = txRejectedOnSpec(c);
    if (!res.rejected) {
      throw new Error(`TAMPER ACCEPTED (SECURITY FAILURE!): ${name}`);
    }
    rejectedCount++;
    console.log(`  REJECTED  ${name.padEnd(58)} (IN ${res.input}: ${res.error})`);
  }
  console.log(`  Tamper suite: ${rejectedCount}/${tampers.length} REJECTED on createVirtualMachineBchSpec(false)!`);
  return {rejected: rejectedCount, total: tampers.length};
}

// =========================================================================
// MAIN
// =========================================================================
console.log('=== Stage 3 (REC3-RV32IM-v1) bch-spec (100 KB) Single-Tx Verifier ===');
const prog = buildBchSpecProgram(PROD_POW_CFG, {innerCfg: INNER_PROD_CFG});
console.log(`Compiled R_bchspec: ${prog.locking.length} B (<= 201 B) | codeCoreBlob: ${prog.codeCoreBlob.length} B | N_INPUTS=${prog.nInputs} | h0=${bytesToHex(prog.h0)}`);

fs.mkdirSync(path.dirname(R_OUT_PATH), {recursive: true});
fs.writeFileSync(R_OUT_PATH, bytesToHex(prog.locking) + '\n');
console.log(`Wrote ${R_OUT_PATH} (${prog.locking.length} B)`);

const outputs = make1OutTokenOutputs();
const rollupFix = loadOrProve('rollup', outputs);
const fibFix    = loadOrProve('fib', outputs);

const rollupTx = buildBchSpecSpendTx(prog, rollupFix.proofBytes, rollupFix.pubStmtBytes, rollupFix.innerChalBytes, outputs);
const fibTx    = buildBchSpecSpendTx(prog, fibFix.proofBytes, fibFix.pubStmtBytes, fibFix.innerChalBytes, outputs);

const rollupRes = evaluateAllInputs(rollupTx, 'rollup_transfer.elf (--prod --token)');
const fibRes    = evaluateAllInputs(fibTx, 'fibonacci.elf (--prod --token)');

if (!rollupRes.allSpecConsPass || !fibRes.allSpecConsPass) {
  throw new Error('One or more inputs FAILED on createVirtualMachineBchSpec(false)!');
}
if (rollupRes.totalZeroPad !== 0 || fibRes.totalZeroPad !== 0) {
  throw new Error(`Non-zero dummy padding detected: rollup=${rollupRes.totalZeroPad}, fib=${fibRes.totalZeroPad}`);
}

runTamperSuite(rollupTx);
console.log('\nALL bch-spec VERIFICATION & ADVERSARIAL TESTS PASSED!');
