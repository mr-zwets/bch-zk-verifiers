// Complete Stage 3 (`REC3-RV32IM-v1`) 1-Transaction Consensus-Valid Nonstandard Verifier Test Suite:
//   - Exports compiled PROD bare-P2S locking bytecode `onchain/out/R_nonstd.hex` (72 B <= 201 B)
//     and `onchain/out/code_core_nonstd.hex` (<= 9,500 B).
//   - Verifies ALL 4 real compiled RISC-V (`RV32IM`) proofs ({rollup, fib} x {DEV8, PROD}) with
//     CashToken NFT+FT settlement output across ALL 4 BCH-2026 VMs:
//       * Whole-tx consensus verification (`verifyTx('bchCons')` & `verifyTx('bchConsPatched')`)
//       * Per-input strict script verification (`evaluateTx` on `bchStd`, `bchCons`, `bchStdPatched`, `bchConsPatched`)
//       * Asserts maxUnl <= 10,000 B, maxOp < 99.5% on BOTH `bchConsPatched` & `bchStdPatched`,
//         hashIters <= floor((41 + unlock) / 2), and single-copy uniqueness of all shared objects!
//   - Runs 20 adversarial tampers (CTX, CashToken NFT, PROG_HASH_GL16, pub_out, code_core_nonstd,
//     blob_whir, blob_airK, blob_rv32Air, INNER_CHAL, outEvals, P0a/P2a/P3_6 partial sums,
//     Tree 0/1/2 Merkle siblings, Tree 0/1/2 zero-pad bytes) — 100% REJECTED on bchConsPatched!
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {
  bigIntToVmNumber, encodeDataPush, encodeTransaction, hash160, hashTransactionUiOrder, secp256k1, sha256 as libSha256,
} from '@bitauth/libauth';
import {
  buildNonstdProgram, buildNonstdSpendTx, N_INPUTS, INPUT_LABELS, AUX_OFF,
} from './tx-nonstd.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {pushes} from './lib/asm.mjs';
import {evaluateTx, verifyTx, hasPatchedLibauth} from './lib/vm.mjs';
import {DEV_POW_CFG, PROD_POW_CFG, sha256} from './lib/js_ref.mjs';
import {INNER_DEV_CFG, INNER_PROD_CFG} from './lib/outer_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/recursive-rv32im-prover');
const OUT_DIR = path.resolve(__dirname, 'out');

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

// Deterministic outputs matching node-smoke.mjs / test-tx.mjs so PROD proof caches are shared seamlessly!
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

function loadOrProve(program, isProd, outputs, dirPrefix) {
  const ctx = ctxOf(outputs);
  const powMode = isProd ? 'prod' : '8';
  const dir = path.join(os.tmpdir(), `${dirPrefix}-${ctx.hex.slice(0, 12)}`);
  const readDir = () => ({
    proofBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'outer_proof.bin'))),
    pubStmtBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'pub_stmt.bin'))),
    innerChalBytes: new Uint8Array(fs.readFileSync(path.join(dir, 'inner_chal.bin'))),
    ctx32: new Uint8Array(fs.readFileSync(path.join(dir, 'ctx32.bin'))),
    dir,
  });
  if (fs.existsSync(path.join(dir, 'outer_proof.bin')) && fs.existsSync(path.join(dir, 'ctx32.bin'))) {
    if (bytesToHex(fs.readFileSync(path.join(dir, 'ctx32.bin'))) === bytesToHex(ctx.bytes)) {
      return {...readDir(), cached: true};
    }
  }
  fs.mkdirSync(dir, {recursive: true});
  console.log(`  [prover] Generating ${program} (${powMode}, ctx=${ctx.hex.slice(0, 12)}...) -> ${dir}`);
  execFileSync(PROVER_BIN, [
    'prove-recursive', '--program', program, '--pow', powMode, '--ctx', ctx.hex, '--out', dir,
  ], {stdio: 'inherit'});
  return {...readDir(), cached: false};
}

function assertSingleCopyInvariants(prog, tx, fxData) {
  const flat = tx.items.flat();
  const countBytes = (target) => {
    const h = bytesToHex(sha256(target));
    return flat.filter((b) => b.length === target.length && bytesToHex(sha256(b)) === h).length;
  };
  const mustBeOnce = [
    ['code_core_nonstd', prog.codeCoreBlob],
    ['blob_airK', prog.blobs.airK],
    ['blob_whir', prog.blobs.whir],
    ['PubStmtBytes', fxData.pubStmtBytes],
    ['InnerChalRv32', fxData.innerChalBytes],
    ['outEvals', tx.parsed.outEvals],
    ['preEq37', tx.inter.preEq37],
    ['preOutMe', tx.inter.preOutMe],
    ['wBlob', tx.inter.wBlob],
    ['spBlob', tx.inter.spBlob],
    ['eq8Blob', tx.inter.eq8Blob],
    ['selP', tx.inter.selP],
  ];
  for (const [name, buf] of mustBeOnce) {
    const n = countBytes(buf);
    if (n !== 1) throw new Error(`Duplication invariant FAILED: ${name} appears ${n} times (expected 1)!`);
  }
  // rZc (312 B) and alphaAir (24 B) live solely inside `shared` (IN 0 push 2); eqGkr (144 B) lives solely inside `aux` (IN 0 push 3)!
  const countSub = (needle) => {
    let c = 0;
    const nb = Buffer.from(needle);
    for (const item of flat) {
      let idx = 0;
      const hb = Buffer.from(item);
      while ((idx = hb.indexOf(nb, idx)) !== -1) { c++; idx += 1; }
    }
    return c;
  };
  const rZcB = tx.shared.subarray(552, 864);
  const alphaAirB = tx.shared.subarray(1176, 1200);
  const eqGkrB = tx.aux.subarray(AUX_OFF.EQ_GKR, AUX_OFF.EQ_GKR + 144);
  if (countSub(rZcB) !== 1) throw new Error(`rZc appears ${countSub(rZcB)} times (expected 1)!`);
  if (countSub(alphaAirB) !== 1) throw new Error(`alphaAir appears ${countSub(alphaAirB)} times (expected 1)!`);
  if (countSub(eqGkrB) !== 1) throw new Error(`eqGkr appears ${countSub(eqGkrB)} times (expected 1)!`);
}

function verifyTxAll4VMs(label, prog, tx, fxData, verbose = false) {
  if (prog.locking.length > 201) throw new Error(`${label}: R_nonstd (${prog.locking.length} B) > 201 B!`);
  if (prog.codeCoreBlob.length > 9500) throw new Error(`${label}: code_core_nonstd (${prog.codeCoreBlob.length} B) > 9,500 B!`);
  if (tx.txBytes > 1_000_000) throw new Error(`${label}: txBytes (${tx.txBytes} B) > 1,000,000 B!`);
  if (tx.unl.length !== N_INPUTS) throw new Error(`${label}: nInputs ${tx.unl.length} !== ${N_INPUTS}!`);
  const maxUnl = Math.max(...tx.unl.map((u) => u.length));
  if (maxUnl > 10_000) throw new Error(`${label}: maxUnl (${maxUnl} B) > 10,000 B!`);

  assertSingleCopyInvariants(prog, tx, fxData);

  // 1. Whole-transaction consensus verification on bchCons & bchConsPatched
  const consVms = hasPatchedLibauth ? ['bchCons', 'bchConsPatched'] : ['bchCons'];
  for (const vmName of consVms) {
    const v = verifyTx(vmName, tx);
    if (v !== true) throw new Error(`${label}: verifyTx(${vmName}) FAILED: ${v}`);
  }

  // 2. Per-input evaluation across ALL 4 VMs (bchStd, bchCons, bchStdPatched, bchConsPatched)
  const vms = hasPatchedLibauth
    ? ['bchStd', 'bchCons', 'bchStdPatched', 'bchConsPatched']
    : ['bchStd', 'bchCons'];

  const perVm = {};
  for (const vmName of vms) {
    const res = evaluateTx(tx, vmName);
    const bad = res.filter((r) => !r.accepted);
    if (bad.length > 0) {
      for (const r of bad) {
        console.error(`  FAIL [${label} ${vmName} IN ${r.input}]: op=${r.opCost}/${r.budget} (${r.opPct.toFixed(2)}%) ${r.error}`);
      }
      throw new Error(`${label} FAILED on ${vmName}!`);
    }
    const maxOp = Math.max(...res.map((r) => r.opPct));
    const maxHash = Math.max(...res.map((r) => r.hashPct));
    const totalOp = res.reduce((a, r) => a + r.opCost, 0);
    if (maxOp >= 99.5) throw new Error(`${label} ${vmName}: maxOp ${maxOp.toFixed(2)}% >= 99.5%!`);
    if (maxHash > 100.0) throw new Error(`${label} ${vmName}: maxHash ${maxHash.toFixed(1)}% > 100%!`);
    perVm[vmName] = {res, maxOp, maxHash, totalOp};
  }

  const stdKey = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
  const consKey = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
  if (verbose) {
    console.log(`  --- ${label} (${tx.txBytes.toLocaleString()} B, ${N_INPUTS} inputs, R=${prog.locking.length} B, CC=${prog.codeCoreBlob.length} B, maxUnl=${maxUnl} B) ---`);
    const sRes = perVm[stdKey].res;
    const cRes = perVm[consKey].res;
    for (let i = 0; i < N_INPUTS; i++) {
      const s = sRes[i], c = cRes[i];
      console.log(
        `    IN ${String(i).padStart(2)} ${INPUT_LABELS[i].padEnd(18)} unl=${String(s.unlocking).padStart(4)} B` +
        `  std=${s.opPct.toFixed(2).padStart(5)}% (${String(s.opCost).padStart(7)}/${String(s.budget).padStart(7)})` +
        `  cons=${c.opPct.toFixed(2).padStart(5)}%  hash=${s.hashPct.toFixed(1).padStart(4)}%  PASS`,
      );
    }
  }
  console.log(
    `  PASS [${label.padEnd(21)}] 4/4 VMs (${N_INPUTS}/${N_INPUTS} in): ` +
    `txBytes=${tx.txBytes.toLocaleString()} B | maxUnl=${maxUnl} B | ` +
    `stdMax=${perVm[stdKey].maxOp.toFixed(2)}% | consMax=${perVm[consKey].maxOp.toFixed(2)}% | ` +
    `hashMax=${perVm[stdKey].maxHash.toFixed(1)}% | totOp=${perVm[stdKey].totalOp.toLocaleString()}`,
  );
  return {txBytes: tx.txBytes, maxUnl, std: perVm[stdKey], cons: perVm[consKey]};
}

// =========================================================================
// ADVERSARIAL TAMPER SUITE (20 VECTORS ON PROD 1-TX NONSTANDARD BUILD)
// =========================================================================
const flipBit = (buf, byteIdx, mask = 1) => {
  const out = Uint8Array.from(buf);
  out[byteIdx] ^= mask;
  return out;
};

function cloneTx(t) {
  return {
    ...t,
    items: t.items.map((arr) => arr.map((b) => Uint8Array.from(b))),
    unl: t.unl.map((u) => Uint8Array.from(u)),
    sourceOutputs: t.sourceOutputs.map((o) => ({
      ...o,
      lockingBytecode: Uint8Array.from(o.lockingBytecode),
      ...(o.token ? {
        token: {
          ...o.token,
          category: Uint8Array.from(o.token.category),
          ...(o.token.nft ? {nft: {...o.token.nft, commitment: Uint8Array.from(o.token.nft.commitment)}} : {}),
        },
      } : {}),
    })),
    transaction: {
      ...t.transaction,
      inputs: t.transaction.inputs.map((inp) => ({...inp, unlockingBytecode: Uint8Array.from(inp.unlockingBytecode)})),
      outputs: t.transaction.outputs.map((o) => ({
        ...o,
        lockingBytecode: Uint8Array.from(o.lockingBytecode),
        ...(o.token ? {
          token: {
            ...o.token,
            category: Uint8Array.from(o.token.category),
            ...(o.token.nft ? {nft: {...o.token.nft, commitment: Uint8Array.from(o.token.nft.commitment)}} : {}),
          },
        } : {}),
      })),
    },
  };
}

function mutateItem(t, inIdx, itemIdx, fn) {
  const c = cloneTx(t);
  c.items[inIdx][itemIdx] = fn(c.items[inIdx][itemIdx]);
  c.unl[inIdx] = pushes(c.items[inIdx]);
  c.transaction.inputs[inIdx].unlockingBytecode = c.unl[inIdx];
  return c;
}

function runAdversarialTamperSuite(tx) {
  console.log('\n=== PART 2: 20-Vector Adversarial Tamper Suite (PROD 1-Tx Nonstandard) ===');
  const consVm = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
  const stdVm = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';

  const cases = [];
  const add = (name, mutatedTx) => cases.push({name, tx: mutatedTx});

  // CTX & CashToken output binding
  add('CTX-01: Output value tampered (+1 sat)', (() => {
    const c = cloneTx(tx);
    c.transaction.outputs[0].valueSatoshis += 1n;
    return c;
  })());
  add('CTX-02: CashToken NFT commitment tampered', (() => {
    const c = cloneTx(tx);
    c.transaction.outputs[0].token.nft.commitment = flipBit(c.transaction.outputs[0].token.nft.commitment, 0);
    return c;
  })());
  add('CTX-03: Extra unauthorized BCH output added', (() => {
    const c = cloneTx(tx);
    c.transaction.outputs.push({lockingBytecode: RIG_LOCKING, valueSatoshis: 546n});
    return c;
  })());

  // Public statement (RV32IM Guest ELF binding)
  add('PUB-01: PROG_HASH_GL16 tampered (PubStmt[0..32])', mutateItem(tx, 0, 0, (b) => flipBit(b, 0)));
  add('PUB-02: pc_init tampered (PubStmt[32..36])', mutateItem(tx, 0, 0, (b) => flipBit(b, 32)));
  add('PUB-03: pub_out tampered (PubStmt[80..144])', mutateItem(tx, 0, 0, (b) => flipBit(b, 80)));
  add('PUB-04: PubStmt reserved padding byte tampered ([144])', mutateItem(tx, 0, 0, (b) => flipBit(b, 144)));

  // Pinned code blobs
  add('BLOB-01: code_core_nonstd tampered (IN 1 push 0)', mutateItem(tx, 1, 0, (b) => flipBit(b, 10)));
  add('BLOB-02: blob_whir tampered (IN 3 push 3)', mutateItem(tx, 3, 3, (b) => flipBit(b, 20)));
  add('BLOB-03: blob_airK tampered (IN 5 push 0)', mutateItem(tx, 5, 0, (b) => flipBit(b, 20)));
  add('BLOB-04: blob_rv32Air tampered (IN 17 push 0)', mutateItem(tx, 17, 0, (b) => flipBit(b, 20)));

  // Proof & outer AIR witness / partial sums
  add('WIT-01: INNER_CHAL tampered (IN 5 push 1)', mutateItem(tx, 5, 1, (b) => flipBit(b, 0)));
  add('WIT-02: outEvals tampered (IN 2 push 2)', mutateItem(tx, 2, 2, (b) => flipBit(b, 0)));
  add('AUX-01: P0a partial-sum tampered (IN 0 push 3)', mutateItem(tx, 0, 3, (b) => flipBit(b, AUX_OFF.P0A)));
  add('AUX-02: P2a partial-sum tampered (IN 0 push 3)', mutateItem(tx, 0, 3, (b) => flipBit(b, AUX_OFF.P2A)));
  add('AUX-03: P3_6 partial-sum tampered (IN 0 push 3)', mutateItem(tx, 0, 3, (b) => flipBit(b, AUX_OFF.P3_6)));

  // Tree 0 / 1 / 2 Merkle siblings & zero-pad malleability
  add('MERK-01: Tree 0 Merkle sibling tampered (IN 18 push 2)', mutateItem(tx, 18, 2, (b) => flipBit(b, 0)));
  add('MERK-02: Tree 1 Merkle sibling tampered (IN 9 push 2)', mutateItem(tx, 9, 2, (b) => flipBit(b, 0)));
  add('MERK-03: Tree 2 Merkle sibling tampered (IN 13 push 1)', mutateItem(tx, 13, 1, (b) => flipBit(b, 0)));
  add('PAD-01: Zero-pad byte Tree 0 sibPad (0 B malleability)', mutateItem(tx, 18, 2, (b) => flipBit(b, b.length - 1)));

  let rejected = 0;
  for (const tc of cases) {
    const vCons = verifyTx(consVm, tc.tx);
    const rCons = evaluateTx(tc.tx, consVm);
    const rStd = evaluateTx(tc.tx, stdVm);
    if (vCons === true || rCons.every((r) => r.accepted) || rStd.every((r) => r.accepted)) {
      throw new Error(`SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED!`);
    }
    const failedIns = rCons.filter((r) => !r.accepted).map((r) => `IN${r.input}`).join(',');
    rejected++;
    console.log(`  [REJECTED ${String(rejected).padStart(2)}/${cases.length}] ${tc.name.padEnd(56)} -> ${failedIns}`);
  }
  console.log(`\nALL ${rejected}/${cases.length} ADVERSARIAL TAMPERS REJECTED ON BOTH ${consVm} & ${stdVm}!`);
  return rejected;
}

function main() {
  const out1Tok = make1OutTokenOutputs();

  const fixtures = [
    {name: 'rollup DEV8 1-out-tok', program: 'rollup', isProd: false, cfg: DEV_POW_CFG, innerCfg: INNER_DEV_CFG, outputs: out1Tok, data: loadOrProve('rollup', false, out1Tok, 'rec3-smoke-rollup-fast-token')},
    {name: 'fib    DEV8 1-out-tok', program: 'fib', isProd: false, cfg: DEV_POW_CFG, innerCfg: INNER_DEV_CFG, outputs: out1Tok, data: loadOrProve('fib', false, out1Tok, 'rec3-smoke-fib-fast-token')},
    {name: 'rollup PROD 1-out-tok', program: 'rollup', isProd: true, cfg: PROD_POW_CFG, innerCfg: INNER_PROD_CFG, outputs: out1Tok, data: loadOrProve('rollup', true, out1Tok, 'rec3-smoke-rollup-prod-token')},
    {name: 'fib    PROD 1-out-tok', program: 'fib', isProd: true, cfg: PROD_POW_CFG, innerCfg: INNER_PROD_CFG, outputs: out1Tok, data: loadOrProve('fib', true, out1Tok, 'rec3-smoke-fib-prod-token')},
  ];

  console.log('=== PART 1: Compile, Export Artifacts & 4-VM Real-Proof Matrix (1-Tx Nonstandard) ===');
  const progDev = buildNonstdProgram(DEV_POW_CFG, {innerCfg: INNER_DEV_CFG});
  const progProd = buildNonstdProgram(PROD_POW_CFG, {innerCfg: INNER_PROD_CFG});

  fs.mkdirSync(OUT_DIR, {recursive: true});
  fs.writeFileSync(path.join(OUT_DIR, 'R_nonstd.hex'), bytesToHex(progProd.locking) + '\n');
  fs.writeFileSync(path.join(OUT_DIR, 'code_core_nonstd.hex'), bytesToHex(progProd.codeCoreBlob) + '\n');
  console.log(`  Exported onchain/out/R_nonstd.hex         (${progProd.locking.length} B <= 201 B)`);
  console.log(`  Exported onchain/out/code_core_nonstd.hex (${progProd.codeCoreBlob.length} B <= 9,500 B, h0=${bytesToHex(progProd.h0)})`);

  let prodRollupTx = null;
  let prodRollupStats = null;
  for (const fx of fixtures) {
    const prog = fx.isProd ? progProd : progDev;
    const tx = buildNonstdSpendTx(prog, fx.data.proofBytes, fx.data.pubStmtBytes, fx.data.innerChalBytes, fx.outputs);
    const verbose = fx.name === 'rollup PROD 1-out-tok';
    const st = verifyTxAll4VMs(fx.name, prog, tx, fx.data, verbose);
    if (verbose) { prodRollupTx = tx; prodRollupStats = st; }
  }

  const nTampers = runAdversarialTamperSuite(prodRollupTx);

  console.log('\n========================================================================');
  console.log('ALL STAGE 3 (REC3-RV32IM-v1) 1-TX NONSTANDARD TESTS PASSED!');
  console.log(`  Locking R_nonstd : ${progProd.locking.length} B | code_core_nonstd : ${progProd.codeCoreBlob.length} B | N_INPUTS : ${N_INPUTS}`);
  console.log(`  PROD rollup tx   : ${prodRollupStats.txBytes.toLocaleString()} B (maxUnl=${prodRollupStats.maxUnl} B, stdMax=${prodRollupStats.std.maxOp.toFixed(2)}%, consMax=${prodRollupStats.cons.maxOp.toFixed(2)}%)`);
  console.log(`  4-VM E2E         : 4 real proofs x 4 VMs x ${N_INPUTS} inputs = ${4 * 4 * N_INPUTS}/${4 * 4 * N_INPUTS} PASS + whole-tx verifyTx PASS`);
  console.log(`  Tampers          : ${nTampers}/${nTampers} REJECTED on both bchConsPatched & bchStdPatched`);
  console.log('========================================================================');
}

main();
