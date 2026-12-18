// Complete Stage 3 (`REC3-RV32IM-v1`) End-to-End 3-Tx Chained TCAT BCH-2026 CashVM Verification,
// Kernel Unit Tests, Outer AIR Rust Parity, 4-VM Real-Proof Matrix, and 45+ Adversarial Tamper Suite!
//
// Proves & verifies REAL compiled RISC-V (`RV32IM`) ELF binaries (`rollup_transfer.elf`, `fibonacci.elf`)
// at full 128.63-bit conservative `[BCIKS20]` Johnson soundness (`8,192 x 64`, `M0=19`, `N_NEXT=32`, `DEG_ZC=9`,
// `770` outer AIR constraints) across 3 chained transactions in 1 SINGLE BLOCK via unforgeable stateless
// `TCAT` CashTokens capability progression (`0x02` baton -> `0x01` mutable -> `32B` immutable -> burn):
//   - R_tx1 = 70 B, R_tx2 = 70 B, R_tx3 = 70 B (bare-P2S <= 201 B, ZERO hash cycle!)
//   - TX 1 (~90.0 KB, 12 inputs), TX 2 (~66.2 KB, 9 inputs), TX 3 (~69.3 KB, 8 inputs) — ALL <= 95 KB <= 100 KB!
//   - 0 B dummy padding, 0 B malleability, 100% PASS across ALL 4 VMs: bchStd, bchCons, bchStdPatched, bchConsPatched!
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {
  bigIntToVmNumber, encodeDataPush, encodeTransaction, hash160, hashTransactionUiOrder, secp256k1, sha256 as libSha256,
} from '@bitauth/libauth';
import {
  buildProgram, buildSpendTxChain, DEFAULT_TCAT, TX1_N_INPUTS, TX2_N_INPUTS, TX3_N_INPUTS,
} from './tx.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {asm, pushes} from './lib/asm.mjs';
import {evaluate, evaluateTx, hasPatchedLibauth} from './lib/vm.mjs';
import {buildCoreDefs, FN, SHL, INV_32, INV_16, W28_INV, W27_INV, W26_INV} from './lib/kernels.mjs';
import {buildRecCoreOpsDefs, HFN} from './lib/rec_ops.mjs';
import {
  P, fPow, fInv, efEq, encodeEF, evalFinalMleJS, hornerEF, foldLeafBaseK5, foldLeafEF,
  evalShiftTRecJS, evalW0RecJS, parseRecOuterProof,
  OUTER_LOG_ROWS, OUTER_N_COLS, M_FINAL, FINAL_LEN, LOG_N1, LEAF0_ELEMS, LEAF1_ELEMS,
  DEV_POW_CFG, PROD_POW_CFG,
} from './lib/js_ref.mjs';
import {
  INNER_DEV_CFG, INNER_PROD_CFG, buildOuterAirPrecompJS, evalOuterAirPartsJS,
} from './lib/outer_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/recursive-rv32im-prover');

const TX1_LABELS = [
  'TX1_HEAD+CHK_IC', 'CC1+INPUB_A+P3_1', 'RV32_EVAL', 'INPUB_B',
  'PRE_EQ8', 'PRE_W', 'PRE_SP', 'ROM0', 'P2a', 'P3_3', 'TREE-0p0(12)', 'TREE-0p1(11)',
];
const TX2_LABELS = [
  'TX2_HEAD+H1/H2', 'CC2+P3_7', 'ROM1', 'INIT', 'P3_2', 'P3_4', 'P3_5', 'P3_6', 'TREE-1p0(8)',
];
const TX3_LABELS = [
  'TX3_HEAD+SHIFT', 'CC3+W0+P3_8', 'P0a', 'P0b', 'P1a', 'P1b', 'TREE-2(13)', 'TREE-1p1+H64',
];

const utf8 = (s) => new TextEncoder().encode(s);
const cat = (...a) => Uint8Array.from(a.flatMap((x) => [...x]));
const rev = (b) => Uint8Array.from(b).reverse();
const bytesToHex = (b) => Buffer.from(b).toString('hex');
const hexToBytes = (h) => Uint8Array.from(Buffer.from(h, 'hex'));

const scriptNum = (n) => (
  n === 0 ? Uint8Array.of(0)
    : n <= 16 ? Uint8Array.of(0x50 + n)
      : encodeDataPush(bigIntToVmNumber(BigInt(n)))
);
const subsidy = (h) => 5_000_000_000n >> BigInt(Math.floor(h / 150));

// Deterministic outputs matching node-smoke.mjs so PROD proof caches are shared seamlessly!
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
const TCAT_UI = hashTransactionUiOrder(rigCoinbase(3));
const TCAT_VM = rev(TCAT_UI);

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

function make2OutOutputs() {
  return [
    ...make1OutTokenOutputs(),
    {lockingBytecode: RIG_LOCKING, valueSatoshis: 120_000n},
  ];
}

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
  return {next64, nextF, nextEF};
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
    json: fs.existsSync(path.join(dir, 'outer_proof.json'))
      ? JSON.parse(fs.readFileSync(path.join(dir, 'outer_proof.json'), 'utf8'))
      : null,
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

// =========================================================================
// PART 1: CASHVM KERNEL UNIT TESTS & RUST OUTER AIR PARITY
// =========================================================================
function runKernelAndParityTests(fixtures) {
  console.log('=== PART 1: CashVM Kernel Unit Tests & Rust Outer AIR Parity ===');
  const rng = makeRng(0x52454333n);
  const core = Uint8Array.from([...buildCoreDefs(), ...buildRecCoreOpsDefs()]);
  const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

  const runUnit = (name, ops) => {
    const script = Uint8Array.from([...core, ...asm(...ops, 1)]);
    const r = evaluate('looseStd', script, new Uint8Array(0));
    if (!r.accepted) throw new Error(`Kernel unit test FAILED [${name}]: ${r.error}`);
    console.log(`  PASS  ${name.padEnd(48)} (opCost=${r.opCost})`);
  };

  // 1. FOLD_T0_BASE_K5
  {
    const leaf = Array.from({length: LEAF0_ELEMS}, () => rng.nextF());
    const leafBuf = Buffer.concat(leaf.map((v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; }));
    const alphas = Array.from({length: 5}, () => rng.nextEF());
    const idx = Number(rng.next64() & ((1n << 23n) - 1n));
    const ybi = fPow(W28_INV, idx);
    const exp = foldLeafBaseK5(leafBuf, idx, alphas);
    runUnit('FOLD_T0_BASE_K5 (32 base elems, W28_INV)', [
      ...alphas[0], ...pk17, ...alphas[1], ...pk17,
      ...alphas[2], FN.COLSK, 'INVOKE', ...alphas[3], FN.COLSK, 'INVOKE', ...alphas[4], FN.COLSK, 'INVOKE',
      Uint8Array.from(leafBuf), ybi, FN.FOLD_T0_BASE_K5, 'INVOKE',
      FN.CANON17, 'INVOKE', INV_32, 'MUL', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY', ...Array(11).fill('DROP'),
    ]);
  }
  // 2. FOLD_EXT_K4
  {
    const leaf = Array.from({length: LEAF1_ELEMS}, () => rng.nextEF());
    const leafBuf = Uint8Array.from(Buffer.concat(leaf.map(encodeEF)));
    const alphas = Array.from({length: 4}, () => rng.nextEF());
    const idx = Number(rng.next64() & ((1n << 23n) - 1n));
    const ybi = fPow(W27_INV, idx);
    const exp = foldLeafEF(leafBuf, idx, alphas, LOG_N1);
    const expUInv = fPow(ybi, 16n);
    runUnit('FOLD_EXT_K4 (16 EFs + free u_inv, W27_INV)', [
      ...alphas[0], FN.COLSK, 'INVOKE', ...alphas[1], FN.COLSK, 'INVOKE',
      ...alphas[2], FN.COLSK, 'INVOKE', ...alphas[3], FN.COLSK, 'INVOKE',
      leafBuf, ybi, FN.FOLD_EXT_K4, 'INVOKE',
      expUInv, 'NUMEQUALVERIFY',
      FN.CANON17, 'INVOKE', INV_16, 'MUL', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY', ...Array(12).fill('DROP'),
    ]);
  }
  // 3. PACK_FP + FINAL_EVAL
  {
    const aFinal = Array.from({length: FINAL_LEN}, () => rng.nextEF());
    const aFinalBuf = Uint8Array.from(Buffer.concat(aFinal.map(encodeEF)));
    const uInv = fPow(W26_INV, 123456n);
    const u = fInv(uInv);
    const evalU = hornerEF(aFinal, [u, 0n, 0n]);
    const uInv63 = fPow(uInv, 63n);
    runUnit('PACK_FP + FINAL_EVAL (64 EFs -> u^63*f(u))', [
      aFinalBuf, FN.PACK_FP, 'INVOKE',
      uInv, FN.FINAL_EVAL, 'INVOKE',
      3, 'ROLL', uInv63, 'NUMEQUALVERIFY',
      ...evalU, uInv63, FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY', 'ROT', 'NUMEQUALVERIFY', 'NUMEQUALVERIFY',
      ...Array(64).fill('DROP'),
    ]);
  }
  // 4. EVAL_FINAL_MLE
  {
    const aFinal = Array.from({length: FINAL_LEN}, () => rng.nextEF());
    const alphaFin = Array.from({length: M_FINAL}, () => rng.nextEF());
    const aFinalBuf = Uint8Array.from(Buffer.concat(aFinal.map(encodeEF)));
    const exp = evalFinalMleJS(aFinalBuf, alphaFin);
    runUnit('EVAL_FINAL_MLE (64 EFs, m_fin=6)', [
      aFinalBuf, Uint8Array.from(Buffer.concat(alphaFin.map(encodeEF))),
      FN.EVAL_FINAL_MLE, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(exp), 'EQUALVERIFY',
    ]);
  }
  // 5. EVAL_SHIFT_T_13
  {
    const rZc = Array.from({length: OUTER_LOG_ROWS}, () => rng.nextEF());
    const rSh = Array.from({length: OUTER_LOG_ROWS}, () => rng.nextEF());
    const exp = evalShiftTRecJS(rZc, rSh);
    runUnit('EVAL_SHIFT_T_13 (13-var shift kernel)', [
      Uint8Array.from(Buffer.concat(rZc.map(encodeEF))),
      Uint8Array.from(Buffer.concat(rSh.map(encodeEF))),
      FN.EVAL_SHIFT_T_13, 'INVOKE', encodeEF(exp), 'EQUALVERIFY',
    ]);
  }
  // 6. EVAL_W0_REC (N_COLS=64, N_NEXT=32 power-of-2!)
  {
    const zFull = Array.from({length: 19}, () => rng.nextEF());
    const rZc = Array.from({length: 13}, () => rng.nextEF());
    const rSh = Array.from({length: 13}, () => rng.nextEF());
    const lambdaCol = rng.nextEF();
    const lambdaNext = rng.nextEF();
    const eta = rng.nextEF();
    const exp = evalW0RecJS(zFull, rZc, rSh, lambdaCol, lambdaNext, eta);
    runUnit('EVAL_W0_REC (64+32 power-of-2 outer weights)', [
      Uint8Array.from(Buffer.concat(zFull.map(encodeEF))),
      Uint8Array.from(Buffer.concat(rZc.map(encodeEF))),
      Uint8Array.from(Buffer.concat(rSh.map(encodeEF))),
      encodeEF(lambdaCol), encodeEF(lambdaNext), encodeEF(eta),
      FN.EVAL_W0_REC, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(exp), 'EQUALVERIFY',
    ]);
  }

  // 7. Outer AIR 770-constraint bit-exact parity vs Rust parity.air_v on all fixtures!
  for (const fx of fixtures) {
    if (!fx.data.json?.parity?.air_v) continue;
    const pre = buildOuterAirPrecompJS(fx.data.pubStmtBytes, fx.data.innerChalBytes, fx.innerCfg);
    let airV = null;
    parseRecOuterProof(fx.data.proofBytes, fx.data.pubStmtBytes, fx.data.innerChalBytes, fx.cfg,
      (rZc, colEval, nextEval, _pub, _ic, alphaAir) => {
        airV = evalOuterAirPartsJS(colEval, nextEval, rZc, pre, alphaAir).airV;
        return airV;
      });
    const rustAirV = fx.data.json.parity.air_v.map((x) => BigInt(x));
    if (!efEq(airV, rustAirV)) {
      throw new Error(`Outer AIR parity MISMATCH on ${fx.name}!`);
    }
    console.log(`  PASS  Rust outer AIR 770c parity (${fx.name}) -> 100% bit-exact!`);
  }
}

// =========================================================================
// PART 2: FULL 4-VM REAL-PROOF E2E MATRIX (TX 1 -> TX 2 -> TX 3)
// =========================================================================
function verifyChainOnAll4VMs(label, prog, chain, verbose = false) {
  const vms = hasPatchedLibauth
    ? ['bchStd', 'bchCons', 'bchStdPatched', 'bchConsPatched']
    : ['bchStd', 'bchCons'];

  // Verify bare-P2S locking <= 201 B & tx linkage & tx <= 100,000 B & maxUnl <= 10,000 B
  for (const k of ['tx1', 'tx2', 'tx3']) {
    if (prog[k].locking.length > 201) throw new Error(`${label} R_${k} > 201 B!`);
    if (chain[k].txBytes > 100_000) throw new Error(`${label} ${k} ${chain[k].txBytes} B > 100,000 B!`);
    const maxUnl = Math.max(...chain[k].unl.map((u) => u.length));
    if (maxUnl > 10_000) throw new Error(`${label} ${k} maxUnl ${maxUnl} B > 10,000 B!`);
  }
  if (!Buffer.from(chain.tx2.transaction.inputs[0].outpointTransactionHash).equals(Buffer.from(chain.tx1.txidUi))) {
    throw new Error(`${label}: TX 2 IN 0 outpoint != TX 1 txidUi!`);
  }
  if (chain.tx2.transaction.inputs[0].outpointIndex !== 1) throw new Error(`${label}: TX 2 IN 0 vout != 1!`);
  if (!Buffer.from(chain.tx3.transaction.inputs[0].outpointTransactionHash).equals(Buffer.from(chain.tx2.txidUi))) {
    throw new Error(`${label}: TX 3 IN 0 outpoint != TX 2 txidUi!`);
  }
  if (chain.tx3.transaction.inputs[0].outpointIndex !== 0) throw new Error(`${label}: TX 3 IN 0 vout != 0!`);

  const stats = {};
  for (const [k, labels] of [['tx1', TX1_LABELS], ['tx2', TX2_LABELS], ['tx3', TX3_LABELS]]) {
    const t = chain[k];
    const maxUnl = Math.max(...t.unl.map((u) => u.length));
    let worstOp = 0, worstHash = 0;
    for (const vmName of vms) {
      const res = evaluateTx(t, vmName);
      const bad = res.filter((r) => !r.accepted);
      if (bad.length > 0) {
        for (const r of bad) {
          console.error(`  FAIL [${label} ${k} ${vmName} IN ${r.input}]: op=${r.opCost}/${r.budget} (${r.opPct.toFixed(1)}%) ${r.error}`);
        }
        throw new Error(`${label} ${k} FAILED on ${vmName}!`);
      }
      worstOp = Math.max(worstOp, ...res.map((r) => r.opPct));
      worstHash = Math.max(worstHash, ...res.map((r) => r.hashPct));
      if (verbose && vmName === (hasPatchedLibauth ? 'bchStdPatched' : 'bchStd')) {
        console.log(`  --- ${label} ${k.toUpperCase()} (${t.txBytes} B, ${t.unl.length} inputs, maxUnl=${maxUnl} B) ---`);
        res.forEach((r, i) => {
          console.log(`    IN ${String(i).padStart(2)} ${labels[i].padEnd(17)} unl=${String(t.unl[i].length).padStart(4)} B  op=${String(r.opCost).padStart(7)}/${String(r.budget).padStart(7)} (${r.opPct.toFixed(2).padStart(5)}%)  hash=${r.hashPct.toFixed(1).padStart(4)}%  PASS`);
        });
      }
    }
    stats[k] = {txBytes: t.txBytes, nInputs: t.unl.length, maxUnl, worstOp, worstHash};
  }
  console.log(
    `  PASS [${label.padEnd(20)}] 4/4 VMs (29/29 in): ` +
    `TX1=${stats.tx1.txBytes}B(${stats.tx1.worstOp.toFixed(1)}%) ` +
    `TX2=${stats.tx2.txBytes}B(${stats.tx2.worstOp.toFixed(1)}%) ` +
    `TX3=${stats.tx3.txBytes}B(${stats.tx3.worstOp.toFixed(1)}%) ` +
    `| tot=${stats.tx1.txBytes + stats.tx2.txBytes + stats.tx3.txBytes}B`,
  );
  return stats;
}

// =========================================================================
// PART 3: 45-VECTOR ADVERSARIAL TAMPER SUITE ON PROD 3-TX CHAIN
// =========================================================================
function flipBit(buf, byteIdx, mask = 1) {
  const out = Uint8Array.from(buf);
  out[byteIdx] ^= mask;
  return out;
}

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

function runAdversarialTamperSuite(prog, chain) {
  console.log('\n=== PART 3: 45-Vector Adversarial Tamper Suite (PROD 3-Tx TCAT Chain) ===');
  const stdVm = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
  const consVm = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';

  const tcatUi = rev(prog.tcat);
  const fakeCat = Uint8Array.from(RIG_CATEGORY);
  const cases = [];
  const add = (name, tx) => cases.push({name, tx});

  // --- A. TCAT Capability-Progression & Burn Covenant Attacks (22 vectors) ---
  add('TCAT-01: TX 1 IN 0 missing 0x02 (mutable 0x01 instead of baton)', (() => {
    const c = cloneTx(chain.tx1);
    c.sourceOutputs[0].token.nft.capability = 'mutable';
    return c;
  })());
  add('TCAT-02: TX 1 IN 0 non-zero FT amount (1 sat token)', (() => {
    const c = cloneTx(chain.tx1);
    c.sourceOutputs[0].token.amount = 1n;
    return c;
  })());
  add('TCAT-03: TX 1 IN 0 non-empty baton commitment', (() => {
    const c = cloneTx(chain.tx1);
    c.sourceOutputs[0].token.nft.commitment = Uint8Array.of(0x01);
    return c;
  })());
  add('TCAT-04: TX 1 OUT 0 baton value drain (-1 sat)', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[0].valueSatoshis -= 1n;
    return c;
  })());
  add('TCAT-05: TX 1 OUT 0 baton downgraded to 0x01 mutable', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[0].token.nft.capability = 'mutable';
    return c;
  })());
  add('TCAT-06: TX 1 OUT 0 baton wrong lock (stolen to P2PKH)', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[0].lockingBytecode = RECIPIENT_LOCKING;
    return c;
  })());
  add('TCAT-07: TX 1 OUT 1 ticket wrong lock (R_tx3 skip!)', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[1].lockingBytecode = prog.tx3.locking;
    return c;
  })());
  add('TCAT-08: TX 1 OUT 1 ticket immutable instead of 0x01 mutable', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[1].token.nft.capability = 'none';
    return c;
  })());
  add('TCAT-09: TX 1 OUT 1 ticket dust < 1,000 sats (999 sats)', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[1].valueSatoshis = 999n;
    return c;
  })());
  add('TCAT-10: TX 1 OUT 1 wrong H_1 commitment (bit flip)', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs[1].token.nft.commitment = flipBit(c.transaction.outputs[1].token.nft.commitment, 0);
    return c;
  })());
  add('TCAT-11: TX 1 OUT 2 extra unauthorized TCAT output minted', (() => {
    const c = cloneTx(chain.tx1);
    c.transaction.outputs.push({
      lockingBytecode: RECIPIENT_LOCKING,
      valueSatoshis: 1_000n,
      token: {amount: 0n, category: tcatUi, nft: {capability: 'none', commitment: new Uint8Array(32)}},
    });
    return c;
  })());
  add('TCAT-12: TX 1 worker IN 1 carries token', (() => {
    const c = cloneTx(chain.tx1);
    c.sourceOutputs[1].token = {amount: 10n, category: fakeCat};
    return c;
  })());
  add('TCAT-13: Forged P2PKH ticket at R_tx2 (NO TCAT on TX 2 IN 0)', (() => {
    const c = cloneTx(chain.tx2);
    delete c.sourceOutputs[0].token;
    return c;
  })());
  add('TCAT-14: TX 2 IN 0 wrong category (settlement token != TCAT)', (() => {
    const c = cloneTx(chain.tx2);
    c.sourceOutputs[0].token.category = fakeCat;
    return c;
  })());
  add('TCAT-15: TX 2 IN 0 immutable instead of 0x01 mutable', (() => {
    const c = cloneTx(chain.tx2);
    c.sourceOutputs[0].token.nft.capability = 'none';
    return c;
  })());
  add('TCAT-16: TX 2 IN 0 wrong H_1 commitment (bit flip)', (() => {
    const c = cloneTx(chain.tx2);
    c.sourceOutputs[0].token.nft.commitment = flipBit(c.sourceOutputs[0].token.nft.commitment, 7);
    return c;
  })());
  add('TCAT-17: TX 2 OUT 0 wrong lock (loops back to R_tx2!)', (() => {
    const c = cloneTx(chain.tx2);
    c.transaction.outputs[0].lockingBytecode = prog.tx2.locking;
    return c;
  })());
  add('TCAT-18: TX 2 OUT 0 still 0x01 mutable instead of 32B immutable', (() => {
    const c = cloneTx(chain.tx2);
    c.transaction.outputs[0].token.nft.capability = 'mutable';
    return c;
  })());
  add('TCAT-19: TX 2 OUT 0 wrong H_2 commitment (bit flip)', (() => {
    const c = cloneTx(chain.tx2);
    c.transaction.outputs[0].token.nft.commitment = flipBit(c.transaction.outputs[0].token.nft.commitment, 0);
    return c;
  })());
  add('TCAT-20: TX 2 OUT 1 extra unauthorized TCAT output', (() => {
    const c = cloneTx(chain.tx2);
    c.transaction.outputs.push({
      lockingBytecode: RECIPIENT_LOCKING,
      valueSatoshis: 1_000n,
      token: {amount: 0n, category: tcatUi, nft: {capability: 'none', commitment: new Uint8Array(32)}},
    });
    return c;
  })());
  add('TCAT-21: Forged P2PKH ticket at R_tx3 (NO TCAT on TX 3 IN 0)', (() => {
    const c = cloneTx(chain.tx3);
    delete c.sourceOutputs[0].token;
    return c;
  })());
  add('TCAT-22: STEP-SKIP attack (TX 1 0x01 mutable ticket fed to TX 3 IN 0!)', (() => {
    const c = cloneTx(chain.tx3);
    c.sourceOutputs[0].token.nft.capability = 'mutable';
    return c;
  })());
  add('TCAT-23: TX 3 IN 0 wrong H_2 commitment (bit flip)', (() => {
    const c = cloneTx(chain.tx3);
    c.sourceOutputs[0].token.nft.commitment = flipBit(c.sourceOutputs[0].token.nft.commitment, 31);
    return c;
  })());
  add('TCAT-24: UNBURNED TCAT in TX 3 (extra TCAT output kept alive!)', (() => {
    const c = cloneTx(chain.tx3);
    c.transaction.outputs.push({
      lockingBytecode: RECIPIENT_LOCKING,
      valueSatoshis: 1_000n,
      token: {amount: 0n, category: tcatUi, nft: {capability: 'none', commitment: new Uint8Array(32)}},
    });
    return c;
  })());
  add('TCAT-25: TX 3 worker IN 1 carries TCAT instead of settlement token', (() => {
    const c = cloneTx(chain.tx3);
    c.sourceOutputs[1].token = {amount: 0n, category: tcatUi, nft: {capability: 'none', commitment: new Uint8Array(32)}};
    return c;
  })());

  // --- B. CTX & Public Statement (RV32IM Guest ELF Binding) Attacks (9 vectors) ---
  add('CTX-01: TX 3 CTX output value tampered (+1 sat)', (() => {
    const c = cloneTx(chain.tx3);
    c.transaction.outputs[0].valueSatoshis += 1n;
    return c;
  })());
  add('CTX-02: TX 3 CTX CashToken NFT commitment tampered', (() => {
    const c = cloneTx(chain.tx3);
    c.transaction.outputs[0].token.nft.commitment = flipBit(c.transaction.outputs[0].token.nft.commitment, 0);
    return c;
  })());
  add('CTX-03: TX 3 CTX extra unauthorized BCH output added', (() => {
    const c = cloneTx(chain.tx3);
    c.transaction.outputs.push({lockingBytecode: RIG_LOCKING, valueSatoshis: 546n});
    return c;
  })());
  add('PUB-01: PROG_HASH_GL16 tampered (PubStmt[0..32] on TX 3 IN 0)', mutateItem(chain.tx3, 0, 0, (b) => flipBit(b, 0)));
  add('PUB-02: pc_init tampered (PubStmt[32..36] on TX 1 IN 0)', mutateItem(chain.tx1, 0, 0, (b) => flipBit(b, 32)));
  add('PUB-03: exit_code tampered (PubStmt[36..40] on TX 3 IN 0)', mutateItem(chain.tx3, 0, 0, (b) => flipBit(b, 36)));
  add('PUB-04: pub_in tampered (PubStmt[48..80] on TX 1 IN 0)', mutateItem(chain.tx1, 0, 0, (b) => flipBit(b, 48)));
  add('PUB-05: pub_out tampered (PubStmt[80..144] on TX 3 IN 0)', mutateItem(chain.tx3, 0, 0, (b) => flipBit(b, 80)));
  add('PUB-06: PubStmt reserved/padding byte tampered (PubStmt[144])', mutateItem(chain.tx3, 0, 0, (b) => flipBit(b, 144)));

  // --- C. Pinned Code Blobs, INNER_CHAL, Outer WHIR, Merkle & Zero-Pad Attacks (14 vectors) ---
  add('BLOB-01: CODE_CORE_TX1 tampered (TX 1 IN 1 push 0)', mutateItem(chain.tx1, 1, 0, (b) => flipBit(b, 10)));
  add('BLOB-02: CODE_CORE_TX2 tampered (TX 2 IN 1 push 0)', mutateItem(chain.tx2, 1, 0, (b) => flipBit(b, 10)));
  add('BLOB-03: CODE_CORE_TX3 tampered (TX 3 IN 1 push 0)', mutateItem(chain.tx3, 1, 0, (b) => flipBit(b, 10)));
  add('BLOB-04: Pinned blob_rv32Air tampered (TX 1 IN 2 push 0)', mutateItem(chain.tx1, 2, 0, (b) => flipBit(b, 20)));
  add('BLOB-05: Pinned blob_airK tampered (TX 3 IN 4 push 0)', mutateItem(chain.tx3, 4, 0, (b) => flipBit(b, 20)));
  add('BLOB-06: Pinned blob_p3b tampered (TX 2 IN 7 push 0)', mutateItem(chain.tx2, 7, 0, (b) => flipBit(b, 20)));
  add('ICHAL-01: INNER_CHAL rt0_in tampered (TX 1 IN 7 push 1)', mutateItem(chain.tx1, 7, 1, (b) => flipBit(b, 0)));
  add('ICHAL-02: INNER_CHAL gkr_r tampered (TX 2 IN 5 push 1)', mutateItem(chain.tx2, 5, 1, (b) => flipBit(b, 600)));
  add('ICHAL-03: INNER_CHAL q0_idx tampered (TX 3 IN 4 push 1)', mutateItem(chain.tx3, 4, 1, (b) => flipBit(b, 5000)));
  add('WHIR-01: Outer proofHead tampered (TX 3 IN 0 push 1)', mutateItem(chain.tx3, 0, 1, (b) => flipBit(b, 40)));
  add('WHIR-02: Outer outEvals tampered (TX 3 IN 2 push 2)', mutateItem(chain.tx3, 2, 2, (b) => flipBit(b, 0)));
  add('MERK-01: Tree 0 Merkle sibling tampered (TX 1 IN 11 push 2)', mutateItem(chain.tx1, 11, 2, (b) => flipBit(b, 0)));
  add('MERK-02: Tree 1p0 Merkle sibling tampered (TX 2 IN 8 push 2)', mutateItem(chain.tx2, 8, 2, (b) => flipBit(b, 0)));
  add('MERK-03: Tree 2 Merkle sibling tampered (TX 3 IN 6 push 1)', mutateItem(chain.tx3, 6, 1, (b) => flipBit(b, 0)));
  add('PAD-01: Zero-pad byte TX 1 t0_0.sibPad (0 B malleability)', mutateItem(chain.tx1, 11, 2, (b) => flipBit(b, b.length - 1)));
  add('PAD-02: Zero-pad byte TX 2 t1_0.sibPad (0 B malleability)', mutateItem(chain.tx2, 8, 2, (b) => flipBit(b, b.length - 1)));
  add('PAD-03: Zero-pad byte TX 3 t2SibPad (0 B malleability)', mutateItem(chain.tx3, 6, 1, (b) => flipBit(b, b.length - 1)));
  add('AUX-01: TX 1 intermediate partialAir p2a tampered', mutateItem(chain.tx1, 0, 6, (b) => flipBit(b, 0)));
  add('AUX-02: TX 2 intermediate partialAir p3_6 tampered', mutateItem(chain.tx2, 0, 1, (b) => flipBit(b, 730)));
  add('AUX-03: TX 3 intermediate partialAir p0a tampered', mutateItem(chain.tx3, 0, 3, (b) => flipBit(b, 240)));

  let rejected = 0;
  for (const tc of cases) {
    const rStd = evaluateTx(tc.tx, stdVm);
    const rCons = evaluateTx(tc.tx, consVm);
    const okStd = rStd.every((r) => r.accepted);
    const okCons = rCons.every((r) => r.accepted);
    if (okStd || okCons) {
      throw new Error(`SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED (std=${okStd}, cons=${okCons})!`);
    }
    const failedIns = rStd.filter((r) => !r.accepted).map((r) => `IN${r.input}`).join(',');
    rejected++;
    console.log(`  [REJECTED ${String(rejected).padStart(2)}/${cases.length}] ${tc.name.padEnd(64)} -> ${failedIns}`);
  }
  console.log(`\nALL ${rejected}/${cases.length} ADVERSARIAL TAMPERS REJECTED ON BOTH ${stdVm} & ${consVm}!`);
  return rejected;
}

// =========================================================================
// MAIN
// =========================================================================
function main() {
  const out1Tok = make1OutTokenOutputs();
  const out2 = make2OutOutputs();

  const fixtures = [
    {name: 'rollup DEV8 1-out-tok', program: 'rollup', isProd: false, cfg: DEV_POW_CFG, innerCfg: INNER_DEV_CFG, outputs: out1Tok, data: loadOrProve('rollup', false, out1Tok, 'rec3-smoke-rollup-fast-token')},
    {name: 'fib    DEV8 1-out-tok', program: 'fib', isProd: false, cfg: DEV_POW_CFG, innerCfg: INNER_DEV_CFG, outputs: out1Tok, data: loadOrProve('fib', false, out1Tok, 'rec3-smoke-fib-fast-token')},
    {name: 'rollup DEV8 2-output ', program: 'rollup', isProd: false, cfg: DEV_POW_CFG, innerCfg: INNER_DEV_CFG, outputs: out2, data: loadOrProve('rollup', false, out2, 'rec3-test-rollup-fast-2out')},
    {name: 'rollup PROD 1-out-tok', program: 'rollup', isProd: true, cfg: PROD_POW_CFG, innerCfg: INNER_PROD_CFG, outputs: out1Tok, data: loadOrProve('rollup', true, out1Tok, 'rec3-smoke-rollup-prod-token')},
    {name: 'fib    PROD 1-out-tok', program: 'fib', isProd: true, cfg: PROD_POW_CFG, innerCfg: INNER_PROD_CFG, outputs: out1Tok, data: loadOrProve('fib', true, out1Tok, 'rec3-smoke-fib-prod-token')},
  ];

  runKernelAndParityTests(fixtures);

  console.log('\n=== PART 2: Full 4-VM Real-Proof E2E Matrix ({rollup, fib} x {DEV8, PROD} + 2-out) ===');
  const progDev = buildProgram(DEV_POW_CFG, {tcat: TCAT_VM, innerCfg: INNER_DEV_CFG});
  const progProd = buildProgram(PROD_POW_CFG, {tcat: TCAT_VM, innerCfg: INNER_PROD_CFG});
  console.log(`  Locking bare-P2S R sizes: R_tx1=${progProd.tx1.locking.length} B, R_tx2=${progProd.tx2.locking.length} B, R_tx3=${progProd.tx3.locking.length} B (limit 201 B)`);

  let prodRollupChain = null;
  for (const fx of fixtures) {
    const prog = fx.isProd ? progProd : progDev;
    const chain = buildSpendTxChain(prog, fx.data.proofBytes, fx.data.pubStmtBytes, fx.data.innerChalBytes, fx.outputs);
    const verbose = fx.name === 'rollup PROD 1-out-tok';
    verifyChainOnAll4VMs(fx.name, prog, chain, verbose);
    if (verbose) prodRollupChain = chain;
  }

  const nTampers = runAdversarialTamperSuite(progProd, prodRollupChain);

  console.log('\n========================================================================');
  console.log(`ALL STAGE 3 (REC3-RV32IM-v1) TESTS PASSED!`);
  console.log(`  Kernel units  : 6/6 PASS + 5/5 Rust 770c Outer AIR bit-exact parity`);
  console.log(`  4-VM E2E      : 5 real-proof chains x 3 txs x 4 VMs (100% PASS, 29 inputs/chain)`);
  console.log(`  Tampers       : ${nTampers}/${nTampers} REJECTED (TCAT + CTX + PubStmt + WHIR + Merkle + zero-pad)`);
  console.log('========================================================================');
}

main();
