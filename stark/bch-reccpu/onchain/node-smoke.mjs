#!/usr/bin/env node
// Self-contained, zero-extra-dependency unmodified BCHN v29.2.0 regtest smoke-check
// for the 1-Hop `L0a/L0b (RV32IM) -> L1_PLONK` 11-input <= 96 KB BCH-2026 bare-P2S verifier
// (`128.21 b` conservative [BCIKS20] Johnson, immutable `RT_PRE`, CashToken NFT+FT `CTX`!).
//
// Proves end-to-end on stock BCHN v29.2.0 with mainnet relay policy (-acceptnonstdtxn=0)
// and Upgrade 12 (May 2026 CashVM) enabled from block 0:
//   [1/4] Bare-P2S standardness sanity probe (201 B allowed, 202 B rejected, 1 sat/B relay floor)
//   [2/4] Standard 11-output bare-P2S funding tx (120 B R.hex) + 11-input 95,985 B spending tx
//         accepted by testmempoolaccept, broadcast via sendrawtransaction, and mined by generatetoaddress
//   [3/4] Fresh-UTXO single-thread block-connect consensus (validateblocktemplate x N reps,
//         par=1, maxscriptcachesize=0, debug=bench median timing) and submitblock
//   [4/4] 11/11 live adversarial tampers on unspent UTXOs (CTX value, CTX token/locking,
//         PubStmtBytes, blob1 CODE_CORE, GKR4 proof, AIR outEvals, Tree_w sib, Tree_pre sib,
//         Tree2 leaf, zero-pad byte malleability, cross-program ELF attack) rejected by BOTH
//         mempool policy AND block consensus
//
// Usage:
//   node bch-zk-verifiers/stark/bch-reccpu/onchain/node-smoke.mjs \
//     [--stage 3a|3b|3b-p2] [--program <name>] [--prod | --dev8] [--token] [--reps 5] \
//     [--proof-dir <dir>] [--bchn-bin <dir-or-binary>] [--dry-run] [--keep-datadir]

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {encodeTransaction, hashTransactionUiOrder} from '@bitauth/libauth';
import {
  bytesToHex, hexToBytes, sleep, median,
  findBchn, startNode, createRigProfile,
} from './lib/bchn_rig.mjs';
import {
  buildProgram, buildSpendTx, N_INPUTS, INPUT_LABELS,
  PROG_HASH_ROLLUP_HEX, PROG_HASH_FIB_HEX,
  PROG_HASH_3B_HEX, RT_PRE_3B_PROD_HEX, RT_PRE_3B_DEV8_HEX,
  PROG_HASH_3B_P2_HEX, RT_PRE_3B_P2_PROD_HEX, RT_PRE_3B_P2_DEV8_HEX,
} from './tx.mjs';
import {PLONK_PROD_CFG, PLONK_DEV8_CFG} from './lib/l1_plonk_air_cashvm.mjs';
import {ctxOf} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_DIR = path.resolve(__dirname, '../prover');
const PROVER_BIN = path.join(PROVER_DIR, 'target/release/bch-reccpu-prover');

// -----------------------------------------------------------------------------
// CLI arguments
// -----------------------------------------------------------------------------

function parseArgs(argv) {
  const opts = {
    stage: '3a',       // '3a' (L0a M16) | '3b' (L0b 1-tree M19 8K RV32IM)
    program: null,     // default: 'rollup' for 3a, 'sha256' for 3b
    mode: 'prod',      // 'prod' (128.21b) | 'dev8' (pow=8)
    token: false,
    pinStatement: false,
    proofDir: null,
    bchnBin: null,
    reps: 5,
    dryRun: false,
    keepDatadir: false,
    help: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--prod') opts.mode = 'prod';
    else if (a === '--dev8' || a === '--dev' || a === '--fast') opts.mode = 'dev8';
    else if (a === '--token') opts.token = true;
    else if (a === '--pin-statement') opts.pinStatement = true;
    else if (a === '--dry-run') opts.dryRun = true;
    else if (a === '--keep-datadir') opts.keepDatadir = true;
    else if (a === '--help' || a === '-h') opts.help = true;
    else if (a === '--stage' && i + 1 < argv.length) opts.stage = argv[++i];
    else if (a === '--program' && i + 1 < argv.length) opts.program = argv[++i];
    else if (a === '--proof-dir' && i + 1 < argv.length) opts.proofDir = path.resolve(argv[++i]);
    else if (a === '--bchn-bin' && i + 1 < argv.length) opts.bchnBin = argv[++i];
    else if (a === '--reps' && i + 1 < argv.length) opts.reps = Math.max(1, Number(argv[++i]));
    else throw new Error(`Unknown or incomplete argument: ${a}`);
  }
  if (opts.stage !== '3a' && opts.stage !== '3b' && opts.stage !== '3b-p2' && opts.stage !== '5') {
    throw new Error(`Unsupported --stage "${opts.stage}" (expected "3a", "3b", "3b-p2", or "5")`);
  }
  if (!opts.program) {
    opts.program = opts.stage === '5'
      ? 'private_pool'
      : (opts.stage === '3b-p2' ? 'rust_rollup_pq_signed' : (opts.stage === '3b' ? 'sha256' : 'rollup'));
  }
  if (opts.stage === '3a') {
    if (opts.program !== 'rollup' && opts.program !== 'fib') {
      throw new Error(`Unsupported Stage 3a --program "${opts.program}" (expected "rollup" or "fib")`);
    }
  } else if (opts.stage === '3b') {
    const valid3b = ['sha256', 'rust_sha256', 'rust_rollup_compact'];
    if (!valid3b.includes(opts.program)) {
      throw new Error(`Unsupported Stage 3b --program "${opts.program}" (expected ${valid3b.join(' | ')})`);
    }
  } else if (opts.stage === '3b-p2') {
    const valid3bP2 = ['rust_rollup_p2', 'rust_rollup_pq_signed'];
    if (!valid3bP2.includes(opts.program)) {
      throw new Error(`Unsupported Stage 3b-p2 --program "${opts.program}" (expected ${valid3bP2.join(' | ')})`);
    }
  } else {
    const valid5 = ['private_pool', 'private_rollup', 'fib', 'rollup'];
    if (!valid5.includes(opts.program)) {
      throw new Error(`Unsupported Stage 5 --program "${opts.program}" (expected ${valid5.join(' | ')})`);
    }
  }
  return opts;
}

function printUsage() {
  console.log(`Usage: node bch-zk-verifiers/stark/bch-reccpu/onchain/node-smoke.mjs [options]

Options:
  --stage <3a|3b|3b-p2|5> Pipeline stage: 3a (L0a M16, default), 3b (L0b 8K RV32IM), 3b-p2 (L0b + P2), or 5 (Full B1-B3 ZK + P2)
  --program <name>        Guest program: 3a=[rollup|fib], 3b=[sha256|rust_sha256|rust_rollup_compact], 3b-p2=[rust_rollup_p2|rust_rollup_pq_signed], 5=[private_pool|private_rollup|fib|rollup]
  --pin-statement      R also fixes the public inputs/outputs, entry point and exit code
  --prod               Full 128.21b conservative [BCIKS20] Johnson PoW (pow=28) [default]
  --dev8               Fast dev PoW (pow=8)
  --token              Include a real on-chain CashToken NFT+FT output in CTX
  --proof-dir <dir>    Use a pre-generated L1_PLONK proof dir (outer_proof.bin + pub_stmt.bin)
  --bchn-bin <path>    Path to BCHN bin directory or bitcoind binary
  --reps <n>           validateblocktemplate timing repetitions (default: 5)
  --dry-run            Build exact funding/spending/tamper txs and verify via patched libauth
  --keep-datadir       Keep temporary regtest datadir after exit
  -h, --help           Show this help`);
}

// -----------------------------------------------------------------------------
// Walletless regtest rig profile (shared harness in `./lib/bchn_rig.mjs`)
// -----------------------------------------------------------------------------

const {
  RIG_LOCKING, RECIPIENT_LOCKING, RIG_CATEGORY, Rig,
} = createRigProfile({
  rigSeed: 'bch-reccpu-l1plonk node-smoke rig key v1',
  recipientSeed: 'bch-reccpu-l1plonk node-smoke recipient v1',
  coinbaseTag: 'bch-l1plonk-smoke',
  initBlocks: 103,
});

// -----------------------------------------------------------------------------
// Prover & transaction builders
// -----------------------------------------------------------------------------

function ensureProverBuilt() {
  if (fs.existsSync(PROVER_BIN)) return;
  console.log(`Building Rust prover (${PROVER_BIN})...`);
  execFileSync('cargo', ['build', '--release', '--manifest-path', path.join(PROVER_DIR, 'Cargo.toml')], {
    stdio: 'inherit',
  });
}

function makeOutputs(withToken) {
  return [
    {
      lockingBytecode: RECIPIENT_LOCKING,
      valueSatoshis: 190_000n,
      ...(withToken ? {
        token: {
          amount: 42_000_000n,
          category: RIG_CATEGORY,
          nft: {
            capability: 'mutable',
            commitment: hexToBytes('deadbeefcafebabe01020304'),
          },
        },
      } : {}),
    },
  ];
}

function makeFundingOutputs(locking, outputs) {
  // Input 0: 210,000 sats (+ CashToken if outputs[0] carries one)
  // Inputs 1..N_INPUTS-1: 10,000 sats each => total 300,000 sats (10 inputs)
  // Output 0: 190,000 sats => fee = 110,000 sats (~1.167 sat/B > 1.0 sat/B relay floor)
  const tokOut = outputs.find((o) => o.token);
  return Array.from({length: N_INPUTS}, (_, i) => ({
    lockingBytecode: locking,
    valueSatoshis: i === 0 ? 210_000n : 10_000n,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
}

function loadOrGenerateProofForProgram(stage, program, mode, token, ctxBytesHex, explicitProofDir = null) {
  const isProd = mode === 'prod';
  const powMode = isProd ? 'prod' : 'dev8';
  const stageTag = stage === '5' ? '5-' : (stage === '3b-p2' ? '3b-p2-' : (stage === '3b' ? '3b-' : ''));
  const suffix = `${stageTag}${program}-${powMode}${token ? '-token' : ''}`;
  const cacheName = `l1plonk-smoke-${suffix}-${ctxBytesHex.slice(0, 12)}`;
  const defaultDir = path.join(os.tmpdir(), cacheName);
  const readDir = (d) => {
    const rtJsonPath = path.join(d, 'rt_pre.json');
    const rtPreHex = fs.existsSync(rtJsonPath)
      ? JSON.parse(fs.readFileSync(rtJsonPath, 'utf8')).rt_pre
      : null;
    return {
      proofBytes: fs.readFileSync(path.join(d, 'outer_proof.bin')),
      pubStmtBytes: fs.readFileSync(path.join(d, 'pub_stmt.bin')),
      rtPreHex,
      proofDir: d,
    };
  };

  for (const d of [explicitProofDir, defaultDir]) {
    if (!d) continue;
    if (fs.existsSync(path.join(d, 'outer_proof.bin')) && fs.existsSync(path.join(d, 'pub_stmt.bin'))) {
      const pubStmt = fs.readFileSync(path.join(d, 'pub_stmt.bin'));
      if (pubStmt.length === 128 && bytesToHex(pubStmt.subarray(96, 128)) === ctxBytesHex) {
        return {...readDir(d), cached: true};
      }
      if (d === explicitProofDir) {
        console.log(`Note: --proof-dir ${d} has different ctx32; looking for/generating live-CTX proof into ${defaultDir}...`);
      }
    }
  }

  ensureProverBuilt();
  fs.mkdirSync(defaultDir, {recursive: true});
  const subCmd = stage === '5' ? 'prove-5' : (stage === '3b-p2' ? 'prove-3b-p2' : (stage === '3b' ? 'prove-3b' : 'prove-1hop'));
  console.log(`Generating ${isProd ? '128.21b production (pow=28)' : 'fast dev8 (pow=8)'} Stage ${stage.toUpperCase()} L1_PLONK proof (--program ${program}) -> ${defaultDir}...`);
  const t0 = performance.now();
  execFileSync(PROVER_BIN, [
    subCmd, '--program', program, '--pow', powMode, '--ctx', ctxBytesHex, '--out', defaultDir,
  ], {stdio: 'inherit'});
  const dt = ((performance.now() - t0) / 1000).toFixed(2);
  console.log(`L1_PLONK Stage ${stage.toUpperCase()} proof generated in ${dt}s.`);
  return {...readDir(defaultDir), cached: false};
}

function loadOrGenerateProof(opts, ctxBytesHex) {
  return loadOrGenerateProofForProgram(opts.stage, opts.program, opts.mode, opts.token, ctxBytesHex, opts.proofDir);
}

function rebaseSpendTx(built, fundingTxid, fundingOutputs) {
  const transaction = {
    ...built.transaction,
    inputs: built.transaction.inputs.map((inp, i) => ({
      ...inp,
      outpointTransactionHash: fundingTxid,
      outpointIndex: i,
    })),
  };
  const raw = encodeTransaction(transaction);
  const txid = hashTransactionUiOrder(raw);
  const inSats = fundingOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const outSats = transaction.outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  return {
    ...built,
    transaction,
    sourceOutputs: fundingOutputs,
    raw,
    txBytes: raw.length,
    txid,
    txidHex: bytesToHex(txid),
    feeSats: inSats - outSats,
  };
}

function flipBit(buf, byteIdx, mask = 1) {
  const out = Uint8Array.from(buf);
  out[byteIdx] ^= mask;
  return out;
}

function mutateItem(rebased, inIdx, itemIdx, fn) {
  const items = rebased.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  items[inIdx][itemIdx] = fn(items[inIdx][itemIdx]);
  const unl = items.map((its) => pushes(its));
  const transaction = {
    ...rebased.transaction,
    inputs: rebased.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: unl[i]})),
  };
  const raw = encodeTransaction(transaction);
  return {...rebased, items, unl, transaction, raw, txBytes: raw.length};
}

function buildTamperCases(rebased, withToken, crossProgTx = null, crossLabel = '') {
  return [
    {
      name: '1. Tampered CTX output value (+1 sat on out 0)',
      tx: (() => {
        const outputs = rebased.transaction.outputs.map((o, idx) => (
          idx === 0 ? {...o, valueSatoshis: o.valueSatoshis + 1n} : o
        ));
        const transaction = {...rebased.transaction, outputs};
        const raw = encodeTransaction(transaction);
        return {...rebased, transaction, raw, txBytes: raw.length};
      })(),
    },
    {
      name: withToken
        ? '2. Tampered CTX CashToken NFT commitment (out 0 bit flip)'
        : '2. Tampered CTX output locking bytecode (out 0 bit flip)',
      tx: (() => {
        const outputs = rebased.transaction.outputs.map((o, idx) => {
          if (idx !== 0) return o;
          if (withToken && o.token?.nft) {
            return {...o, token: {...o.token, nft: {...o.token.nft, commitment: flipBit(o.token.nft.commitment, 0)}}};
          }
          return {...o, lockingBytecode: flipBit(o.lockingBytecode, 5)};
        });
        const transaction = {...rebased.transaction, outputs};
        const raw = encodeTransaction(transaction);
        return {...rebased, transaction, raw, txBytes: raw.length};
      })(),
    },
    {
      name: '3. Tampered PubStmtBytes PROG_HASH (IN 0 push 0 bit flip)',
      tx: mutateItem(rebased, 0, 0, (b) => flipBit(b, 0)),
    },
    {
      name: '4. Tampered blob1 / CODE_CORE (IN 1 push 0 bit flip)',
      tx: mutateItem(rebased, 1, 0, (b) => flipBit(b, 10)),
    },
    {
      name: '5. Tampered GKR4 LogUp proof (IN 2 push 1 bit flip)',
      tx: mutateItem(rebased, 2, 1, (b) => flipBit(b, 0)),
    },
    {
      name: '6. Tampered L1_PLONK AIR outEvals (IN 3 push 1 bit flip)',
      tx: mutateItem(rebased, 3, 1, (b) => flipBit(b, 0)),
    },
    {
      name: '7. Tampered Tree_w Merkle sibling (IN 4 push 2 bit flip)',
      tx: mutateItem(rebased, 4, 2, (b) => flipBit(b, 0)),
    },
    {
      name: '8. Tampered Tree_pre Merkle sibling (IN 7 push 2 bit flip)',
      tx: mutateItem(rebased, 7, 2, (b) => flipBit(b, 0)),
    },
    {
      name: '9. Tampered Tree2 leaf (IN 9 push 2 bit flip)',
      tx: mutateItem(rebased, 9, 2, (b) => flipBit(b, 0)),
    },
    {
      name: '10. Tampered zero-pad byte (IN 5 sibs_w_B tail, 0 B malleability)',
      tx: mutateItem(rebased, 5, 1, (b) => flipBit(b, b.length - 1)),
    },
    ...(crossProgTx ? [{
      name: `11. CROSS-PROGRAM ATTACK (${crossLabel})`,
      tx: crossProgTx,
    }] : []),
  ];
}

function evalTxWithVm(vmName, txObj) {
  const perIn = [];
  let accepted = true;
  for (let i = 0; i < txObj.transaction.inputs.length; i++) {
    const progIn = {inputIndex: i, sourceOutputs: txObj.sourceOutputs, transaction: txObj.transaction};
    const r = evaluate(vmName, txObj.sourceOutputs[i].lockingBytecode, txObj.transaction.inputs[i].unlockingBytecode, progIn);
    perIn.push(r);
    if (!r.accepted) accepted = false;
  }
  return {accepted, perIn};
}

function printPerInputTable(txObj, vmName) {
  const res = evalTxWithVm(vmName, txObj);
  let maxOpPct = 0;
  let maxUnl = 0;
  let maxIterPct = 0;
  let totalOp = 0;
  let totalIters = 0;
  for (let i = 0; i < N_INPUTS; i++) {
    const uLen = txObj.transaction.inputs[i].unlockingBytecode.length;
    const budget = (uLen + 41) * 800;
    const pct = (res.perIn[i].opCost / budget) * 100;
    const iterBudget = Math.floor((uLen + 41) / 2);
    const iterPct = (res.perIn[i].iters / iterBudget) * 100;
    maxOpPct = Math.max(maxOpPct, pct);
    maxUnl = Math.max(maxUnl, uLen);
    maxIterPct = Math.max(maxIterPct, iterPct);
    totalOp += res.perIn[i].opCost;
    totalIters += res.perIn[i].iters;
    console.log(
      `  IN ${String(i).padStart(2)} ${INPUT_LABELS[i].padEnd(14)} unl=${String(uLen).padStart(5)} B  op=${String(res.perIn[i].opCost).padStart(7)} (${pct.toFixed(2).padStart(5)}%)  iters=${String(res.perIn[i].iters).padStart(3)}/${iterBudget} (${iterPct.toFixed(1).padStart(4)}%)  ${res.perIn[i].accepted ? 'PASS' : 'FAIL: ' + res.perIn[i].error}`,
    );
  }
  return {accepted: res.accepted, maxOpPct, maxUnl, maxIterPct, totalOp, totalIters};
}

const isScriptRejection = (reason) => /script-verify-flag|blk-bad-inputs|non-mandatory-script-verify-flag/i.test(reason || '');

// -----------------------------------------------------------------------------
// Main
// -----------------------------------------------------------------------------

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) {
    printUsage();
    return;
  }

  const outputs = makeOutputs(opts.token);
  const ctx = ctxOf(outputs);
  const ctxBytesHex = bytesToHex(ctx.bytes);
  const isProd = opts.mode === 'prod';
  const cfg = isProd ? PLONK_PROD_CFG : PLONK_DEV8_CFG;
  const loaded = loadOrGenerateProof(opts, ctxBytesHex);
  const otherProgram = opts.stage === '5'
    ? (opts.program === 'private_pool' ? 'private_rollup' : 'private_pool')
    : (opts.stage === '3b-p2'
      ? (opts.program === 'rust_rollup_p2' ? 'rust_rollup_pq_signed' : 'rust_rollup_p2')
      : (opts.stage === '3b'
        ? (opts.program === 'sha256' ? 'rust_sha256' : 'sha256')
        : (opts.program === 'rollup' ? 'fib' : 'rollup')));
  const loadedOther = loadOrGenerateProofForProgram(opts.stage, otherProgram, opts.mode, opts.token, ctxBytesHex);

  if (opts.stage === '5') {
    if (!loaded.rtPreHex || !loadedOther.rtPreHex) {
      throw new Error('Stage 5 requires rt_pre.json in both proof directories!');
    }
    if (loaded.rtPreHex !== loadedOther.rtPreHex) {
      throw new Error(`Stage 5 universal RT_PRE_5 mismatch: ${opts.program}=${loaded.rtPreHex} vs ${otherProgram}=${loadedOther.rtPreHex}`);
    }
    if (bytesToHex(loaded.pubStmtBytes.subarray(0, 40)) === bytesToHex(loadedOther.pubStmtBytes.subarray(0, 40))) {
      throw new Error('Stage 5 cross-program check requires two distinct PROG_HASH_GL16 values');
    }
  } else if (opts.stage === '3b' || opts.stage === '3b-p2') {
    const isP2 = opts.stage === '3b-p2';
    const hashMap = isP2 ? PROG_HASH_3B_P2_HEX : PROG_HASH_3B_HEX;
    const wantRtPre = isP2
      ? (isProd ? RT_PRE_3B_P2_PROD_HEX : RT_PRE_3B_P2_DEV8_HEX)
      : (isProd ? RT_PRE_3B_PROD_HEX : RT_PRE_3B_DEV8_HEX);
    if (!loaded.rtPreHex || !loadedOther.rtPreHex) {
      throw new Error(`Stage ${opts.stage} requires rt_pre.json in both proof directories!`);
    }
    if (loaded.rtPreHex !== loadedOther.rtPreHex) {
      throw new Error(`Stage ${opts.stage} universal RT_PRE mismatch: ${opts.program}=${loaded.rtPreHex} vs ${otherProgram}=${loadedOther.rtPreHex}`);
    }
    if (loaded.rtPreHex !== wantRtPre) {
      throw new Error(`Stage ${opts.stage} RT_PRE ${loaded.rtPreHex} differs from the published ${wantRtPre} (tx.mjs)`);
    }
    for (const [name, l] of [[opts.program, loaded], [otherProgram, loadedOther]]) {
      const got = bytesToHex(l.pubStmtBytes.subarray(0, 40));
      if (got !== hashMap[name]) {
        throw new Error(`Stage ${opts.stage} ${name}: program hash ${got} differs from the published ${hashMap[name]} (tx.mjs)`);
      }
    }
  }

  const progHashHex = opts.stage === '5'
    ? bytesToHex(loaded.pubStmtBytes.subarray(0, 40))
    : (opts.stage === '3b-p2'
      ? PROG_HASH_3B_P2_HEX[opts.program]
      : (opts.stage === '3b'
        ? PROG_HASH_3B_HEX[opts.program]
        : (opts.program === 'fib' ? PROG_HASH_FIB_HEX : PROG_HASH_ROLLUP_HEX)));
  const rtPreOpt = opts.stage === '5'
    ? {rtPre: loaded.rtPreHex}
    : (opts.stage === '3b-p2'
      ? {rtPre: isProd ? RT_PRE_3B_P2_PROD_HEX : RT_PRE_3B_P2_DEV8_HEX}
      : (opts.stage === '3b' ? {rtPre: isProd ? RT_PRE_3B_PROD_HEX : RT_PRE_3B_DEV8_HEX} : {}));
  const prog = buildProgram(cfg, {
    progHash: progHashHex,
    ...rtPreOpt,
    ...(opts.pinStatement ? {pinnedStatement: loaded.pubStmtBytes.subarray(0, 96)} : {}),
  });
  const built = buildSpendTx(prog, loaded.proofBytes, loaded.pubStmtBytes, outputs);
  const builtCrossProg = buildSpendTx(prog, loadedOther.proofBytes, loadedOther.pubStmtBytes, outputs, {allowProgHashMismatch: true});
  const crossLabel = `100% valid ${otherProgram}.elf proof vs ${opts.program}.elf-pinned R`;
  const fundingOutputs = makeFundingOutputs(prog.locking, outputs);

  const inSats = fundingOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const outSats = outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const feeSats = inSats - outSats;
  const feeRate = Number(feeSats) / built.txBytes;
  const score = built.txBytes + prog.locking.length * N_INPUTS;

  console.log('========================================================================');
  console.log(opts.stage === '5'
    ? 'Stage 5 Direct 1-Hop L0b Full B1-B3 ZK (4K RV32IM + Poseidon2 Precompile) -> L1_PLONK BCHN Smoke'
    : (opts.stage === '3b-p2'
      ? 'Stage 3B-P2 Direct 1-Hop L0b (8K RV32IM + Poseidon2 Precompile, Non-ZK) -> L1_PLONK BCHN Smoke'
      : (opts.stage === '3b'
        ? 'Stage 3B Direct 1-Hop L0b (8K RV32IM 1-Tree, Non-ZK) -> L1_PLONK BCHN Smoke'
        : '1-Hop L0a (RV32IM) -> L1_PLONK BCHN Regtest Smoke Check')));
  console.log('========================================================================');
  const modeDesc = opts.stage === '5'
    ? (isProd ? '128.21b prod Full B1-B3 Zero-Knowledge (zk_ok=true, pow=28)' : 'fast dev8 Full B1-B3 Zero-Knowledge (zk_ok=true, pow=8)')
    : ((opts.stage === '3b' || opts.stage === '3b-p2')
      ? (isProd ? '128.21b prod Verifiable Compute (Non-ZK, pow=28)' : 'fast dev8 Verifiable Compute (Non-ZK, pow=8)')
      : (isProd ? '128.21b prod conservative [BCIKS20] Johnson (pow=28)' : 'fast dev8 PoW (pow=8)'));
  console.log(`Program      : ${opts.program} (stage=${opts.stage}) | ${modeDesc}${opts.token ? ' + CashToken NFT/FT' : ''}`);
  console.log(`Proof dir    : ${loaded.proofDir} (${loaded.proofBytes.length.toLocaleString()} B outer, ${loaded.cached ? 'cached' : 'fresh'})`);
  console.log(`PROG_HASH    : ${prog.progHashHex} (pinned in R!)`);
  console.log(`RT_PRE       : ${prog.rtPreHex}`);
  console.log(`Locking R    : ${prog.locking.length} B bare P2S (limit 201 B) | h0=${bytesToHex(prog.h0)} (UNIVERSAL blob1, ${prog.codeCoreBlob.length} B)`);
  console.log(`Code blobs   : CODE_CORE=${prog.codeCoreBlob.length} B + GKR4=${prog.blobs.gkr4.length} B + L1_PLONK_AIR=${prog.blobs.air.length} B`);
  console.log(`Spending tx  : ${built.txBytes.toLocaleString()} B (limit 100,000 B) | score=${score.toLocaleString()} B | inputs=${N_INPUTS}`);
  console.log(`Fee          : ${feeSats.toLocaleString()} sats (${feeRate.toFixed(3)} sat/B, floor 1.000 sat/B; in=${inSats.toLocaleString()}, out=${outSats.toLocaleString()})`);

  if (built.txBytes > 100_000) throw new Error(`Spending tx ${built.txBytes} B exceeds 100,000 B standard limit!`);
  if (prog.locking.length > 201) throw new Error(`Locking R ${prog.locking.length} B exceeds 201 B bare P2S limit!`);
  if (feeRate < 1.1) throw new Error(`Fee rate ${feeRate.toFixed(3)} sat/B < 1.1 sat/B safety margin!`);

  // --- Dry-run mode (offline patched libauth check of exact funding + spending + 11 tampers) ---
  if (opts.dryRun) {
    const stdVm = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
    const consVm = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
    console.log(`\n[DRY-RUN] Verifying exact funding + spending + 11 tampered txs on ${stdVm} & ${consVm}:`);

    const mockRig = new Rig({rpc: null, debugLog: ''});
    const cbCoin = (h) => ({
      txid: hashTransactionUiOrder(rigCoinbase(h)),
      vout: 0,
      output: {lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h)},
    });
    if (opts.token) {
      const src = cbCoin(1);
      const token = {category: RIG_CATEGORY, amount: RIG_SUPPLY, nft: {capability: 'minting', commitment: new Uint8Array(0)}};
      const out = {lockingBytecode: RIG_LOCKING, valueSatoshis: src.output.valueSatoshis - 10_000n, token};
      const gTx = signRigInputs({
        version: 2,
        locktime: 0,
        inputs: [{outpointTransactionHash: src.txid, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0)}],
        outputs: [out],
      }, [src.output]);
      const gRaw = encodeTransaction(gTx);
      mockRig.faucet = {txid: hashTransactionUiOrder(gRaw), vout: 0, output: out};
    }
    mockRig.wallet = cbCoin(2);

    const fund = mockRig.fundingTx(fundingOutputs);
    const fundStd = evalTxWithVm(stdVm, {transaction: fund.tx, sourceOutputs: fund.sourceOutputs});
    const fundCons = evalTxWithVm(consVm, {transaction: fund.tx, sourceOutputs: fund.sourceOutputs});
    if (!fundStd.accepted || !fundCons.accepted) {
      throw new Error(`Funding tx failed libauth check! std=${fundStd.accepted} cons=${fundCons.accepted}`);
    }
    console.log(`  Funding tx   : ${fund.bytes} B, fee=${fund.feeSats} sats, txid=${fund.txidHex} -> ${stdVm}/${consVm} PASS`);

    const rebased = rebaseSpendTx(built, fund.txid, fundingOutputs);
    console.log(`  Spending txid: ${rebased.txidHex} (${rebased.txBytes} B)`);
    const stdSummary = printPerInputTable(rebased, stdVm);
    const consCheck = evalTxWithVm(consVm, rebased);
    if (!stdSummary.accepted || !consCheck.accepted) {
      throw new Error(`Spending tx failed libauth check! std=${stdSummary.accepted} cons=${consCheck.accepted}`);
    }
    console.log(`  => Honest tx PASS (${stdVm} & ${consVm}): maxUnl=${stdSummary.maxUnl} B | maxOp=${stdSummary.maxOpPct.toFixed(2)}% | maxIter=${stdSummary.maxIterPct.toFixed(1)}% | totalOp=${stdSummary.totalOp.toLocaleString()}`);

    const crossRebased = rebaseSpendTx(builtCrossProg, fund.txid, fundingOutputs);
    const tampers = buildTamperCases(rebased, opts.token, crossRebased, crossLabel);
    let rej = 0;
    console.log(`\n[DRY-RUN] Adversarial tamper checks (${tampers.length}/${tampers.length} must be REJECTED):`);
    for (const tc of tampers) {
      const rStd = evalTxWithVm(stdVm, tc.tx);
      const rCons = evalTxWithVm(consVm, tc.tx);
      if (rStd.accepted || rCons.accepted) {
        throw new Error(`SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED in dry-run!`);
      }
      const failedIns = rStd.perIn.map((x, i) => (x.accepted ? null : `IN${i}`)).filter(Boolean).join(',');
      rej++;
      console.log(`  [REJECTED] ${tc.name.padEnd(64)} -> ${failedIns}`);
    }

    const modeFlag = isProd ? '--prod' : '--dev8';
    const tokFlag = opts.token ? ' --token' : '';
    console.log(`\nDRY-RUN PASS: funding + honest (${rebased.txBytes} B, maxOp=${stdSummary.maxOpPct.toFixed(2)}%) ACCEPTED, ${rej}/${tampers.length} tampers REJECTED.`);
    console.log('\nRun live against unmodified BCHN:');
    console.log(`  BCHN_BIN=~/BCH-infra/bchn/bin node ${path.relative(process.cwd(), fileURLToPath(import.meta.url))} --stage ${opts.stage} --program ${opts.program} ${modeFlag}${tokFlag}`);
    return;
  }

  // --- Live unmodified BCHN v29.1.0 regtest mode ---
  const bin = findBchn(opts.bchnBin);
  if (!bin) {
    console.error('\nERROR: No stock Bitcoin Cash Node (bitcoind) binary found.');
    console.error('Checked: --bchn-bin, $BCHN_BIN, ~/BCH-infra/bchn/bin, ~/BCH-infra/bitcoin-cash-node-*/bin, PATH.');
    console.error('Or run offline patched-libauth verification with --dry-run.');
    process.exit(2);
  }

  console.log(`\nBCHN binary  : ${bin.bitcoind}`);
  console.log(`BCHN version : ${bin.version}`);

  let node = null;
  const onSig = async (sig) => {
    console.error(`\nReceived ${sig}, stopping bitcoind...`);
    if (node) await node.stop();
    process.exit(130);
  };
  process.once('SIGINT', () => onSig('SIGINT'));
  process.once('SIGTERM', () => onSig('SIGTERM'));

  try {
    node = await startNode(bin, {keepDatadir: opts.keepDatadir});
    const rig = new Rig(node);
    const rpc = node.rpc;
    await rig.init(opts.token);
    console.log(`Regtest node : pid=${node.pid}, height=${rig.height}, datadir=${node.datadir}`);

    const tma = async (raw) => {
      const t0 = performance.now();
      const r = await rpc.attempt('testmempoolaccept', [bytesToHex(raw)]);
      const ms = performance.now() - t0;
      if (!r.ok) return {allowed: false, reason: r.error, ms};
      const entry = r.result[0];
      return {allowed: entry.allowed === true, reason: entry['reject-reason'] ?? '', ms};
    };

    const sendRaw = async (raw) => {
      const r = await rpc.attempt('sendrawtransaction', bytesToHex(raw));
      if (!r.ok) return {sent: false, txid: null, reason: r.error};
      const expected = bytesToHex(hashTransactionUiOrder(raw));
      if (r.result !== expected) throw new Error(`TXID mismatch: BCHN=${r.result} vs libauth=${expected}`);
      return {sent: true, txid: r.result, reason: ''};
    };

    // [1/4] Standardness policy sanity probe (201 B allowed, 202 B rejected, 1 sat/B floor)
    const p201 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(201).fill(0x61), valueSatoshis: 10_000n}));
    const p202 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(202).fill(0x61), valueSatoshis: 10_000n}));
    const memInfo = await rpc.call('getmempoolinfo');
    const minRelaySatsPerKb = Math.round(memInfo.minrelaytxfee * 1e8);
    if (!p201.allowed || p202.allowed) {
      throw new Error(`Policy probe failed! 201B=${p201.allowed}(${p201.reason}), 202B=${p202.allowed}(${p202.reason})`);
    }
    console.log(`\n[1/4] Policy sanity probe PASS: 201 B bare-P2S ALLOWED, 202 B bare-P2S REJECTED (${p202.reason}), minrelaytxfee=${minRelaySatsPerKb} sat/kB`);

    // [2/4] Honest Relay Policy (testmempoolaccept + sendrawtransaction + generatetoaddress)
    const fund1 = rig.fundingTx(fundingOutputs);
    const f1Tma = await tma(fund1.raw);
    if (!f1Tma.allowed) throw new Error(`Funding tx rejected by mempool: ${f1Tma.reason}`);
    const f1Send = await sendRaw(fund1.raw);
    if (!f1Send.sent) throw new Error(`Funding tx sendrawtransaction failed: ${f1Send.reason}`);
    const f1Block = await rig.generate();
    if (!f1Block.txids.includes(fund1.txidHex)) throw new Error('Funding tx was not mined by generatetoaddress');

    const spend1 = rebaseSpendTx(built, fund1.txid, fundingOutputs);
    const s1Tma = await tma(spend1.raw);
    if (!s1Tma.allowed) throw new Error(`Spending tx REJECTED by testmempoolaccept: ${s1Tma.reason}`);
    const s1Send = await sendRaw(spend1.raw);
    if (!s1Send.sent) throw new Error(`Spending tx REJECTED by sendrawtransaction: ${s1Send.reason}`);
    const memEntry = await rpc.call('getmempoolentry', spend1.txidHex);
    if (memEntry.size !== spend1.txBytes) {
      throw new Error(`Mempool tx size mismatch: BCHN=${memEntry.size} vs encoded=${spend1.txBytes}`);
    }
    const s1Block = await rig.generate();
    if (!s1Block.txids.includes(spend1.txidHex)) throw new Error('Spending tx was not mined by generatetoaddress!');
    const leftover = await rpc.call('getrawmempool');
    if (leftover.length !== 0) throw new Error(`Mempool not empty after mining (${leftover.length} left)`);

    console.log(`[2/4] Relay policy & mining PASS:`);
    console.log(`      funding tx  : ${fund1.bytes} B (${N_INPUTS} x ${prog.locking.length} B bare-P2S) -> mempool ACCEPTED & mined`);
    console.log(`      spending tx : ${spend1.txBytes.toLocaleString()} B, txid=${spend1.txidHex}`);
    console.log(`      testmempoolaccept=ALLOWED (${s1Tma.ms.toFixed(2)} ms RPC), sendrawtransaction=OK, generatetoaddress=MINED`);

    // [3/4] Fresh-UTXO single-thread block-connect consensus (validateblocktemplate x reps + submitblock)
    const fund2 = rig.fundingTx(fundingOutputs);
    await rig.mine([fund2.raw]);
    const spend2 = rebaseSpendTx(built, fund2.txid, fundingOutputs);
    const block2 = rig.buildBlock([spend2.raw]);

    const benchMs = [];
    const rpcMs = [];
    for (let rep = 0; rep < opts.reps; rep++) {
      rig.markLog();
      const t0 = performance.now();
      const v = await rpc.attempt('validateblocktemplate', block2.hex);
      const wall = performance.now() - t0;
      if (!v.ok) throw new Error(`validateblocktemplate FAILED on rep ${rep + 1}: ${v.error}`);
      rpcMs.push(wall);
      await sleep(10);
      const ms = rig.readVerifyMs(N_INPUTS);
      if (ms !== null) benchMs.push(ms);
    }
    const sub2 = await rig.submit(block2);
    if (!sub2.accepted) throw new Error(`submitblock FAILED: ${sub2.reason}`);

    const medBench = benchMs.length ? median(benchMs) : null;
    const medRpc = median(rpcMs);
    console.log(`[3/4] Block-connect consensus PASS (fresh UTXOs, never in mempool, par=1, scriptcache=0):`);
    console.log(`      submitblock : ACCEPTED at height ${block2.height} (hash=${block2.hashUi.slice(0, 16)}...)`);
    if (medBench !== null) {
      console.log(`      BCHN Verify ${N_INPUTS} txins (debug=bench, ${benchMs.length}/${opts.reps} reps): median=${medBench.toFixed(2)} ms (min=${Math.min(...benchMs).toFixed(2)} ms, max=${Math.max(...benchMs).toFixed(2)} ms)`);
    }
    console.log(`      validateblocktemplate wall-clock (${opts.reps} reps): median=${medRpc.toFixed(2)} ms`);

    // [4/4] 11 Adversarial tampered transactions on fresh LIVE unspent UTXOs (both policy & block consensus!)
    const fund3 = rig.fundingTx(fundingOutputs);
    await rig.mine([fund3.raw]);
    const spend3 = rebaseSpendTx(built, fund3.txid, fundingOutputs);
    const cross3 = rebaseSpendTx(builtCrossProg, fund3.txid, fundingOutputs);
    const tampers = buildTamperCases(spend3, opts.token, cross3, crossLabel);

    console.log(`[4/4] Adversarial tamper suite on live unspent UTXOs (${tampers.length} cases, policy + block consensus):`);
    let rejected = 0;
    for (const tc of tampers) {
      const rPolicy = await tma(tc.tx.raw);
      if (rPolicy.allowed) {
        throw new Error(`SECURITY FAILURE! BCHN mempool ACCEPTED tampered tx: ${tc.name}`);
      }
      if (!isScriptRejection(rPolicy.reason)) {
        throw new Error(`Tamper "${tc.name}" rejected by non-script rule ("${rPolicy.reason}") instead of script failure!`);
      }
      const badBlock = rig.buildBlock([tc.tx.raw]);
      const rCons = await rpc.attempt('validateblocktemplate', badBlock.hex);
      if (rCons.ok) {
        throw new Error(`SECURITY FAILURE! BCHN consensus ACCEPTED tampered block: ${tc.name}`);
      }
      if (!isScriptRejection(rCons.error)) {
        throw new Error(`Tamper "${tc.name}" block rejected by non-script rule ("${rCons.error}")!`);
      }
      rejected++;
      console.log(`      [REJECTED] ${tc.name}`);
      console.log(`                 policy="${rPolicy.reason}" | consensus="${rCons.error}"`);
    }

    if (hasPatchedLibauth) {
      const libStd = evalTxWithVm('bchStdPatched', spend1);
      const maxOpPct = Math.max(...libStd.perIn.map((r, i) => (r.opCost / ((spend1.transaction.inputs[i].unlockingBytecode.length + 41) * 800)) * 100));
      const totalOp = libStd.perIn.reduce((a, r) => a + r.opCost, 0);
      console.log(`\nLibauth cross-check (bchStdPatched): PASS | maxOp=${maxOpPct.toFixed(2)}% | totalOp=${totalOp.toLocaleString()}`);
    }

    console.log('\n========================================================================');
    console.log(`ALL BCHN SMOKE CHECKS PASSED!`);
    console.log(`  Node       : ${bin.version} (regtest, upgrade12=0, acceptnonstdtxn=0, par=1)`);
    console.log(`  Tx         : ${spend1.txBytes.toLocaleString()} B | ${N_INPUTS} inputs | R=${prog.locking.length} B | fee=${feeSats.toLocaleString()} sats (${feeRate.toFixed(2)} sat/B)`);
    console.log(`  Mempool    : ACCEPTED & MINED`);
    console.log(`  Consensus  : BLOCK CONNECTED${medBench !== null ? ` (median single-thread script check: ${medBench.toFixed(2)} ms)` : ''}`);
    console.log(`  Tampers    : ${rejected}/${tampers.length} REJECTED (both policy & consensus script failures)`);
    console.log('========================================================================');
  } finally {
    if (node) await node.stop();
  }
}

main().catch((err) => {
  console.error('\nFAILED:', err?.stack || err);
  process.exit(1);
});
