#!/usr/bin/env node
// Self-contained, zero-extra-dependency unmodified BCHN v29.1.0 regtest smoke-check
// for Stage 3 (`REC3-RV32IM-v1`): 3-Tx Chained Unforgeable `TCAT` CashTokens Verifier
// settling REAL compiled RISC-V (`RV32IM`) ELF binaries (`rollup_transfer.elf`, `fibonacci.elf`)
// at 128.63-bit conservative `[BCIKS20]` Johnson soundness in ONE SINGLE BCH-2026 BLOCK!
//
// Proves end-to-end on stock BCHN v29.1.0 with mainnet relay policy (-acceptnonstdtxn=0)
// and Upgrade 12 (May 2026 CashVM) enabled from block 0:
//   1. Bare-P2S standardness sanity probe (201 B allowed, 202 B rejected, 1 sat/B relay floor)
//   2. Genesis tx minting `TCAT || 0x02` baton (locked to 70 B `R_tx1`) + worker funding tx
//   3. 3-Tx 0-conf chain (`TX 1 -> TX 2 -> TX 3`, ALL <= 95 KB <= 100 KB) accepted by
//      `testmempoolaccept` & `sendrawtransaction` in mempool and MINED TOGETHER IN 1 SINGLE BLOCK!
//   4. Fresh-UTXO single-block consensus check (`validateblocktemplate` x N reps, single-threaded
//      `par=1` with `maxscriptcachesize=0` + `debug=bench` timing across all 29 txins) + `submitblock`
//   5. 12/12 adversarial tampers on live unspent UTXOs (forged P2PKH tickets at R_tx2 & R_tx3,
//      step-skip 0x01->TX 3, unburned TCAT in TX 3, baton drain on TX 1 OUT 0, H_1/H_2 mismatch,
//      CTX, PROG_HASH_GL16/PubStmt, INNER_CHAL, CODE_CORE, Merkle sibling, zero-pad byte)
//      REJECTED by BOTH mempool policy AND block-connect consensus (script failures)!
//
// Usage:
//   node onchain/node-smoke.mjs [--program rollup|fib] [--prod | --fast] [--token] [--reps 5]
//                               [--proof-dir <dir>] [--bchn-bin <dir-or-binary>]
//                               [--dry-run] [--keep-datadir]

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import net from 'node:net';
import {execFileSync, spawn, spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {
  bigIntToVmNumber,
  encodeDataPush,
  encodeTransaction,
  generateSigningSerializationBch,
  hash160,
  hash256,
  hashTransactionUiOrder,
  lockingBytecodeToCashAddress,
  secp256k1,
  sha256,
} from '@bitauth/libauth';
import {
  buildProgram, buildSpendTxChain, TX1_N_INPUTS, TX2_N_INPUTS, TX3_N_INPUTS,
} from './tx.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {pushes} from './lib/asm.mjs';
import {evaluateTx, hasPatchedLibauth} from './lib/vm.mjs';
import {DEV_POW_CFG, PROD_POW_CFG} from './lib/js_ref.mjs';
import {INNER_DEV_CFG, INNER_PROD_CFG} from './lib/outer_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_DIR = path.resolve(__dirname, '../prover');
const PROVER_BIN = path.join(PROVER_DIR, 'target/release/recursive-rv32im-prover');

const TOTAL_INPUTS = TX1_N_INPUTS + TX2_N_INPUTS + TX3_N_INPUTS; // 12 + 9 + 8 = 29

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

// -----------------------------------------------------------------------------
// CLI arguments
// -----------------------------------------------------------------------------
function parseArgs(argv) {
  const opts = {
    program: 'rollup', // 'rollup' | 'fib'
    mode: 'prod',      // 'prod' | 'fast'
    token: false,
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
    else if (a === '--fast') opts.mode = 'fast';
    else if (a === '--token') opts.token = true;
    else if (a === '--dry-run') opts.dryRun = true;
    else if (a === '--keep-datadir') opts.keepDatadir = true;
    else if (a === '--help' || a === '-h') opts.help = true;
    else if (a === '--program' && i + 1 < argv.length) opts.program = argv[++i];
    else if (a === '--proof-dir' && i + 1 < argv.length) opts.proofDir = path.resolve(argv[++i]);
    else if (a === '--bchn-bin' && i + 1 < argv.length) opts.bchnBin = argv[++i];
    else if (a === '--reps' && i + 1 < argv.length) opts.reps = Math.max(1, Number(argv[++i]));
    else throw new Error(`Unknown or incomplete argument: ${a}`);
  }
  return opts;
}

function printUsage() {
  console.log(`Usage: node onchain/node-smoke.mjs [options]

Options:
  --program <name>     Guest RISC-V ELF: rollup (default) or fib
  --prod               Full 128.63-bit production PoW (conservative [BCIKS20] Johnson) [default]
  --fast               Fast dev PoW (pow=8, ~6.8s prove)
  --token              Include a separate-category CashToken NFT+FT settlement output in TX 3 CTX
  --proof-dir <dir>    Use a pre-generated recursive proof directory (outer_proof.bin + pub_stmt.bin + ...)
  --bchn-bin <path>    Path to BCHN bin directory or bitcoind binary
  --reps <n>           validateblocktemplate timing repetitions (default: 5)
  --dry-run            Build exact Genesis/Funding/TX1/TX2/TX3/Tamper txs & verify via patched libauth
  --keep-datadir       Keep temporary regtest datadir after exit
  -h, --help           Show this help`);
}

// -----------------------------------------------------------------------------
// Byte & crypto helpers (walletless regtest rig)
// -----------------------------------------------------------------------------
const utf8 = (s) => new TextEncoder().encode(s);
const bytesToHex = (b) => Buffer.from(b).toString('hex');
const hexToBytes = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
const cat = (...arrs) => {
  const out = new Uint8Array(arrs.reduce((n, x) => n + x.length, 0));
  let off = 0;
  for (const x of arrs) { out.set(x, off); off += x.length; }
  return out;
};
const u32le = (n) => {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n >>> 0, true);
  return b;
};
const varint = (n) => (
  n < 0xfd ? Uint8Array.of(n)
    : n <= 0xffff ? Uint8Array.of(0xfd, n & 0xff, n >> 8)
      : cat(Uint8Array.of(0xfe), u32le(n))
);
const rev = (b) => Uint8Array.from(b).reverse();
const cmpBytes = (a, b) => Buffer.compare(a, b);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const median = (xs) => {
  const s = [...xs].sort((a, b) => a - b);
  const n = s.length;
  return n % 2 ? s[(n - 1) >> 1] : (s[n / 2 - 1] + s[n / 2]) / 2;
};

const RIG_KEY = sha256.hash(utf8('recursive-rv32im node-smoke rig key v1'));
const RIG_PUBKEY = (() => {
  const p = secp256k1.derivePublicKeyCompressed(RIG_KEY);
  if (typeof p === 'string') throw new Error(p);
  return p;
})();
const RIG_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RIG_PUBKEY), Uint8Array.of(0x88, 0xac));
const RIG_ADDRESS = (() => {
  const a = lockingBytecodeToCashAddress({bytecode: RIG_LOCKING, prefix: 'bchreg'});
  if (typeof a === 'string') throw new Error(a);
  return a.address;
})();

const RECIPIENT_KEY = sha256.hash(utf8('recursive-rv32im node-smoke recipient v1'));
const RECIPIENT_PUBKEY = (() => {
  const p = secp256k1.derivePublicKeyCompressed(RECIPIENT_KEY);
  if (typeof p === 'string') throw new Error(p);
  return p;
})();
const RECIPIENT_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RECIPIENT_PUBKEY), Uint8Array.of(0x88, 0xac));

const SIGHASH_ALL_FORKID = 0x41;
const COINBASE_TAG = utf8('recursive-rv32im-smoke');

const scriptNum = (n) => (
  n === 0 ? Uint8Array.of(0)
    : n <= 16 ? Uint8Array.of(0x50 + n)
      : encodeDataPush(bigIntToVmNumber(BigInt(n)))
);
const subsidy = (h) => {
  const halvings = Math.floor(h / 150);
  return halvings >= 64 ? 0n : 5_000_000_000n >> BigInt(halvings);
};

function rigCoinbase(h) {
  return encodeTransaction({
    version: 2,
    locktime: 0,
    inputs: [{
      outpointTransactionHash: new Uint8Array(32),
      outpointIndex: 0xffffffff,
      sequenceNumber: 0xffffffff,
      unlockingBytecode: cat(scriptNum(h), encodeDataPush(COINBASE_TAG)),
    }],
    outputs: [{lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h)}],
  });
}

// Two distinct deterministic CashToken genesis categories:
//   - RIG_CATEGORY (from block 1 coinbase): settlement NFT+FT token for `--token` mode
//   - TCAT_UI      (from block 3 coinbase): unforgeable `TCAT` verification ticket category!
const RIG_CATEGORY = hashTransactionUiOrder(rigCoinbase(1));
const RIG_SUPPLY = 1n << 62n;
const TCAT_UI = hashTransactionUiOrder(rigCoinbase(3));
const TCAT_VM = rev(TCAT_UI);

function signRigInputs(tx, sourceOutputs) {
  const inputs = tx.inputs.map((input, i) => {
    const digest = hash256(generateSigningSerializationBch(
      {inputIndex: i, sourceOutputs, transaction: tx},
      {coveredBytecode: RIG_LOCKING, signingSerializationType: Uint8Array.of(SIGHASH_ALL_FORKID)},
    ));
    const sig = secp256k1.signMessageHashSchnorr(RIG_KEY, digest);
    if (typeof sig === 'string') throw new Error(sig);
    return {
      ...input,
      unlockingBytecode: cat(
        encodeDataPush(cat(sig, Uint8Array.of(SIGHASH_ALL_FORKID))),
        encodeDataPush(RIG_PUBKEY),
      ),
    };
  });
  return {...tx, inputs};
}

function merkleRoot(ids) {
  let level = ids;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) {
      next.push(hash256(cat(level[i], level[i + 1] ?? level[i])));
    }
    level = next;
  }
  return level[0];
}

// -----------------------------------------------------------------------------
// BCHN binary discovery, node lifecycle, and RPC client
// -----------------------------------------------------------------------------
function findBchn(explicitPath) {
  const candidates = [];
  const pushCandidate = (p) => {
    if (!p) return;
    if (fs.existsSync(p) && fs.statSync(p).isDirectory()) candidates.push(path.join(p, 'bitcoind'));
    else candidates.push(p);
  };
  pushCandidate(explicitPath);
  pushCandidate(process.env.BCHN_BIN);
  pushCandidate(path.join(os.homedir(), 'BCH-infra', 'bitcoin-cash-node-29.1.0', 'bin'));
  const infraDir = path.join(os.homedir(), 'BCH-infra');
  if (fs.existsSync(infraDir)) {
    const dirs = fs.readdirSync(infraDir).filter((d) => d.startsWith('bitcoin-cash-node-')).sort().reverse();
    for (const d of dirs) pushCandidate(path.join(infraDir, d, 'bin'));
  }
  const which = spawnSync('which', ['bitcoind'], {encoding: 'utf8'});
  if (which.status === 0 && which.stdout.trim()) pushCandidate(which.stdout.trim());

  const tried = [];
  for (const bin of candidates) {
    if (!bin || tried.includes(bin)) continue;
    tried.push(bin);
    if (!fs.existsSync(bin)) continue;
    const r = spawnSync(bin, ['-version'], {encoding: 'utf8', timeout: 15_000});
    const version = (r.stdout || '').split('\n')[0].trim();
    if (r.status === 0 && /^Bitcoin Cash Node/.test(version)) return {bitcoind: bin, version};
  }
  return null;
}

function freePort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.once('error', reject);
    srv.listen(0, '127.0.0.1', () => {
      const addr = srv.address();
      const port = typeof addr === 'object' && addr ? addr.port : 0;
      srv.close(() => resolve(port));
    });
  });
}

class RpcError extends Error {
  constructor(method, code, text) {
    super(`${method}: (${code}) ${text}`);
    this.method = method;
    this.code = code;
    this.text = text;
  }
}

class Rpc {
  constructor(datadir, port) {
    this.datadir = datadir;
    this.port = port;
    this.auth = '';
  }
  cookie() {
    if (!this.auth) {
      const raw = fs.readFileSync(path.join(this.datadir, 'regtest', '.cookie'), 'utf8').trim();
      this.auth = 'Basic ' + Buffer.from(raw).toString('base64');
    }
    return this.auth;
  }
  async call(method, ...params) {
    const r = await fetch(`http://127.0.0.1:${this.port}/`, {
      method: 'POST',
      headers: {'content-type': 'application/json', authorization: this.cookie()},
      body: JSON.stringify({jsonrpc: '1.0', id: 1, method, params}),
    });
    const j = await r.json();
    if (j.error) throw new RpcError(method, j.error.code, j.error.message);
    return j.result;
  }
  async attempt(method, ...params) {
    try {
      return {ok: true, result: await this.call(method, ...params)};
    } catch (e) {
      if (e instanceof RpcError) return {ok: false, error: e.text, code: e.code};
      throw e;
    }
  }
}

function buildNodeConf(rpcPort, p2pPort) {
  return [
    'regtest=1',
    '[regtest]',
    `rpcport=${rpcPort}`,
    `port=${p2pPort}`,
    'rpcbind=127.0.0.1',
    'rpcallowip=127.0.0.1',
    'listen=0',
    'dnsseed=0',
    'connect=0',
    'disablewallet=1',
    'server=1',
    'txindex=0',
    'upgrade12activationheight=0',
    'acceptnonstdtxn=0',
    'maxscriptcachesize=0',
    'maxsigcachesize=0',
    'par=1',
    'debug=bench',
    'logtimemicros=1',
    'printtoconsole=0',
    'persistmempool=0',
    'rpcservertimeout=3600',
  ];
}

async function startNode(bin, {keepDatadir = false} = {}) {
  const datadir = fs.mkdtempSync(path.join(os.tmpdir(), 'rec3-rv32im-bchn-'));
  let rpcPort, p2pPort;
  try {
    rpcPort = await freePort();
    p2pPort = await freePort();
  } catch (e) {
    fs.rmSync(datadir, {recursive: true, force: true});
    throw e;
  }
  fs.writeFileSync(path.join(datadir, 'bitcoin.conf'), buildNodeConf(rpcPort, p2pPort).join('\n') + '\n');

  const child = spawn(bin.bitcoind, [`-datadir=${datadir}`], {stdio: 'ignore'});
  let exited = false;
  const gone = new Promise((resolve) => child.once('exit', () => { exited = true; resolve(); }));
  const kill = () => { if (!exited) child.kill('SIGTERM'); };
  process.once('exit', kill);

  const rpc = new Rpc(datadir, rpcPort);
  let stopped = false;
  const stop = async () => {
    if (stopped) return;
    stopped = true;
    if (!exited) {
      try { await rpc.call('stop'); } catch { kill(); }
      let timer;
      await Promise.race([gone, new Promise((r) => { timer = setTimeout(r, 30_000); })]);
      clearTimeout(timer);
      if (!exited) { child.kill('SIGKILL'); await gone; }
    }
    process.removeListener('exit', kill);
    if (!keepDatadir) fs.rmSync(datadir, {recursive: true, force: true});
  };

  for (let i = 0; i < 300; i++) {
    if (exited) break;
    try {
      if (fs.existsSync(path.join(datadir, 'regtest', '.cookie'))) {
        await rpc.call('getblockcount');
        break;
      }
    } catch { /* still starting */ }
    await sleep(100);
    if (i === 299) {
      await stop();
      throw new Error(`BCHN did not answer RPC within 30s (datadir ${datadir})`);
    }
  }
  if (exited) {
    stopped = true;
    process.removeListener('exit', kill);
    const logPath = path.join(datadir, 'regtest', 'debug.log');
    const tail = fs.existsSync(logPath) ? fs.readFileSync(logPath, 'utf8').slice(-800) : '';
    if (!keepDatadir) fs.rmSync(datadir, {recursive: true, force: true});
    throw new Error(`BCHN exited during startup (code ${child.exitCode}).\n${tail}`);
  }

  const info = await rpc.call('getblockchaininfo');
  if (info.chain !== 'regtest' || info.blocks !== 0) {
    await stop();
    throw new Error(`Expected fresh regtest chain, got chain=${info.chain} blocks=${info.blocks}`);
  }
  return {
    rpc, datadir, debugLog: path.join(datadir, 'regtest', 'debug.log'),
    version: bin.version, pid: child.pid ?? 0, stop,
  };
}

class Rig {
  constructor(node) {
    this.node = node;
    this.rpc = node.rpc;
    this.tip = new Uint8Array(32);
    this.height = 0;
    this.time = 0;
    this.bits = 0x207fffff;
    this.wallet = null;
    this.faucet = null;
    this.tcatBaton = null; // {hash, index, valueSatoshis, output}
    this.logPos = 0;
  }

  async sync() {
    const info = await this.rpc.call('getblockchaininfo');
    const hdr = await this.rpc.call('getblockheader', info.bestblockhash);
    this.height = info.blocks;
    this.tip = rev(hexToBytes(info.bestblockhash));
    this.time = Math.max(hdr.time, this.time);
    this.bits = parseInt(hdr.bits, 16);
  }

  buildBlock(txs) {
    const height = this.height + 1;
    const cb = rigCoinbase(height);
    const sorted = txs.map((raw) => ({raw, id: hash256(raw)})).sort((a, b) => cmpBytes(rev(a.id), rev(b.id)));
    const root = merkleRoot([hash256(cb), ...sorted.map((t) => t.id)]);
    const time = Math.max(this.time + 1, Math.floor(Date.now() / 1000) - 3600);
    const target = BigInt(this.bits & 0xffffff) << BigInt(8 * ((this.bits >>> 24) - 3));
    let header, hash;
    for (let nonce = 0; ; nonce++) {
      header = cat(u32le(0x20000000), this.tip, root, u32le(time), u32le(this.bits), u32le(nonce));
      hash = hash256(header);
      if (BigInt('0x' + bytesToHex(rev(hash))) <= target) break;
    }
    const body = cat(header, varint(1 + sorted.length), cb, ...sorted.map((t) => t.raw));
    return {
      hex: bytesToHex(body), hashUi: bytesToHex(rev(hash)), height, time,
      bytes: body.length, txids: sorted.map((t) => bytesToHex(rev(t.id))),
    };
  }

  async submit(block) {
    const r = await this.rpc.attempt('submitblock', block.hex);
    const best = await this.rpc.call('getbestblockhash');
    const accepted = best === block.hashUi;
    if (accepted) {
      this.tip = rev(hexToBytes(block.hashUi));
      this.height = block.height;
      this.time = block.time;
    }
    return {accepted, reason: r.ok ? r.result : r.error};
  }

  async mine(txs = []) {
    const b = this.buildBlock(txs);
    const s = await this.submit(b);
    if (!s.accepted) throw new Error(`submitblock failed at height ${b.height}: ${s.reason}`);
    return b;
  }

  async generate() {
    const [hash] = await this.rpc.call('generatetoaddress', 1, RIG_ADDRESS);
    const block = await this.rpc.call('getblock', hash, 1);
    await this.sync();
    return {hash, txids: block.tx};
  }

  makeTcatGenesisTx(rTx1Locking) {
    // Spends mature block 3 coinbase (vout=0) -> mints TCAT || 0x02 baton locked to R_tx1 on OUT 0!
    const src = {
      txid: hashTransactionUiOrder(rigCoinbase(3)),
      vout: 0,
      output: {lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(3)},
    };
    const batonOut = {
      lockingBytecode: rTx1Locking,
      valueSatoshis: 1_000n,
      token: {amount: 0n, category: TCAT_UI, nft: {capability: 'minting', commitment: new Uint8Array(0)}},
    };
    const changeOut = {
      lockingBytecode: RIG_LOCKING,
      valueSatoshis: src.output.valueSatoshis - 1_000n - 2_000n,
    };
    const tx = signRigInputs({
      version: 2,
      locktime: 0,
      inputs: [{outpointTransactionHash: src.txid, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0)}],
      outputs: [batonOut, changeOut],
    }, [src.output]);
    const raw = encodeTransaction(tx);
    const txid = hashTransactionUiOrder(raw);
    return {
      tx, sourceOutputs: [src.output], raw, txid, txidHex: bytesToHex(txid), bytes: raw.length,
      batonOutpoint: {hash: txid, index: 0, valueSatoshis: 1_000n, output: batonOut},
    };
  }

  async init(needTokenFaucet, rTx1Locking) {
    await this.sync();
    // Mine 104 blocks so coinbases 1, 2, 3 are all mature (>= 100 confs).
    for (let i = 0; i < 104; i++) await this.mine();
    const cbCoin = (h) => ({
      txid: hashTransactionUiOrder(rigCoinbase(h)),
      vout: 0,
      output: {lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h)},
    });
    if (needTokenFaucet) {
      const src = cbCoin(1);
      const token = {category: RIG_CATEGORY, amount: RIG_SUPPLY, nft: {capability: 'minting', commitment: new Uint8Array(0)}};
      const out = {lockingBytecode: RIG_LOCKING, valueSatoshis: src.output.valueSatoshis - 10_000n, token};
      const tx = signRigInputs({
        version: 2, locktime: 0,
        inputs: [{outpointTransactionHash: src.txid, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0)}],
        outputs: [out],
      }, [src.output]);
      const raw = encodeTransaction(tx);
      await this.mine([raw]);
      this.faucet = {txid: hashTransactionUiOrder(raw), vout: 0, output: out};
    }
    this.wallet = cbCoin(2);
    // Mint TCAT || 0x02 baton locked to R_tx1
    const gen = this.makeTcatGenesisTx(rTx1Locking);
    await this.mine([gen.raw]);
    this.tcatBaton = gen.batonOutpoint;
    return gen;
  }

  fundingTx(outputs) {
    const hasTokens = outputs.some((o) => o.token);
    if (hasTokens && !this.faucet) throw new Error('Token faucet not initialized');
    const spent = [this.wallet, ...(hasTokens ? [this.faucet] : [])];
    const cut = outputs.reduce((acc, o) => acc + (o.token?.amount ?? 0n), 0n);
    const faucetBack = hasTokens
      ? {...this.faucet.output, token: {...this.faucet.output.token, amount: this.faucet.output.token.amount - cut}}
      : null;
    const need = outputs.reduce((acc, o) => acc + o.valueSatoshis, 0n);

    const build = (fee) => {
      const change = {lockingBytecode: RIG_LOCKING, valueSatoshis: this.wallet.output.valueSatoshis - need - fee};
      if (change.valueSatoshis < 100_000n) throw new Error('Rig wallet exhausted');
      const outs = [...outputs, change, ...(faucetBack ? [faucetBack] : [])];
      const tx = signRigInputs({
        version: 2, locktime: 0,
        inputs: spent.map((c) => ({
          outpointTransactionHash: c.txid, outpointIndex: c.vout, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0),
        })),
        outputs: outs,
      }, spent.map((c) => c.output));
      return {tx, raw: encodeTransaction(tx), change, changeIndex: outputs.length, faucetIndex: outs.length - 1};
    };

    const size = build(0n).raw.length;
    const feeSats = BigInt(2 * size);
    const b = build(feeSats);
    const txid = hashTransactionUiOrder(b.raw);
    this.wallet = {txid, vout: b.changeIndex, output: b.change};
    if (faucetBack) this.faucet = {txid, vout: b.faucetIndex, output: faucetBack};
    return {
      tx: b.tx, sourceOutputs: spent.map((c) => c.output), raw: b.raw,
      txid, txidHex: bytesToHex(txid), bytes: b.raw.length, feeSats,
    };
  }

  probeTx(output) {
    const wallet = this.wallet;
    const faucet = this.faucet;
    try { return this.fundingTx([output]).raw; }
    finally { this.wallet = wallet; this.faucet = faucet; }
  }

  markLog() {
    this.logPos = fs.statSync(this.node.debugLog).size;
  }

  readVerifyMs(txins) {
    const size = fs.statSync(this.node.debugLog).size;
    if (size <= this.logPos) return null;
    const fd = fs.openSync(this.node.debugLog, 'r');
    const buf = Buffer.alloc(size - this.logPos);
    fs.readSync(fd, buf, 0, buf.length, this.logPos);
    fs.closeSync(fd);
    this.logPos = size;
    const hits = [...buf.toString('utf8').matchAll(/- Verify (\d+) txins: ([\d.]+)ms/g)]
      .filter((m) => Number(m[1]) === txins);
    return hits.length ? Number(hits[hits.length - 1][2]) : null;
  }
}

// -----------------------------------------------------------------------------
// Prover, funding layout & 3-tx chain builders
// -----------------------------------------------------------------------------
function ensureProverBuilt() {
  if (fs.existsSync(PROVER_BIN)) return;
  console.log(`Building Rust prover (${PROVER_BIN})...`);
  execFileSync('cargo', ['build', '--release', '--manifest-path', path.join(PROVER_DIR, 'Cargo.toml')], {stdio: 'inherit'});
}

function makeTx3Outputs(withToken) {
  return [{
    lockingBytecode: RECIPIENT_LOCKING,
    valueSatoshis: 190_000n,
    ...(withToken ? {
      token: {
        amount: 42_000_000n,
        category: RIG_CATEGORY,
        nft: {capability: 'mutable', commitment: hexToBytes('deadbeefcafebabe01020304')},
      },
    } : {}),
  }];
}

function makeWorkerFundingOutputs(prog, tx3Outputs) {
  // Single funding tx creates all 26 worker bare-P2S UTXOs for TX 1 (11), TX 2 (8), TX 3 (7):
  //   TX 1 workers (11 x 10,000 = 110,000 sats) -> ticket 1,000 -> fee = 109,000 sats (~1.21 sat/B)
  //   TX 2 workers ( 8 x 10,000 =  80,000 sats) -> ticket 1,000 -> fee =  80,000 sats (~1.21 sat/B)
  //   TX 3 workers (200,000 [+token] + 6 x 12,000 = 272,000 + 1,000 ticket - 190,000 out) -> fee = 83,000 sats (~1.20 sat/B)
  const tokOut = tx3Outputs.find((o) => o.token);
  const tx1W = Array.from({length: TX1_N_INPUTS - 1}, () => ({
    lockingBytecode: prog.tx1.locking, valueSatoshis: 10_000n,
  }));
  const tx2W = Array.from({length: TX2_N_INPUTS - 1}, () => ({
    lockingBytecode: prog.tx2.locking, valueSatoshis: 10_000n,
  }));
  const tx3W = Array.from({length: TX3_N_INPUTS - 1}, (_, j) => ({
    lockingBytecode: prog.tx3.locking,
    valueSatoshis: j === 0 ? 200_000n : 12_000n,
    ...(j === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
  return {
    all: [...tx1W, ...tx2W, ...tx3W],
    tx1Off: 0, tx1Count: tx1W.length,
    tx2Off: tx1W.length, tx2Count: tx2W.length,
    tx3Off: tx1W.length + tx2W.length, tx3Count: tx3W.length,
  };
}

function buildChainedFromFunding(prog, loaded, tx3Outputs, batonOutpoint, fundTxid, wf) {
  const mkOps = (off, cnt) => Array.from({length: cnt}, (_, j) => ({
    hash: fundTxid, index: off + j, valueSatoshis: wf.all[off + j].valueSatoshis,
  }));
  const chain = buildSpendTxChain(
    prog, loaded.proofBytes, loaded.pubStmtBytes, loaded.innerChalBytes, tx3Outputs,
    {
      batonOutpoint,
      tx1FundOutpoints: mkOps(wf.tx1Off, wf.tx1Count),
      tx2FundOutpoints: mkOps(wf.tx2Off, wf.tx2Count),
      tx3FundOutpoints: mkOps(wf.tx3Off, wf.tx3Count),
    },
  );
  const feeOf = (t) => (
    t.sourceOutputs.reduce((a, o) => a + o.valueSatoshis, 0n) -
    t.transaction.outputs.reduce((a, o) => a + o.valueSatoshis, 0n)
  );
  for (const k of ['tx1', 'tx2', 'tx3']) {
    chain[k].txidHex = bytesToHex(chain[k].txidUi);
    chain[k].feeSats = feeOf(chain[k]);
  }
  chain.nextBatonOutpoint = {
    hash: chain.tx1.txidUi, index: 0, valueSatoshis: batonOutpoint.valueSatoshis,
    output: chain.tx1.transaction.outputs[0],
  };
  return chain;
}

function loadOrGenerateProof(opts, ctx) {
  const ctxHex = ctx.hex;
  const ctxBytesHex = bytesToHex(ctx.bytes);
  const isProd = opts.mode === 'prod';
  const powMode = isProd ? 'prod' : '8';
  const suffix = `${opts.program}-${isProd ? 'prod' : 'fast'}${opts.token ? '-token' : ''}`;
  const dir = opts.proofDir ?? path.join(os.tmpdir(), `rec3-smoke-${suffix}-${ctxHex.slice(0, 12)}`);

  const readDir = (d) => ({
    proofBytes: new Uint8Array(fs.readFileSync(path.join(d, 'outer_proof.bin'))),
    pubStmtBytes: new Uint8Array(fs.readFileSync(path.join(d, 'pub_stmt.bin'))),
    innerChalBytes: new Uint8Array(fs.readFileSync(path.join(d, 'inner_chal.bin'))),
    ctx32: new Uint8Array(fs.readFileSync(path.join(d, 'ctx32.bin'))),
    proofDir: d,
  });

  if (fs.existsSync(path.join(dir, 'outer_proof.bin')) && fs.existsSync(path.join(dir, 'ctx32.bin'))) {
    const existingCtx = bytesToHex(fs.readFileSync(path.join(dir, 'ctx32.bin')));
    if (existingCtx === ctxBytesHex) return {...readDir(dir), cached: true};
    if (opts.proofDir) {
      throw new Error(`Proof ctx32 (${existingCtx}) in ${dir} does not match smoke-check ctx.bytes (${ctxBytesHex})`);
    }
  }

  ensureProverBuilt();
  fs.mkdirSync(dir, {recursive: true});
  console.log(`Generating ${isProd ? '128.63-bit production' : 'fast dev (pow=8)'} REC3-RV32IM-v1 proof (--program ${opts.program}) -> ${dir}...`);
  const t0 = performance.now();
  execFileSync(PROVER_BIN, [
    'prove-recursive', '--program', opts.program, '--pow', powMode, '--ctx', ctxHex, '--out', dir,
  ], {stdio: 'inherit'});
  const dt = ((performance.now() - t0) / 1000).toFixed(2);
  console.log(`Recursive proof generated in ${dt}s.`);
  return {...readDir(dir), cached: false};
}

// -----------------------------------------------------------------------------
// Tamper helpers (12 distinct live-UTXO policy + consensus attacks!)
// -----------------------------------------------------------------------------
const flipBit = (buf, idx, mask = 1) => { const o = Uint8Array.from(buf); o[idx] ^= mask; return o; };

function cloneTxObj(t) {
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
      inputs: t.transaction.inputs.map((inp) => ({
        ...inp,
        outpointTransactionHash: Uint8Array.from(inp.outpointTransactionHash),
        unlockingBytecode: Uint8Array.from(inp.unlockingBytecode),
      })),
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

function finalizeMut(c) {
  c.raw = encodeTransaction(c.transaction);
  c.txBytes = c.raw.length;
  return c;
}

function mutateItem(t, inIdx, itemIdx, fn) {
  const c = cloneTxObj(t);
  c.items[inIdx][itemIdx] = fn(c.items[inIdx][itemIdx]);
  c.unl[inIdx] = pushes(c.items[inIdx]);
  c.transaction.inputs[inIdx].unlockingBytecode = c.unl[inIdx];
  return finalizeMut(c);
}

// Build 12 live-UTXO tampers organized by stage so EVERY tamper spends REAL unspent UTXOs on BCHN:
//   - Stage 1 (against live baton + TX 1 workers): baton drain, H_1 mismatch, INNER_CHAL, Tree 0 sibling, zero-pad
//   - Stage 2 (after mining honest TX 1, against live 0x01 ticket + fake P2PKH R_tx2 UTXO): forged P2PKH R_tx2, H_2 mismatch, blob1_tx2
//   - Stage 3 (after mining honest TX 2, against live immutable ticket + fake P2PKH R_tx3 + step-skip 0x01):
//             forged P2PKH R_tx3, step-skip 0x01->TX 3, unburned TCAT, CTX value, PROG_HASH_GL16/PubStmt
function buildStagedTamperCases(chain, fakeR2Outpoint, fakeR3Outpoint, stepSkipMutTicketOutpoint) {
  return {
    stage1: [
      {
        name: '1. TX 1 OUT 0 baton drain (-1 sat)',
        tx: (() => {
          const c = cloneTxObj(chain.tx1);
          c.transaction.outputs[0].valueSatoshis -= 1n;
          return finalizeMut(c);
        })(),
      },
      {
        name: '2. TX 1 OUT 1 wrong H_1 commitment (bit flip)',
        tx: (() => {
          const c = cloneTxObj(chain.tx1);
          c.transaction.outputs[1].token.nft.commitment = flipBit(c.transaction.outputs[1].token.nft.commitment, 0);
          return finalizeMut(c);
        })(),
      },
      {
        name: '3. TX 1 INNER_CHAL bit flip (IN 7 push 1)',
        tx: mutateItem(chain.tx1, 7, 1, (b) => flipBit(b, 0)),
      },
      {
        name: '4. TX 1 Tree 0 Merkle sibling bit flip (IN 11 push 2)',
        tx: mutateItem(chain.tx1, 11, 2, (b) => flipBit(b, 0)),
      },
      {
        name: '5. TX 1 zero-pad byte (IN 11 sibPad, 0 B malleability)',
        tx: mutateItem(chain.tx1, 11, 2, (b) => flipBit(b, b.length - 1)),
      },
    ],
    stage2: [
      {
        name: '6. Forged P2PKH ticket at R_tx2 (NO TCAT on TX 2 IN 0)',
        tx: (() => {
          const c = cloneTxObj(chain.tx2);
          c.transaction.inputs[0].outpointTransactionHash = fakeR2Outpoint.hash;
          c.transaction.inputs[0].outpointIndex = fakeR2Outpoint.index;
          c.sourceOutputs[0] = fakeR2Outpoint.output;
          // Without TCAT on IN 0, drop token on OUT 0 too so CashTokens conservation doesn't reject before script!
          delete c.transaction.outputs[0].token;
          return finalizeMut(c);
        })(),
      },
      {
        name: '7. TX 2 OUT 0 wrong H_2 commitment (bit flip)',
        tx: (() => {
          const c = cloneTxObj(chain.tx2);
          c.transaction.outputs[0].token.nft.commitment = flipBit(c.transaction.outputs[0].token.nft.commitment, 0);
          return finalizeMut(c);
        })(),
      },
      {
        name: '8. TX 2 CODE_CORE / blob1 bit flip (IN 1 push 0)',
        tx: mutateItem(chain.tx2, 1, 0, (b) => flipBit(b, 10)),
      },
    ],
    stage3: [
      {
        name: '9. Forged P2PKH ticket at R_tx3 (NO TCAT on TX 3 IN 0)',
        tx: (() => {
          const c = cloneTxObj(chain.tx3);
          c.transaction.inputs[0].outpointTransactionHash = fakeR3Outpoint.hash;
          c.transaction.inputs[0].outpointIndex = fakeR3Outpoint.index;
          c.sourceOutputs[0] = fakeR3Outpoint.output;
          return finalizeMut(c);
        })(),
      },
      {
        name: '10. STEP-SKIP attack (TX 1 0x01 mutable ticket fed to TX 3 IN 0)',
        tx: (() => {
          const c = cloneTxObj(chain.tx3);
          c.transaction.inputs[0].outpointTransactionHash = stepSkipMutTicketOutpoint.hash;
          c.transaction.inputs[0].outpointIndex = stepSkipMutTicketOutpoint.index;
          c.sourceOutputs[0] = stepSkipMutTicketOutpoint.output;
          return finalizeMut(c);
        })(),
      },
      {
        name: '11. UNBURNED TCAT in TX 3 (extra TCAT output kept alive)',
        tx: (() => {
          const c = cloneTxObj(chain.tx3);
          // Preserve exact immutable IN 0 commitment (H_2) so CashTokens conservation passes and TX 3's burn script catches it!
          const in0Tok = c.sourceOutputs[0].token;
          c.transaction.outputs.push({
            lockingBytecode: RECIPIENT_LOCKING,
            valueSatoshis: 1_000n,
            token: {
              amount: 0n,
              category: Uint8Array.from(in0Tok.category),
              nft: {capability: 'none', commitment: Uint8Array.from(in0Tok.nft.commitment)},
            },
          });
          return finalizeMut(c);
        })(),
      },
      {
        name: '12. TX 3 CTX output value tampered (+1 sat)',
        tx: (() => {
          const c = cloneTxObj(chain.tx3);
          c.transaction.outputs[0].valueSatoshis += 1n;
          return finalizeMut(c);
        })(),
      },
      {
        name: '13. TX 3 PROG_HASH_GL16 / PubStmt bit flip (IN 0 push 0)',
        tx: mutateItem(chain.tx3, 0, 0, (b) => flipBit(b, 0)),
      },
    ],
  };
}

function evalTxSummary(vmName, txObj) {
  const perIn = evaluateTx(txObj, vmName);
  const accepted = perIn.every((r) => r.accepted);
  return {accepted, perIn};
}

function printPerInputTable(txObj, labels, vmName) {
  const {accepted, perIn} = evalTxSummary(vmName, txObj);
  let maxOpPct = 0, maxUnl = 0, maxHashPct = 0, totalOp = 0;
  for (let i = 0; i < perIn.length; i++) {
    const r = perIn[i];
    const uLen = txObj.transaction.inputs[i].unlockingBytecode.length;
    maxOpPct = Math.max(maxOpPct, r.opPct);
    maxUnl = Math.max(maxUnl, uLen);
    maxHashPct = Math.max(maxHashPct, r.hashPct);
    totalOp += r.opCost;
    console.log(
      `    IN ${String(i).padStart(2)} ${labels[i].padEnd(17)} unl=${String(uLen).padStart(4)} B  op=${String(r.opCost).padStart(7)}/${String(r.budget).padStart(7)} (${r.opPct.toFixed(2).padStart(5)}%)  hash=${r.hashPct.toFixed(1).padStart(4)}%  ${r.accepted ? 'PASS' : 'FAIL: ' + r.error}`,
    );
  }
  return {accepted, maxOpPct, maxUnl, maxHashPct, totalOp};
}

const isScriptRejection = (reason) => /script-verify-flag|blk-bad-inputs|non-mandatory-script-verify-flag/i.test(reason || '');

// -----------------------------------------------------------------------------
// Main
// -----------------------------------------------------------------------------
async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) { printUsage(); return; }

  const tx3Outputs = makeTx3Outputs(opts.token);
  const ctx = ctxOf(tx3Outputs);
  const isProd = opts.mode === 'prod';
  const cfg = isProd ? PROD_POW_CFG : DEV_POW_CFG;
  const innerCfg = isProd ? INNER_PROD_CFG : INNER_DEV_CFG;
  const loaded = loadOrGenerateProof(opts, ctx);

  const prog = buildProgram(cfg, {tcat: TCAT_VM, innerCfg});
  const wf = makeWorkerFundingOutputs(prog, tx3Outputs);

  console.log('========================================================================');
  console.log('REC3-RV32IM-v1 (Stage 3, 3-Tx TCAT) BCHN v29.1.0 Regtest Smoke Check');
  console.log('========================================================================');
  console.log(`Guest ELF    : ${opts.program} | ${isProd ? '128.63-bit prod (conservative [BCIKS20] Johnson)' : 'fast dev PoW (pow=8)'}${opts.token ? ' + CashToken NFT/FT' : ''}`);
  console.log(`Proof dir    : ${loaded.proofDir} (${loaded.proofBytes.length} B outer, ${loaded.cached ? 'cached' : 'fresh'})`);
  console.log(`TCAT (UI)    : ${bytesToHex(TCAT_UI)}`);
  console.log(`Locking R    : R_tx1=${prog.tx1.locking.length} B, R_tx2=${prog.tx2.locking.length} B, R_tx3=${prog.tx3.locking.length} B (bare-P2S limit 201 B)`);

  for (const k of ['tx1', 'tx2', 'tx3']) {
    if (prog[k].locking.length > 201) throw new Error(`R_${k} (${prog[k].locking.length} B) > 201 B!`);
  }

  // --- Dry-run mode (offline patched libauth check of Genesis + Funding + TX1->TX2->TX3 + 13 tampers) ---
  if (opts.dryRun) {
    const stdVm = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
    const consVm = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
    console.log(`\n[DRY-RUN] Verifying Genesis + Funding + 3-Tx Chain + 13 Tampers on ${stdVm} & ${consVm}:`);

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
        version: 2, locktime: 0,
        inputs: [{outpointTransactionHash: src.txid, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0)}],
        outputs: [out],
      }, [src.output]);
      mockRig.faucet = {txid: hashTransactionUiOrder(encodeTransaction(gTx)), vout: 0, output: out};
    }
    mockRig.wallet = cbCoin(2);

    const gen = mockRig.makeTcatGenesisTx(prog.tx1.locking);
    if (!evalTxSummary(stdVm, {transaction: gen.tx, sourceOutputs: gen.sourceOutputs}).accepted) {
      throw new Error('TCAT Genesis tx failed libauth check!');
    }
    console.log(`  Genesis tx   : ${gen.bytes} B, txid=${gen.txidHex} (TCAT || 0x02 -> R_tx1) -> PASS`);

    const fund = mockRig.fundingTx(wf.all);
    if (!evalTxSummary(stdVm, {transaction: fund.tx, sourceOutputs: fund.sourceOutputs}).accepted) {
      throw new Error('Worker funding tx failed libauth check!');
    }
    console.log(`  Funding tx   : ${fund.bytes} B (${wf.all.length} bare-P2S worker UTXOs), txid=${fund.txidHex} -> PASS`);

    const chain = buildChainedFromFunding(prog, loaded, tx3Outputs, gen.batonOutpoint, fund.txid, wf);
    let totalBytes = 0;
    for (const [k, labels] of [['tx1', TX1_LABELS], ['tx2', TX2_LABELS], ['tx3', TX3_LABELS]]) {
      const t = chain[k];
      totalBytes += t.txBytes;
      const rate = Number(t.feeSats) / t.txBytes;
      if (t.txBytes > 100_000) throw new Error(`${k} (${t.txBytes} B) > 100,000 B!`);
      if (rate < 1.1) throw new Error(`${k} fee rate ${rate.toFixed(3)} sat/B < 1.1!`);
      console.log(`\n  ${k.toUpperCase()} (${t.txBytes.toLocaleString()} B, ${t.unl.length} inputs, fee=${t.feeSats.toLocaleString()} sats = ${rate.toFixed(3)} sat/B, txid=${t.txidHex}):`);
      const sStd = printPerInputTable(t, labels, stdVm);
      const sCons = evalTxSummary(consVm, t);
      if (!sStd.accepted || !sCons.accepted) {
        throw new Error(`${k.toUpperCase()} FAILED dry-run! std=${sStd.accepted} cons=${sCons.accepted}`);
      }
      console.log(`  => ${k.toUpperCase()} PASS (${stdVm} & ${consVm}): maxUnl=${sStd.maxUnl} B | maxOp=${sStd.maxOpPct.toFixed(2)}% | maxHash=${sStd.maxHashPct.toFixed(1)}% | totalOp=${sStd.totalOp.toLocaleString()}`);
    }

    // Build fake P2PKH-funded R_tx2 / R_tx3 outpoints + step-skip outpoint for the 13 tampers
    const fakeR2 = {hash: new Uint8Array(32).fill(0x88), index: 0, output: {lockingBytecode: prog.tx2.locking, valueSatoshis: 1_000n}};
    const fakeR3 = {hash: new Uint8Array(32).fill(0x99), index: 0, output: {lockingBytecode: prog.tx3.locking, valueSatoshis: 1_000n}};
    const stepSkip = {hash: chain.tx1.txidUi, index: 1, output: chain.tx1.transaction.outputs[1]};
    const staged = buildStagedTamperCases(chain, fakeR2, fakeR3, stepSkip);
    const allTampers = [...staged.stage1, ...staged.stage2, ...staged.stage3];

    console.log(`\n[DRY-RUN] Adversarial tamper checks (${allTampers.length}/${allTampers.length} must be REJECTED):`);
    let rej = 0;
    for (const tc of allTampers) {
      const rStd = evalTxSummary(stdVm, tc.tx);
      const rCons = evalTxSummary(consVm, tc.tx);
      if (rStd.accepted || rCons.accepted) {
        throw new Error(`SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED in dry-run!`);
      }
      const failedIns = rStd.perIn.filter((x) => !x.accepted).map((x) => `IN${x.input}`).join(',');
      rej++;
      console.log(`  [REJECTED] ${tc.name.padEnd(64)} -> ${failedIns}`);
    }

    const modeFlag = opts.mode === 'prod' ? '--prod' : '--fast';
    const tokFlag = opts.token ? ' --token' : '';
    console.log(`\nDRY-RUN PASS: Genesis + Funding + TX1(${chain.tx1.txBytes}B) -> TX2(${chain.tx2.txBytes}B) -> TX3(${chain.tx3.txBytes}B) [total ${totalBytes} B] ACCEPTED, ${rej}/${allTampers.length} tampers REJECTED.`);
    console.log('\nRun on host with stock BCHN v29.1.0:');
    console.log(`  BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node ${path.relative(process.cwd(), fileURLToPath(import.meta.url))} --program ${opts.program} ${modeFlag}${tokFlag}`);
    return;
  }

  // --- Live unmodified BCHN v29.1.0 regtest mode ---
  const bin = findBchn(opts.bchnBin);
  if (!bin) {
    console.error('\nERROR: No stock Bitcoin Cash Node (bitcoind) binary found.');
    console.error('Checked: --bchn-bin, $BCHN_BIN, ~/BCH-infra/bitcoin-cash-node-29.1.0/bin, PATH.');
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
    const gen = await rig.init(opts.token, prog.tx1.locking);
    console.log(`Regtest node : pid=${node.pid}, height=${rig.height}, datadir=${node.datadir}`);
    console.log(`TCAT Genesis : txid=${gen.txidHex} (TCAT || 0x02 baton locked to 70 B R_tx1)`);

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

    // 1. Bare-P2S standardness policy sanity probe
    const p201 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(201).fill(0x61), valueSatoshis: 10_000n}));
    const p202 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(202).fill(0x61), valueSatoshis: 10_000n}));
    const memInfo = await rpc.call('getmempoolinfo');
    const minRelaySatsPerKb = Math.round(memInfo.minrelaytxfee * 1e8);
    if (!p201.allowed || p202.allowed) {
      throw new Error(`Policy probe failed! 201B=${p201.allowed}(${p201.reason}), 202B=${p202.allowed}(${p202.reason})`);
    }
    console.log(`\n[1/4] Policy sanity probe PASS: 201 B bare-P2S ALLOWED, 202 B bare-P2S REJECTED (${p202.reason}), minrelaytxfee=${minRelaySatsPerKb} sat/kB`);

    // 2. 0-conf 3-Tx Chain in Mempool & Mined Together in 1 SINGLE BLOCK!
    const fund1 = rig.fundingTx(wf.all);
    if (!(await tma(fund1.raw)).allowed) throw new Error('Funding tx 1 rejected by testmempoolaccept');
    if (!(await sendRaw(fund1.raw)).sent) throw new Error('Funding tx 1 sendrawtransaction failed');
    const f1Blk = await rig.generate();
    if (!f1Blk.txids.includes(fund1.txidHex)) throw new Error('Funding tx 1 was not mined');

    const chain1 = buildChainedFromFunding(prog, loaded, tx3Outputs, rig.tcatBaton, fund1.txid, wf);
    for (const k of ['tx1', 'tx2', 'tx3']) {
      const t = chain1[k];
      const rTma = await tma(t.raw);
      if (!rTma.allowed) throw new Error(`${k.toUpperCase()} REJECTED by testmempoolaccept: ${rTma.reason}`);
      const rSend = await sendRaw(t.raw);
      if (!rSend.sent) throw new Error(`${k.toUpperCase()} REJECTED by sendrawtransaction: ${rSend.reason}`);
      const m = await rpc.call('getmempoolentry', t.txidHex);
      if (m.size !== t.txBytes) throw new Error(`${k} mempool size mismatch: BCHN=${m.size} vs ${t.txBytes}`);
    }
    const chainBlk = await rig.generate();
    for (const k of ['tx1', 'tx2', 'tx3']) {
      if (!chainBlk.txids.includes(chain1[k].txidHex)) {
        throw new Error(`${k.toUpperCase()} was NOT mined in the SAME single block!`);
      }
    }
    if ((await rpc.call('getrawmempool')).length !== 0) throw new Error('Mempool not empty after single-block mine!');
    rig.tcatBaton = chain1.nextBatonOutpoint;

    console.log(`[2/4] 0-conf 3-Tx Chain Relay & 1-Block Mining PASS (block ${chainBlk.hash.slice(0, 16)}...):`);
    console.log(`      TX 1 : ${chain1.tx1.txBytes.toLocaleString()} B (12 in, fee=${chain1.tx1.feeSats} sats) txid=${chain1.tx1.txidHex}`);
    console.log(`      TX 2 : ${chain1.tx2.txBytes.toLocaleString()} B ( 9 in, fee=${chain1.tx2.feeSats} sats) txid=${chain1.tx2.txidHex}`);
    console.log(`      TX 3 : ${chain1.tx3.txBytes.toLocaleString()} B ( 8 in, fee=${chain1.tx3.feeSats} sats) txid=${chain1.tx3.txidHex}`);
    console.log(`      ALL 3 chained 0-conf in mempool & MINED TOGETHER IN 1 SINGLE BLOCK!`);

    // 3. Fresh-UTXO 1-Block Consensus + Single-Threaded Timing (validateblocktemplate x reps + submitblock)
    const fund2 = rig.fundingTx(wf.all);
    await rig.mine([fund2.raw]);
    const chain2 = buildChainedFromFunding(prog, loaded, tx3Outputs, rig.tcatBaton, fund2.txid, wf);
    const block2 = rig.buildBlock([chain2.tx1.raw, chain2.tx2.raw, chain2.tx3.raw]);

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
      const ms = rig.readVerifyMs(TOTAL_INPUTS);
      if (ms !== null) benchMs.push(ms);
    }
    const sub2 = await rig.submit(block2);
    if (!sub2.accepted) throw new Error(`submitblock FAILED: ${sub2.reason}`);
    rig.tcatBaton = chain2.nextBatonOutpoint;

    const medBench = benchMs.length ? median(benchMs) : null;
    const medRpc = median(rpcMs);
    console.log(`[3/4] Fresh-UTXO 1-Block Consensus PASS (never in mempool, par=1, scriptcache=0):`);
    console.log(`      submitblock : ACCEPTED at height ${block2.height} (hash=${block2.hashUi.slice(0, 16)}...)`);
    if (medBench !== null) {
      console.log(`      BCHN Verify ${TOTAL_INPUTS} txins (debug=bench, ${benchMs.length}/${opts.reps} reps): median=${medBench.toFixed(2)} ms (min=${Math.min(...benchMs).toFixed(2)} ms, max=${Math.max(...benchMs).toFixed(2)} ms)`);
    }
    console.log(`      validateblocktemplate wall-clock (${opts.reps} reps): median=${medRpc.toFixed(2)} ms`);

    // 4. 13 Live-UTXO Adversarial Tampers (policy + consensus script-verify rejections!)
    // Also fund fake P2PKH-sourced R_tx2 & R_tx3 UTXOs (no TCAT!) + an extra TX 1 (to supply a live 0x01 ticket for step-skip!)
    const extraOuts = [
      {lockingBytecode: prog.tx2.locking, valueSatoshis: 1_000n}, // fake R_tx2 (no TCAT)
      {lockingBytecode: prog.tx3.locking, valueSatoshis: 1_000n}, // fake R_tx3 (no TCAT)
    ];
    const fund3 = rig.fundingTx([...wf.all, ...extraOuts]);
    await rig.mine([fund3.raw]);
    const fakeR2 = {hash: fund3.txid, index: wf.all.length, output: extraOuts[0]};
    const fakeR3 = {hash: fund3.txid, index: wf.all.length + 1, output: extraOuts[1]};
    const chain3 = buildChainedFromFunding(prog, loaded, tx3Outputs, rig.tcatBaton, fund3.txid, wf);

    // Extra honest TX 1 mined separately so we have an UNSPENT live 0x01 mutable ticket when testing Stage 3 step-skip!
    const fundSkip = rig.fundingTx(wf.all);
    await rig.mine([fundSkip.raw]);

    const checkTamperList = async (list) => {
      for (const tc of list) {
        const rPolicy = await tma(tc.tx.raw);
        if (rPolicy.allowed) throw new Error(`SECURITY FAILURE! BCHN mempool ACCEPTED tampered tx: ${tc.name}`);
        if (!isScriptRejection(rPolicy.reason)) {
          throw new Error(`Tamper "${tc.name}" rejected by non-script rule ("${rPolicy.reason}")!`);
        }
        const badBlock = rig.buildBlock([tc.tx.raw]);
        const rCons = await rpc.attempt('validateblocktemplate', badBlock.hex);
        if (rCons.ok) throw new Error(`SECURITY FAILURE! BCHN consensus ACCEPTED tampered block: ${tc.name}`);
        if (!isScriptRejection(rCons.error)) {
          throw new Error(`Tamper "${tc.name}" block rejected by non-script rule ("${rCons.error}")!`);
        }
        console.log(`      [REJECTED] ${tc.name}`);
        console.log(`                 policy="${rPolicy.reason}" | consensus="${rCons.error}"`);
      }
    };

    console.log(`[4/4] Adversarial tamper suite on LIVE unspent UTXOs (13 cases, policy + block consensus):`);
    // Stage 1: live baton + TX 1 workers
    const dummySkip = {hash: chain3.tx1.txidUi, index: 1, output: chain3.tx1.transaction.outputs[1]};
    const staged1 = buildStagedTamperCases(chain3, fakeR2, fakeR3, dummySkip);
    await checkTamperList(staged1.stage1);

    // Mine honest TX 1 -> live unspent 0x01 ticket for Stage 2 tampers!
    await rig.mine([chain3.tx1.raw]);
    rig.tcatBaton = chain3.nextBatonOutpoint;
    await checkTamperList(staged1.stage2);

    // Mine honest TX 2 (live immutable ticket) + honest extra TX 1 (live 0x01 mutable ticket for step-skip!)
    const chainSkip = buildChainedFromFunding(prog, loaded, tx3Outputs, rig.tcatBaton, fundSkip.txid, wf);
    await rig.mine([chain3.tx2.raw, chainSkip.tx1.raw]);
    rig.tcatBaton = chainSkip.nextBatonOutpoint;
    const liveStepSkip = {hash: chainSkip.tx1.txidUi, index: 1, output: chainSkip.tx1.transaction.outputs[1]};
    const staged3 = buildStagedTamperCases(chain3, fakeR2, fakeR3, liveStepSkip);
    await checkTamperList(staged3.stage3);

    const totalChainBytes = chain1.tx1.txBytes + chain1.tx2.txBytes + chain1.tx3.txBytes;
    console.log('\n========================================================================');
    console.log('ALL BCHN v29.1.0 3-TX TCAT SMOKE CHECKS PASSED!');
    console.log(`  Node       : ${bin.version} (regtest, upgrade12=0, acceptnonstdtxn=0, par=1)`);
    console.log(`  3-Tx Chain : TX1=${chain1.tx1.txBytes}B | TX2=${chain1.tx2.txBytes}B | TX3=${chain1.tx3.txBytes}B (total ${totalChainBytes} B, 29 inputs, R=70 B)`);
    console.log(`  Mempool    : 0-conf chain ACCEPTED & MINED TOGETHER IN 1 SINGLE BLOCK`);
    console.log(`  Consensus  : 1-BLOCK CONNECTED${medBench !== null ? ` (median single-thread 29-txin check: ${medBench.toFixed(2)} ms)` : ''}`);
    console.log(`  Tampers    : 13/13 REJECTED (both policy & consensus script failures)`);
    console.log('========================================================================');
  } finally {
    if (node) await node.stop();
  }
}

main().catch((err) => {
  console.error('\nFAILED:', err?.stack || err);
  process.exit(1);
});
