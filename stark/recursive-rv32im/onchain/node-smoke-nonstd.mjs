#!/usr/bin/env node
// Self-contained, zero-extra-dependency unmodified BCHN v29.1.0 regtest smoke-check
// for Stage 3 (`REC3-RV32IM-v1`): 1-Transaction Consensus-Valid Nonstandard Verifier
// settling REAL compiled RISC-V (`RV32IM`) ELF binaries (`rollup_transfer.elf`, `fibonacci.elf`)
// at 128.63-bit conservative `[BCIKS20]` Johnson soundness in ONE SINGLE BCH-2026 TRANSACTION!
//
// Proves 4 exact claims on stock unmodified BCHN v29.1.0 with Upgrade 12 (May 2026 CashVM)
// enabled from block 0:
//   1. Default Relay Rejection Proof (-acceptnonstdtxn=0):
//        - Bare-P2S policy probe (201 B allowed, 202 B rejected) + 26 x 72 B bare-P2S funding tx
//          relays via testmempoolaccept/sendrawtransaction & mines cleanly.
//        - The ~222 KB 1-tx verifier is rejected by testmempoolaccept SPECIFICALLY AND ONLY with
//          `tx-size`, proving BCHN's non-consensus 100 KB relay cap is the sole relay barrier!
//   2. Fresh-UTXO Consensus Block-Connect & Single-Thread Timing (-acceptnonstdtxn=0, par=1,
//      maxscriptcachesize=0, debug=bench):
//        - validateblocktemplate x reps (exact median single-thread `Verify 26 txins` ms)
//          + submitblock ACCEPTS & MINES the 1-tx nonstandard verifier in 1 SINGLE BLOCK!
//   3. Live Consensus Adversarial Tamper Suite (10/10 cases on fresh unspent UTXOs):
//        - CTX value, CashToken NFT / extra output, PROG_HASH_GL16/PubStmt, code_core_nonstd,
//          blob_whir, INNER_CHAL, outEvals, AUX partial-sum P0a, Tree 0 sibling, zero-pad byte
//          — ALL 10/10 REJECTED by validateblocktemplate with `blk-bad-inputs`!
//   4. Simulated Relay-Policy Bump (-acceptnonstdtxn=1, second clean node, same unmodified BCHN):
//        - Proves testmempoolaccept=ALLOWED, sendrawtransaction=OK, and generatetoaddress=MINED
//          for the exact same 1-tx proof once the non-consensus 100 KB relay cap is lifted!
//
// Usage:
//   node onchain/node-smoke-nonstd.mjs [--program rollup|fib] [--prod | --fast] [--token]
//                                      [--reps 5] [--proof-dir <dir>] [--bchn-bin <dir-or-binary>]
//                                      [--dry-run] [--keep-datadir]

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
  buildNonstdProgram, buildNonstdSpendTx, N_INPUTS, INPUT_LABELS, AUX_OFF,
} from './tx-nonstd.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {pushes} from './lib/asm.mjs';
import {evaluateTx, verifyTx, hasPatchedLibauth} from './lib/vm.mjs';
import {DEV_POW_CFG, PROD_POW_CFG} from './lib/js_ref.mjs';
import {INNER_DEV_CFG, INNER_PROD_CFG} from './lib/outer_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_DIR = path.resolve(__dirname, '../prover');
const PROVER_BIN = path.join(PROVER_DIR, 'target/release/recursive-rv32im-prover');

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
  console.log(`Usage: node onchain/node-smoke-nonstd.mjs [options]

Options:
  --program <name>     Guest RISC-V ELF: rollup (default) or fib
  --prod               Full 128.63-bit production PoW (conservative [BCIKS20] Johnson) [default]
  --fast               Fast dev PoW (pow=8, ~7s prove)
  --token              Include a CashToken NFT+FT settlement output bound by CTX
  --proof-dir <dir>    Use a pre-generated recursive proof directory
  --bchn-bin <path>    Path to BCHN bin directory or bitcoind binary
  --reps <n>           validateblocktemplate timing repetitions (default: 5)
  --dry-run            Build exact Funding + 1-Tx Spending + 10 Tampers & verify via patched libauth
  --keep-datadir       Keep temporary regtest datadirs after exit
  -h, --help           Show this help`);
}

// -----------------------------------------------------------------------------
// Byte & crypto helpers (walletless regtest rig matching node-smoke.mjs)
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

const RIG_CATEGORY = hashTransactionUiOrder(rigCoinbase(1));
const RIG_SUPPLY = 1n << 62n;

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

function buildNodeConf(rpcPort, p2pPort, acceptNonStd = false) {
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
    `acceptnonstdtxn=${acceptNonStd ? 1 : 0}`,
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

async function startNode(bin, {keepDatadir = false, acceptNonStd = false} = {}) {
  const datadir = fs.mkdtempSync(path.join(os.tmpdir(), `rec3-nonstd-bchn-${acceptNonStd ? 'relay' : 'std'}-`));
  let rpcPort, p2pPort;
  try {
    rpcPort = await freePort();
    p2pPort = await freePort();
  } catch (e) {
    fs.rmSync(datadir, {recursive: true, force: true});
    throw e;
  }
  fs.writeFileSync(path.join(datadir, 'bitcoin.conf'), buildNodeConf(rpcPort, p2pPort, acceptNonStd).join('\n') + '\n');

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

  async init(needTokenFaucet) {
    await this.sync();
    // Mine 103 blocks so coinbases 1 and 2 are mature (>= 100 confs).
    for (let i = 0; i < 103; i++) await this.mine();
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
// Prover, funding layout & single-tx builder
// -----------------------------------------------------------------------------
function ensureProverBuilt() {
  if (fs.existsSync(PROVER_BIN)) return;
  console.log(`Building Rust prover (${PROVER_BIN})...`);
  execFileSync('cargo', ['build', '--release', '--manifest-path', path.join(PROVER_DIR, 'Cargo.toml')], {stdio: 'inherit'});
}

function makeOutputs(withToken) {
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

function makeFundingOutputs(prog, outputs) {
  // 26 bare-P2S UTXOs locked to R_nonstd (72 B):
  //   OUT 0: 210,000 sats (+ CashToken NFT/FT if --token)
  //   OUT 1..25: 25 x 10,000 = 250,000 sats
  //   Total in = 460,000 sats -> minus 190,000 out -> fee = 270,000 sats (~1.216 sat/B >= 1.0 sat/B!)
  const tokOut = outputs.find((o) => o.token);
  return Array.from({length: N_INPUTS}, (_, i) => ({
    lockingBytecode: prog.locking,
    valueSatoshis: i === 0 ? 210_000n : 10_000n,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
}

function buildSpendFromFunding(prog, loaded, outputs, fundTxid, fundOuts) {
  const fundOutpoints = fundOuts.map((o, i) => ({
    hash: fundTxid, index: i, valueSatoshis: o.valueSatoshis,
  }));
  const spend = buildNonstdSpendTx(
    prog, loaded.proofBytes, loaded.pubStmtBytes, loaded.innerChalBytes, outputs,
    {fundOutpoints},
  );
  spend.txidHex = bytesToHex(spend.txidUi);
  spend.feeSats =
    spend.sourceOutputs.reduce((a, o) => a + o.valueSatoshis, 0n) -
    spend.transaction.outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  return spend;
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
// Tamper helpers (10 distinct live-UTXO consensus attacks!)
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

function buildTamperCases(spend, withToken) {
  return [
    {
      name: '1. CTX output value tampered (+1 sat)',
      tx: (() => {
        const c = cloneTxObj(spend);
        c.transaction.outputs[0].valueSatoshis += 1n;
        return finalizeMut(c);
      })(),
    },
    withToken ? {
      name: '2. CTX CashToken NFT commitment tampered',
      tx: (() => {
        const c = cloneTxObj(spend);
        c.transaction.outputs[0].token.nft.commitment = flipBit(c.transaction.outputs[0].token.nft.commitment, 0);
        return finalizeMut(c);
      })(),
    } : {
      name: '2. CTX extra unauthorized BCH output added',
      tx: (() => {
        const c = cloneTxObj(spend);
        c.transaction.outputs.push({lockingBytecode: RIG_LOCKING, valueSatoshis: 546n});
        return finalizeMut(c);
      })(),
    },
    {
      name: '3. PROG_HASH_GL16 / PubStmt bit flip (IN 0 push 0)',
      tx: mutateItem(spend, 0, 0, (b) => flipBit(b, 0)),
    },
    {
      name: '4. code_core_nonstd bit flip (IN 1 push 0)',
      tx: mutateItem(spend, 1, 0, (b) => flipBit(b, 10)),
    },
    {
      name: '5. blob_whir bit flip (IN 3 push 3)',
      tx: mutateItem(spend, 3, 3, (b) => flipBit(b, 20)),
    },
    {
      name: '6. INNER_CHAL bit flip (IN 5 push 1)',
      tx: mutateItem(spend, 5, 1, (b) => flipBit(b, 0)),
    },
    {
      name: '7. outEvals bit flip (IN 2 push 2)',
      tx: mutateItem(spend, 2, 2, (b) => flipBit(b, 0)),
    },
    {
      name: '8. AUX partial-sum P0a bit flip (IN 0 push 3)',
      tx: mutateItem(spend, 0, 3, (b) => flipBit(b, AUX_OFF.P0A)),
    },
    {
      name: '9. Tree 0 Merkle sibling bit flip (IN 18 push 2)',
      tx: mutateItem(spend, 18, 2, (b) => flipBit(b, 0)),
    },
    {
      name: '10. Zero-pad byte Tree 0 sibPad (0 B malleability)',
      tx: mutateItem(spend, 18, 2, (b) => flipBit(b, b.length - 1)),
    },
  ];
}

function evalTxSummary(vmName, txObj) {
  const perIn = evaluateTx(txObj, vmName);
  const accepted = perIn.every((r) => r.accepted);
  return {accepted, perIn};
}

function printPerInputTable(txObj, stdVm, consVm) {
  const s = evalTxSummary(stdVm, txObj);
  const c = evalTxSummary(consVm, txObj);
  let maxStdPct = 0, maxConsPct = 0, maxUnl = 0, maxHashPct = 0, totalOp = 0;
  for (let i = 0; i < s.perIn.length; i++) {
    const rs = s.perIn[i], rc = c.perIn[i];
    const uLen = txObj.transaction.inputs[i].unlockingBytecode.length;
    maxStdPct = Math.max(maxStdPct, rs.opPct);
    maxConsPct = Math.max(maxConsPct, rc.opPct);
    maxUnl = Math.max(maxUnl, uLen);
    maxHashPct = Math.max(maxHashPct, rs.hashPct);
    totalOp += rs.opCost;
    console.log(
      `    IN ${String(i).padStart(2)} ${INPUT_LABELS[i].padEnd(18)} unl=${String(uLen).padStart(4)} B` +
      `  std=${rs.opPct.toFixed(2).padStart(5)}% (${String(rs.opCost).padStart(7)}/${String(rs.budget).padStart(7)})` +
      `  cons=${rc.opPct.toFixed(2).padStart(5)}%  hash=${rs.hashPct.toFixed(1).padStart(4)}%` +
      `  ${rs.accepted && rc.accepted ? 'PASS' : 'FAIL: ' + (rs.error || rc.error)}`,
    );
  }
  return {
    accepted: s.accepted && c.accepted,
    maxStdPct, maxConsPct, maxUnl, maxHashPct, totalOp,
  };
}

// -----------------------------------------------------------------------------
// Main
// -----------------------------------------------------------------------------
async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) { printUsage(); return; }

  const outputs = makeOutputs(opts.token);
  const ctx = ctxOf(outputs);
  const isProd = opts.mode === 'prod';
  const cfg = isProd ? PROD_POW_CFG : DEV_POW_CFG;
  const innerCfg = isProd ? INNER_PROD_CFG : INNER_DEV_CFG;
  const loaded = loadOrGenerateProof(opts, ctx);

  const prog = buildNonstdProgram(cfg, {innerCfg});
  const fundOuts = makeFundingOutputs(prog, outputs);

  console.log('========================================================================');
  console.log('REC3-RV32IM-v1 (Stage 3, 1-Tx Nonstandard) BCHN v29.1.0 Smoke Check');
  console.log('========================================================================');
  console.log(`Guest ELF    : ${opts.program} | ${isProd ? '128.63-bit prod (conservative [BCIKS20] Johnson)' : 'fast dev PoW (pow=8)'}${opts.token ? ' + CashToken NFT/FT' : ''}`);
  console.log(`Proof dir    : ${loaded.proofDir} (${loaded.proofBytes.length} B outer, ${loaded.cached ? 'cached' : 'fresh'})`);
  console.log(`Locking R    : R_nonstd=${prog.locking.length} B (bare-P2S limit 201 B) | code_core_nonstd=${prog.codeCoreBlob.length} B | N_INPUTS=${N_INPUTS}`);

  if (prog.locking.length > 201) throw new Error(`R_nonstd (${prog.locking.length} B) > 201 B!`);

  // --- Dry-run mode (offline patched libauth check of Funding + 1-Tx Spending + 10 Tampers) ---
  if (opts.dryRun) {
    const stdVm = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
    const consVm = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
    console.log(`\n[DRY-RUN] Verifying Funding + 1-Tx Consensus Spending + 10 Tampers on ${stdVm} & ${consVm}:`);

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

    const fund = mockRig.fundingTx(fundOuts);
    if (!evalTxSummary(stdVm, {transaction: fund.tx, sourceOutputs: fund.sourceOutputs}).accepted) {
      throw new Error('Funding tx failed libauth check!');
    }
    console.log(`  Funding tx   : ${fund.bytes} B (${N_INPUTS} x ${prog.locking.length} B bare-P2S UTXOs), txid=${fund.txidHex} -> PASS`);

    const spend = buildSpendFromFunding(prog, loaded, outputs, fund.txid, fundOuts);
    const rate = Number(spend.feeSats) / spend.txBytes;
    if (spend.txBytes > 1_000_000) throw new Error(`Spend tx (${spend.txBytes} B) > 1,000,000 B consensus cap!`);
    if (spend.txBytes <= 100_000) throw new Error(`Expected nonstandard > 100 KB tx, got ${spend.txBytes} B`);
    if (rate < 1.1) throw new Error(`Spend fee rate ${rate.toFixed(3)} sat/B < 1.1!`);

    console.log(`\n  SPEND TX (${spend.txBytes.toLocaleString()} B <= 1,000,000 B, ${N_INPUTS} inputs, fee=${spend.feeSats.toLocaleString()} sats = ${rate.toFixed(3)} sat/B, txid=${spend.txidHex}):`);
    const st = printPerInputTable(spend, stdVm, consVm);
    const vCons = verifyTx(consVm, spend);
    const vConsUnpatched = verifyTx('bchCons', spend);
    if (!st.accepted || vCons !== true || vConsUnpatched !== true) {
      throw new Error(`SPEND TX FAILED dry-run! perIn=${st.accepted} verifyTx(${consVm})=${vCons}`);
    }
    if (st.maxStdPct >= 99.5 || st.maxConsPct >= 99.5) {
      throw new Error(`maxOp >= 99.5%: std=${st.maxStdPct}%, cons=${st.maxConsPct}%`);
    }
    console.log(
      `  => SPEND TX PASS (${consVm} whole-tx + ${stdVm} per-in): ` +
      `maxUnl=${st.maxUnl} B | stdMax=${st.maxStdPct.toFixed(2)}% | consMax=${st.maxConsPct.toFixed(2)}% | ` +
      `hashMax=${st.maxHashPct.toFixed(1)}% | totalOp=${st.totalOp.toLocaleString()}`,
    );

    const tampers = buildTamperCases(spend, opts.token);
    console.log(`\n[DRY-RUN] Adversarial tamper checks (${tampers.length}/${tampers.length} must be REJECTED):`);
    let rej = 0;
    for (const tc of tampers) {
      const vMut = verifyTx(consVm, tc.tx);
      const rCons = evalTxSummary(consVm, tc.tx);
      const rStd = evalTxSummary(stdVm, tc.tx);
      if (vMut === true || rCons.accepted || rStd.accepted) {
        throw new Error(`SECURITY FAILURE! Tamper "${tc.name}" ACCEPTED in dry-run!`);
      }
      const failedIns = rCons.perIn.filter((x) => !x.accepted).map((x) => `IN${x.input}`).join(',');
      rej++;
      console.log(`  [REJECTED] ${tc.name.padEnd(56)} -> ${failedIns}`);
    }

    const modeFlag = opts.mode === 'prod' ? '--prod' : '--fast';
    const tokFlag = opts.token ? ' --token' : '';
    console.log(`\nDRY-RUN PASS: Funding (${fund.bytes} B) + 1-Tx Nonstandard Spend (${spend.txBytes.toLocaleString()} B, ${N_INPUTS} in) ACCEPTED on ${consVm} & ${stdVm}, ${rej}/${tampers.length} tampers REJECTED.`);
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

  let nodeStd = null;
  let nodeRelay = null;
  const cleanup = async () => {
    if (nodeRelay) { await nodeRelay.stop(); nodeRelay = null; }
    if (nodeStd) { await nodeStd.stop(); nodeStd = null; }
  };
  const onSig = async (sig) => {
    console.error(`\nReceived ${sig}, stopping bitcoind...`);
    await cleanup();
    process.exit(130);
  };
  process.once('SIGINT', () => onSig('SIGINT'));
  process.once('SIGTERM', () => onSig('SIGTERM'));

  const makeHelpers = (rpc) => ({
    tma: async (raw) => {
      const t0 = performance.now();
      const r = await rpc.attempt('testmempoolaccept', [bytesToHex(raw)]);
      const ms = performance.now() - t0;
      if (!r.ok) return {allowed: false, reason: r.error, ms};
      const entry = r.result[0];
      return {allowed: entry.allowed === true, reason: entry['reject-reason'] ?? '', ms};
    },
    sendRaw: async (raw) => {
      const r = await rpc.attempt('sendrawtransaction', bytesToHex(raw));
      if (!r.ok) return {sent: false, txid: null, reason: r.error};
      const expected = bytesToHex(hashTransactionUiOrder(raw));
      if (r.result !== expected) throw new Error(`TXID mismatch: BCHN=${r.result} vs libauth=${expected}`);
      return {sent: true, txid: r.result, reason: ''};
    },
  });

  try {
    // =========================================================================
    // NODE 1: Stock default mainnet relay policy (-acceptnonstdtxn=0)
    // =========================================================================
    nodeStd = await startNode(bin, {keepDatadir: opts.keepDatadir, acceptNonStd: false});
    const rig = new Rig(nodeStd);
    const rpc = nodeStd.rpc;
    const {tma, sendRaw} = makeHelpers(rpc);
    await rig.init(opts.token);
    console.log(`Node 1 (std) : pid=${nodeStd.pid}, height=${rig.height}, acceptnonstdtxn=0, datadir=${nodeStd.datadir}`);

    // [1/4] Default Relay Rejection Proof (-acceptnonstdtxn=0):
    //       Funding tx (26 x 72 B bare-P2S) relays & mines cleanly;
    //       ~222 KB spending tx rejected SPECIFICALLY & ONLY with `tx-size`!
    const p201 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(201).fill(0x61), valueSatoshis: 10_000n}));
    const p202 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(202).fill(0x61), valueSatoshis: 10_000n}));
    if (!p201.allowed || p202.allowed) {
      throw new Error(`Policy probe failed! 201B=${p201.allowed}(${p201.reason}), 202B=${p202.allowed}(${p202.reason})`);
    }
    const fund1 = rig.fundingTx(fundOuts);
    if (!(await tma(fund1.raw)).allowed) throw new Error('Funding tx 1 rejected by testmempoolaccept');
    if (!(await sendRaw(fund1.raw)).sent) throw new Error('Funding tx 1 sendrawtransaction failed');
    const f1Blk = await rig.generate();
    if (!f1Blk.txids.includes(fund1.txidHex)) throw new Error('Funding tx 1 was not mined');

    const spend1 = buildSpendFromFunding(prog, loaded, outputs, fund1.txid, fundOuts);
    const rRelayStd = await tma(spend1.raw);
    if (rRelayStd.allowed) {
      throw new Error('Unexpected: -acceptnonstdtxn=0 node ALLOWED >100 KB transaction!');
    }
    if (!/\btx-size\b/i.test(rRelayStd.reason)) {
      throw new Error(`Expected ONLY 'tx-size' rejection under -acceptnonstdtxn=0, got: "${rRelayStd.reason}"`);
    }
    console.log(`\n[1/4] Default Relay Rejection Proof PASS (-acceptnonstdtxn=0):`);
    console.log(`      Funding tx (${fund1.bytes} B, ${N_INPUTS} x ${prog.locking.length} B bare-P2S): ALLOWED & MINED`);
    console.log(`      Spend tx   (${spend1.txBytes.toLocaleString()} B, ${N_INPUTS} in): testmempoolaccept REJECTED with exact reason="${rRelayStd.reason}"`);

    // [2/4] Fresh-UTXO Consensus Block-Connect & Timing (validateblocktemplate x reps + submitblock)
    const block1 = rig.buildBlock([spend1.raw]);
    const benchMs = [];
    const rpcMs = [];
    for (let rep = 0; rep < opts.reps; rep++) {
      rig.markLog();
      const t0 = performance.now();
      const v = await rpc.attempt('validateblocktemplate', block1.hex);
      const wall = performance.now() - t0;
      if (!v.ok) throw new Error(`validateblocktemplate FAILED on rep ${rep + 1}: ${v.error}`);
      rpcMs.push(wall);
      await sleep(10);
      const ms = rig.readVerifyMs(N_INPUTS);
      if (ms !== null) benchMs.push(ms);
    }
    const sub1 = await rig.submit(block1);
    if (!sub1.accepted) throw new Error(`submitblock FAILED: ${sub1.reason}`);

    const medBench = benchMs.length ? median(benchMs) : null;
    const medRpc = median(rpcMs);
    console.log(`[2/4] Consensus Block-Connect & Timing PASS (-acceptnonstdtxn=0, par=1, scriptcache=0):`);
    console.log(`      submitblock : ACCEPTED & MINED in 1 block at height ${block1.height} (hash=${block1.hashUi.slice(0, 16)}...)`);
    if (medBench !== null) {
      console.log(`      BCHN Verify ${N_INPUTS} txins (debug=bench, ${benchMs.length}/${opts.reps} reps): median=${medBench.toFixed(2)} ms (min=${Math.min(...benchMs).toFixed(2)} ms, max=${Math.max(...benchMs).toFixed(2)} ms)`);
    }
    console.log(`      validateblocktemplate wall-clock (${opts.reps} reps): median=${medRpc.toFixed(2)} ms`);

    // [3/4] Live Consensus Adversarial Tamper Suite (10/10 cases on fresh unspent UTXOs!)
    const fund2 = rig.fundingTx(fundOuts);
    await rig.mine([fund2.raw]);
    const spend2 = buildSpendFromFunding(prog, loaded, outputs, fund2.txid, fundOuts);
    const tampers = buildTamperCases(spend2, opts.token);

    console.log(`[3/4] Live Consensus Adversarial Tamper Suite (${tampers.length} cases on fresh unspent UTXOs):`);
    for (const tc of tampers) {
      const badBlock = rig.buildBlock([tc.tx.raw]);
      const rCons = await rpc.attempt('validateblocktemplate', badBlock.hex);
      if (rCons.ok) throw new Error(`SECURITY FAILURE! BCHN consensus ACCEPTED tampered block: ${tc.name}`);
      if (!/blk-bad-inputs/i.test(rCons.error || '')) {
        throw new Error(`Tamper "${tc.name}" rejected by unexpected non-script reason: "${rCons.error}"`);
      }
      console.log(`      [REJECTED] ${tc.name.padEnd(54)} | consensus="${rCons.error}"`);
    }

    await nodeStd.stop();
    nodeStd = null;

    // =========================================================================
    // NODE 2: Simulated Relay-Policy Bump (-acceptnonstdtxn=1, same unmodified BCHN!)
    // =========================================================================
    nodeRelay = await startNode(bin, {keepDatadir: opts.keepDatadir, acceptNonStd: true});
    const rig2 = new Rig(nodeRelay);
    const rpc2 = nodeRelay.rpc;
    const h2 = makeHelpers(rpc2);
    await rig2.init(opts.token);

    const fundR = rig2.fundingTx(fundOuts);
    await rig2.mine([fundR.raw]);
    const spendR = buildSpendFromFunding(prog, loaded, outputs, fundR.txid, fundOuts);

    const rTma2 = await h2.tma(spendR.raw);
    if (!rTma2.allowed) throw new Error(`Node 2 (-acceptnonstdtxn=1) REJECTED spend tx in testmempoolaccept: ${rTma2.reason}`);
    const rSend2 = await h2.sendRaw(spendR.raw);
    if (!rSend2.sent) throw new Error(`Node 2 (-acceptnonstdtxn=1) REJECTED spend tx in sendrawtransaction: ${rSend2.reason}`);
    const m2 = await rpc2.call('getmempoolentry', spendR.txidHex);
    if (m2.size !== spendR.txBytes) throw new Error(`Mempool size mismatch: BCHN=${m2.size} vs ${spendR.txBytes}`);
    const blkR = await rig2.generate();
    if (!blkR.txids.includes(spendR.txidHex)) throw new Error('Spend tx was NOT mined by generatetoaddress!');
    if ((await rpc2.call('getrawmempool')).length !== 0) throw new Error('Mempool not empty after mining!');

    console.log(`[4/4] Simulated Relay-Policy Bump PASS (-acceptnonstdtxn=1, same unmodified BCHN):`);
    console.log(`      testmempoolaccept=ALLOWED | sendrawtransaction=OK (${spendR.txidHex}) | generatetoaddress=MINED (block ${blkR.hash.slice(0, 16)}...)`);

    console.log('\n========================================================================');
    console.log('ALL BCHN v29.1.0 1-TX NONSTANDARD SMOKE CHECKS PASSED!');
    console.log(`  Node         : ${bin.version} (regtest, upgrade12=0, par=1)`);
    console.log(`  1-Tx Proof   : ${spend1.txBytes.toLocaleString()} B (${N_INPUTS} inputs, R_nonstd=${prog.locking.length} B, CC=${prog.codeCoreBlob.length} B)`);
    console.log(`  Default Relay: Funding ALLOWED & MINED | Spend REJECTED ONLY with "${rRelayStd.reason}"`);
    console.log(`  Consensus    : 1-BLOCK CONNECTED${medBench !== null ? ` (median single-thread ${N_INPUTS}-txin check: ${medBench.toFixed(2)} ms)` : ''}`);
    console.log(`  Live Tampers : ${tampers.length}/${tampers.length} REJECTED by validateblocktemplate (blk-bad-inputs)`);
    console.log(`  Policy Bump  : -acceptnonstdtxn=1 -> testmempoolaccept=ALLOWED, sendrawtransaction=OK, MINED`);
    console.log('========================================================================');
  } finally {
    await cleanup();
  }
}

main().catch((err) => {
  console.error('\nFAILED:', err?.stack || err);
  process.exit(1);
});
