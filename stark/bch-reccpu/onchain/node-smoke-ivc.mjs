#!/usr/bin/env node
// Self-contained, unmodified BCHN v29.2.0 regtest smoke-check for the
// 2-Transaction Atomic Multi-Chunk Binary-Tree IVC (`L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K`)
// BCH-2026 verifier (`128.3277 b` at K=8, `128.3253 b` at K=16, `128.3113 b` at K=64,
// immutable universal `RT_PRE`, CashToken NFT+FT atomic custody + live `CTX` + CSV=6 revert!).
//
// Proves end-to-end on stock BCHN v29.2.0 with mainnet relay policy (-acceptnonstdtxn=0)
// and Upgrade 12 (May 2026 CashVM) enabled from block 0:
//   [1/4] Bare-P2S standardness sanity probe (201 B allowed, 202 B rejected, 1 sat/B relay floor)
//   [2/4] Standard 9-output Vault funding tx (1 x `R_VAULT` 61 B + 8 x `R_HELPER` 62 B) -> atomic 0-conf chain:
//         TX 1 (~80.1 KB, 9 inputs -> 4 x 35 B P2SH32 `R_STAGE2(commit1, R_VAULT)` outputs) +
//         TX 2 (~39.1 KB, 4 inputs -> final CashToken recipient) BOTH accepted at 0-conf via
//         `sendrawtransaction` and MINED IN THE EXACT SAME BLOCK via `generatetoaddress`!
//   [3/4] Fresh-UTXO single-thread block-connect consensus (`validateblocktemplate` x N reps with
//         `par=1, maxscriptcachesize=0, debug=bench` median timing) and `submitblock` containing
//         BOTH TX 1 + TX 2 in the SAME block!
//   [4/4] 18/18 live adversarial tampers across TX 1 (atomic vault custody, CashToken theft,
//         input-reordering Vault at IN 1, `commit1` forgery, Merkle siblings, `a_final`),
//         TX 2 (live `CTX` value, live `CTX` CashToken NFT commitment, `PROG_HASH_GL16`, `code2`,
//         GKR4, L1_PLONK AIR), AND CSV revert (seq=5 script check, 5-block BIP68 check, Minting-NFT
//         cloning on OUT 1, extra OUT 2) rejected by BOTH mempool policy AND block consensus —
//         followed by a live honest CSV=6 permissionless revert at 6 confirmations restoring exact
//         Vault BCH + CashTokens to `R_VAULT`!
//
// Usage:
//   BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.2.0/bin node bch-zk-verifiers/stark/bch-reccpu/onchain/node-smoke-ivc.mjs \
//     [--program rust_rollup_pq_32tx|rust_spv_header_chain] [--prod | --dev8] [--token] [--reps 5] \
//     [--proof-dir <dir>] [--bchn-bin <dir-or-binary>] [--dry-run] [--keep-datadir]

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
  buildProgramIvc, buildSpendTxsIvc, buildRevertTxIvc,
  TX1_N_INPUTS, TX2_N_INPUTS, TX1_INPUT_LABELS, TX2_INPUT_LABELS,
  STAGE2_REVERT_CSV_BLOCKS, PROG_HASH_IVC_HEX, RT_PRE_IVC_DEV8_HEX,
} from './tx-ivc.mjs';
import {PLONK64_PROD_CFG, PLONK64_DEV8_CFG} from './lib/l1_plonk_air_64k_cashvm.mjs';
import {ctxOf} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from '../../recursive-rv32im/onchain/lib/vm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_DIR = path.resolve(__dirname, '../prover');
const PROVER_BIN = path.join(PROVER_DIR, 'target/release/bch-reccpu-prover');

function parseArgs(argv) {
  const opts = {
    program: 'rust_rollup_pq_32tx',
    mode: 'prod',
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
    else if (a === '--dev8' || a === '--dev' || a === '--fast') opts.mode = 'dev8';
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
  const valid = ['rust_rollup_pq_32tx', 'rust_spv_header_chain'];
  if (!valid.includes(opts.program)) {
    throw new Error(`Unsupported IVC --program "${opts.program}" (expected ${valid.join(' | ')})`);
  }
  return opts;
}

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

const RIG_KEY = sha256.hash(utf8('bch-reccpu-ivc64 node-smoke rig key v1'));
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

const RECIPIENT_KEY = sha256.hash(utf8('bch-reccpu-ivc64 node-smoke recipient v1'));
const RECIPIENT_PUBKEY = (() => {
  const p = secp256k1.derivePublicKeyCompressed(RECIPIENT_KEY);
  if (typeof p === 'string') throw new Error(p);
  return p;
})();
const RECIPIENT_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RECIPIENT_PUBKEY), Uint8Array.of(0x88, 0xac));

const SIGHASH_ALL_FORKID = 0x41;
const COINBASE_TAG = utf8('bch-ivc64-smoke');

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

function findBchn(explicitPath) {
  const candidates = [];
  const pushCandidate = (p) => {
    if (!p) return;
    if (fs.existsSync(p) && fs.statSync(p).isDirectory()) {
      candidates.push(path.join(p, 'bitcoind'));
    } else {
      candidates.push(p);
    }
  };
  pushCandidate(explicitPath);
  pushCandidate(process.env.BCHN_BIN);
  pushCandidate(path.join(os.homedir(), 'BCH-infra', 'bchn', 'bin'));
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
  const datadir = fs.mkdtempSync(path.join(os.tmpdir(), 'bch-ivc64-bchn-'));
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
  return {
    rpc,
    datadir,
    debugLog: path.join(datadir, 'regtest', 'debug.log'),
    version: bin.version,
    pid: child.pid ?? 0,
    stop,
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
      hex: bytesToHex(body),
      hashUi: bytesToHex(rev(hash)),
      height,
      time,
      bytes: body.length,
      txids: sorted.map((t) => bytesToHex(rev(t.id))),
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
    // Mine past regtest BIP68/BIP112 (CSVHeight = 576 in BCHN) so consensus enforces OP_CHECKSEQUENCEVERIFY just like mainnet!
    for (let i = 0; i < 580; i++) await this.mine();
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
        version: 2,
        locktime: 0,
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
        version: 2,
        locktime: 0,
        inputs: spent.map((c) => ({
          outpointTransactionHash: c.txid,
          outpointIndex: c.vout,
          sequenceNumber: 0,
          unlockingBytecode: new Uint8Array(0),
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
      tx: b.tx,
      sourceOutputs: spent.map((c) => c.output),
      raw: b.raw,
      txid,
      txidHex: bytesToHex(txid),
      bytes: b.raw.length,
      feeSats,
    };
  }
  probeTx(output) {
    const wallet = this.wallet;
    const faucet = this.faucet;
    try {
      return this.fundingTx([output]).raw;
    } finally {
      this.wallet = wallet;
      this.faucet = faucet;
    }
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
// Proof generation & 2-TX rebasing helpers
// -----------------------------------------------------------------------------

const VAULT_SATS = 200_000n;       // Carried through TX 1 OUT 0 -> TX 2 IN 0
const TX1_HELPER_SATS = 20_000n;
const STAGE2_HELPER_SATS = 14_000n; // 3 helper outputs on TX 1 -> TX 2 = 42,000 sats
// TX 1 fee = 8 * 20,000 - 3 * 14,000 = 118,000 sats (~1.46 sat/B)
// TX 2 inputs = 200,000 + 3 * 14,000 = 242,000 sats; final recipient = 190,000 sats -> TX 2 fee = 52,000 sats (~1.65 sat/B)!

function makeFinalOutputs(withToken) {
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

function makeVaultFundingOutputs(lockingVault, lockingHelper, finalOutputs) {
  const tokOut = finalOutputs.find((o) => o.token);
  return Array.from({length: TX1_N_INPUTS}, (_, i) => ({
    lockingBytecode: i === 0 ? lockingVault : lockingHelper,
    valueSatoshis: i === 0 ? VAULT_SATS : TX1_HELPER_SATS,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
}

function loadOrGenerateIvcProof(program, mode, token, ctxBytesHex, explicitProofDir = null) {
  const powMode = mode === 'prod' ? 'prod' : 'dev8';
  const cacheName = `bch-ivc64-smoke-${program}-${powMode}${token ? '-token' : ''}-${ctxBytesHex.slice(0, 12)}`;
  const defaultDir = path.join(os.tmpdir(), cacheName);
  const readDir = (d) => {
    const meta = JSON.parse(fs.readFileSync(path.join(d, 'rt_pre.json'), 'utf8'));
    return {
      proofBytes: fs.readFileSync(path.join(d, 'outer_proof.bin')),
      pubStmtBytes: fs.readFileSync(path.join(d, 'pub_stmt.bin')),
      meta,
      rtPreHex: meta.rt_pre,
      proofDir: d,
    };
  };

  for (const d of [explicitProofDir, defaultDir]) {
    if (!d) continue;
    if (fs.existsSync(path.join(d, 'outer_proof.bin')) && fs.existsSync(path.join(d, 'pub_stmt.bin')) && fs.existsSync(path.join(d, 'rt_pre.json'))) {
      const pubStmt = fs.readFileSync(path.join(d, 'pub_stmt.bin'));
      if (pubStmt.length === 128 && bytesToHex(pubStmt.subarray(96, 128)) === ctxBytesHex) {
        return {...readDir(d), cached: true};
      }
    }
  }

  fs.mkdirSync(defaultDir, {recursive: true});
  console.log(`Generating ${mode === 'prod' ? '128.31b+ PROD (pow=28)' : 'fast dev8 (pow=8)'} IVC proof (--program ${program}) -> ${defaultDir}...`);
  const t0 = performance.now();
  execFileSync(PROVER_BIN, [
    'prove-ivc', '--program', program, '--pow', powMode, '--ctx', ctxBytesHex, '--out', defaultDir,
  ], {stdio: 'inherit', env: {...process.env, RAYON_NUM_THREADS: process.env.RAYON_NUM_THREADS || '8'}});
  const dt = ((performance.now() - t0) / 1000).toFixed(2);
  console.log(`IVC proof generated in ${dt}s.`);
  return {...readDir(defaultDir), cached: false};
}

function rebasePair(prog, proofBytes, pubStmtBytes, finalOutputs, fundingTxid, fundingOutputs, allowProgHashMismatch = false) {
  const tx1Inputs = Array.from({length: TX1_N_INPUTS}, (_, i) => ({txidBytes: fundingTxid, vout: i}));
  const built = buildSpendTxsIvc(prog, proofBytes, pubStmtBytes, finalOutputs, {
    vaultSats: VAULT_SATS,
    helperSats: TX1_HELPER_SATS,
    stage2HelperSats: STAGE2_HELPER_SATS,
    tx1Inputs,
    allowProgHashMismatch,
  });
  const tx1TxidHex = bytesToHex(built.tx1TxidUi);
  const tx2TxidUi = hashTransactionUiOrder(built.tx2Raw);
  const tx2TxidHex = bytesToHex(tx2TxidUi);
  const tx1In = fundingOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const tx1Out = built.tx1.outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const tx2In = built.tx2SourceOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const tx2Out = built.tx2.outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  return {
    ...built,
    tx1SourceOutputs: fundingOutputs,
    tx1TxidHex,
    tx2TxidUi,
    tx2TxidHex,
    tx1FeeSats: tx1In - tx1Out,
    tx2FeeSats: tx2In - tx2Out,
  };
}

const flipBit = (buf, idx, mask = 1) => { const c = Uint8Array.from(buf); c[idx] ^= mask; return c; };

function mutateTxItem(tx, items, inIdx, itemIdx, fn, tailItems = []) {
  const nextItems = items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  nextItems[inIdx][itemIdx] = fn(nextItems[inIdx][itemIdx]);
  const nextTx = {
    ...tx,
    inputs: tx.inputs.map((inp, i) => ({...inp, unlockingBytecode: pushes([...nextItems[i], ...tailItems])})),
  };
  return {tx: nextTx, raw: encodeTransaction(nextTx)};
}

function evalTxWithVm(vmName, tx, sourceOutputs) {
  const perIn = [];
  let accepted = true;
  for (let i = 0; i < tx.inputs.length; i++) {
    const r = evaluate(vmName, sourceOutputs[i].lockingBytecode, tx.inputs[i].unlockingBytecode, {
      inputIndex: i, sourceOutputs, transaction: tx,
    });
    perIn.push(r);
    if (!r.accepted) accepted = false;
  }
  return {accepted, perIn};
}

const isScriptRejection = (reason) => /script-verify-flag|blk-bad-inputs|non-mandatory-script-verify-flag/i.test(reason || '');

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) {
    console.log('Usage: node onchain/node-smoke-ivc.mjs [--program rust_rollup_pq_32tx|rust_spv_header_chain] [--prod|--dev8] [--token] [--reps 5] [--dry-run]');
    return;
  }

  const finalOutputs = makeFinalOutputs(opts.token);
  const ctx = ctxOf(finalOutputs);
  const ctxBytesHex = bytesToHex(ctx.bytes);
  const isProd = opts.mode === 'prod';
  const cfg = isProd ? PLONK64_PROD_CFG : PLONK64_DEV8_CFG;

  const loaded = loadOrGenerateIvcProof(opts.program, opts.mode, opts.token, ctxBytesHex, opts.proofDir);
  const progHashHex = bytesToHex(loaded.pubStmtBytes.subarray(0, 40));
  if (PROG_HASH_IVC_HEX[opts.program] && progHashHex !== PROG_HASH_IVC_HEX[opts.program]) {
    throw new Error(`PROG_HASH mismatch: got ${progHashHex}, expected ${PROG_HASH_IVC_HEX[opts.program]}`);
  }
  if (!isProd && loaded.rtPreHex !== RT_PRE_IVC_DEV8_HEX) {
    throw new Error(`RT_PRE_DEV8 mismatch: got ${loaded.rtPreHex}, expected ${RT_PRE_IVC_DEV8_HEX}`);
  }

  const prog = buildProgramIvc(cfg, {progHash: progHashHex, rtPre: loaded.rtPreHex});
  const fundingOutputs = makeVaultFundingOutputs(prog.lockingVault, prog.lockingHelper, finalOutputs);
  const preview = buildSpendTxsIvc(prog, loaded.proofBytes, loaded.pubStmtBytes, finalOutputs, {
    vaultSats: VAULT_SATS,
    helperSats: TX1_HELPER_SATS,
    stage2HelperSats: STAGE2_HELPER_SATS,
  });

  const tx1Fee = Number(VAULT_SATS + 8n * TX1_HELPER_SATS - (VAULT_SATS + BigInt(TX2_N_INPUTS - 1) * STAGE2_HELPER_SATS));
  const tx2Fee = Number(VAULT_SATS + BigInt(TX2_N_INPUTS - 1) * STAGE2_HELPER_SATS - 190_000n);

  console.log('========================================================================');
  console.log('Multi-Chunk Binary-Tree IVC (`L1_PLONK_64K`) 2-TX Atomic BCHN Smoke Check');
  console.log('========================================================================');
  console.log(`Program      : ${opts.program} (K=${loaded.meta.k_chunks} chunks, ${loaded.meta.total_cycles.toLocaleString()} cycles, ${loaded.meta.total_p2_calls} P2 calls)`);
  console.log(`Mode         : ${isProd ? 'PROD 128.31b+ conservative [BCIKS20] Johnson (pow=28)' : 'fast dev8 (pow=8)'}${opts.token ? ' + CashToken NFT/FT' : ''}`);
  console.log(`Proof dir    : ${loaded.proofDir} (${loaded.proofBytes.length.toLocaleString()} B outer, ${loaded.cached ? 'cached' : 'fresh'})`);
  console.log(`PROG_HASH    : ${prog.progHashHex} (pinned in R_STAGE2!)`);
  console.log(`RT_PRE       : ${prog.rtPreHex} (UNIVERSAL across all ELFs & all K!)`);
  console.log(`Locks        : R_VAULT=${prog.lockingVault.length} B (<=75 B) | R_HELPER=${prog.lockingHelper.length} B (<=201 B) | R_STAGE2=${preview.lockingStage2.length} B P2SH32 (redeem=${preview.redeemStage2.length} B, CSV=${STAGE2_REVERT_CSV_BLOCKS})`);
  console.log(`TX 1         : ${preview.tx1Bytes.toLocaleString()} B (${TX1_N_INPUTS} inputs, fee=${tx1Fee.toLocaleString()} sats = ${(tx1Fee / preview.tx1Bytes).toFixed(2)} sat/B)`);
  console.log(`TX 2         : ${preview.tx2Bytes.toLocaleString()} B (${TX2_N_INPUTS} inputs, fee=${tx2Fee.toLocaleString()} sats = ${(tx2Fee / preview.tx2Bytes).toFixed(2)} sat/B)`);
  console.log(`TOTAL 2-TX   : ${preview.totalBytes.toLocaleString()} B (${TX1_N_INPUTS + TX2_N_INPUTS} total inputs)`);

  if (preview.tx1Bytes > 100_000 || preview.tx2Bytes > 100_000) {
    throw new Error(`TX exceeds 100 KB limit: TX1=${preview.tx1Bytes} B, TX2=${preview.tx2Bytes} B`);
  }

  if (opts.dryRun) {
    const stdVm = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
    const consVm = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';
    const r1s = evalTxWithVm(stdVm, preview.tx1, preview.tx1SourceOutputs);
    const r1c = evalTxWithVm(consVm, preview.tx1, preview.tx1SourceOutputs);
    const r2s = evalTxWithVm(stdVm, preview.tx2, preview.tx2SourceOutputs);
    const r2c = evalTxWithVm(consVm, preview.tx2, preview.tx2SourceOutputs);
    if (!r1s.accepted || !r1c.accepted || !r2s.accepted || !r2c.accepted) {
      throw new Error('Dry-run VM check failed!');
    }
    const maxOp1 = Math.max(...r1s.perIn.map((r, i) => (r.opCost / ((preview.tx1Unl[i].length + 41) * 800)) * 100));
    const maxOp2 = Math.max(...r2s.perIn.map((r, i) => (r.opCost / ((preview.tx2Unl[i].length + 41) * 800)) * 100));
    console.log(`\nDRY-RUN PASS (${stdVm} & ${consVm}): TX1 maxOp=${maxOp1.toFixed(2)}% | TX2 maxOp=${maxOp2.toFixed(2)}%`);
    return;
  }

  const bin = findBchn(opts.bchnBin);
  if (!bin) {
    console.error('\nERROR: No stock Bitcoin Cash Node (bitcoind) binary found.');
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
      return {sent: true, txid: r.result, reason: ''};
    };

    // [1/4] Standardness policy sanity probe
    const p201 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(201).fill(0x61), valueSatoshis: 10_000n}));
    const p202 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(202).fill(0x61), valueSatoshis: 10_000n}));
    const memInfo = await rpc.call('getmempoolinfo');
    if (!p201.allowed || p202.allowed) {
      throw new Error(`Policy probe failed! 201B=${p201.allowed}, 202B=${p202.allowed}`);
    }
    console.log(`\n[1/4] Policy sanity probe PASS: 201 B bare-P2S ALLOWED, 202 B bare-P2S REJECTED (${p202.reason}), minrelaytxfee=${Math.round(memInfo.minrelaytxfee * 1e8)} sat/kB`);

    // [2/4] 0-conf chained mempool relay (TX 1 -> TX 2) & SAME-BLOCK mining!
    const fund1 = rig.fundingTx(fundingOutputs);
    const f1Send = await sendRaw(fund1.raw);
    if (!f1Send.sent) throw new Error(`Funding tx failed: ${f1Send.reason}`);
    await rig.generate();

    const pair1 = rebasePair(prog, loaded.proofBytes, loaded.pubStmtBytes, finalOutputs, fund1.txid, fundingOutputs);
    const t1Tma = await tma(pair1.tx1Raw);
    if (!t1Tma.allowed) throw new Error(`TX 1 REJECTED by testmempoolaccept: ${t1Tma.reason}`);
    const t1Send = await sendRaw(pair1.tx1Raw);
    if (!t1Send.sent) throw new Error(`TX 1 sendrawtransaction failed: ${t1Send.reason}`);

    // Now TX 1 is sitting in mempool at 0-conf -> broadcast TX 2 spending TX 1's 0-conf outputs!
    const t2Tma = await tma(pair1.tx2Raw);
    if (!t2Tma.allowed) throw new Error(`TX 2 REJECTED at 0-conf by testmempoolaccept: ${t2Tma.reason}`);
    const t2Send = await sendRaw(pair1.tx2Raw);
    if (!t2Send.sent) throw new Error(`TX 2 sendrawtransaction failed: ${t2Send.reason}`);

    const mempoolBeforeMine = await rpc.call('getrawmempool');
    if (mempoolBeforeMine.length !== 2) {
      throw new Error(`Expected 2 chained txs in mempool at 0-conf, got ${mempoolBeforeMine.length}`);
    }
    const blk1 = await rig.generate();
    if (!blk1.txids.includes(pair1.tx1TxidHex) || !blk1.txids.includes(pair1.tx2TxidHex)) {
      throw new Error('TX 1 and TX 2 were NOT mined in the exact same block!');
    }
    const memAfter = await rpc.call('getrawmempool');
    if (memAfter.length !== 0) throw new Error(`Mempool not empty after mining (${memAfter.length} left)`);

    console.log(`[2/4] 0-conf Chained Relay & Same-Block Mining PASS:`);
    console.log(`      Vault funding : ${fund1.bytes} B (1x${prog.lockingVault.length}B R_VAULT + 8x${prog.lockingHelper.length}B R_HELPER) -> mined`);
    console.log(`      TX 1 (0-conf) : ${pair1.tx1Bytes.toLocaleString()} B, txid=${pair1.tx1TxidHex} (tma=${t1Tma.ms.toFixed(2)} ms)`);
    console.log(`      TX 2 (0-conf) : ${pair1.tx2Bytes.toLocaleString()} B, txid=${pair1.tx2TxidHex} (tma=${t2Tma.ms.toFixed(2)} ms)`);
    console.log(`      generatetoaddress -> BOTH TX 1 & TX 2 confirmed in SAME block ${blk1.hash.slice(0, 16)}...!`);

    // [3/4] Fresh-UTXO single-thread block-connect consensus (BOTH TX 1 + TX 2 in 1 fresh block, par=1, scriptcache=0!)
    const fund2 = rig.fundingTx(fundingOutputs);
    await rig.mine([fund2.raw]);
    const pair2 = rebasePair(prog, loaded.proofBytes, loaded.pubStmtBytes, finalOutputs, fund2.txid, fundingOutputs);
    const block2 = rig.buildBlock([pair2.tx1Raw, pair2.tx2Raw]);

    const benchMs = [];
    const rpcMs = [];
    const totalTxins = TX1_N_INPUTS + TX2_N_INPUTS;
    for (let rep = 0; rep < opts.reps; rep++) {
      rig.markLog();
      const t0 = performance.now();
      const v = await rpc.attempt('validateblocktemplate', block2.hex);
      const wall = performance.now() - t0;
      if (!v.ok) throw new Error(`validateblocktemplate FAILED on rep ${rep + 1}: ${v.error}`);
      rpcMs.push(wall);
      await sleep(10);
      const ms = rig.readVerifyMs(totalTxins);
      if (ms !== null) benchMs.push(ms);
    }
    const sub2 = await rig.submit(block2);
    if (!sub2.accepted) throw new Error(`submitblock FAILED: ${sub2.reason}`);

    const medBench = benchMs.length ? median(benchMs) : null;
    const medRpc = median(rpcMs);
    console.log(`[3/4] Block-connect Consensus PASS (BOTH TX 1 + TX 2 in 1 block, fresh UTXOs, par=1, scriptcache=0):`);
    console.log(`      submitblock : ACCEPTED at height ${block2.height} (hash=${block2.hashUi.slice(0, 16)}...)`);
    if (medBench !== null) {
      console.log(`      BCHN Verify ${totalTxins} txins (debug=bench, ${benchMs.length}/${opts.reps} reps): median=${medBench.toFixed(2)} ms (min=${Math.min(...benchMs).toFixed(2)} ms, max=${Math.max(...benchMs).toFixed(2)} ms)`);
    }
    console.log(`      validateblocktemplate wall-clock (${opts.reps} reps): median=${medRpc.toFixed(2)} ms`);

    // [4/4] Live Unspent-UTXO Adversarial Tamper Suite across TX 1 AND TX 2!
    const fund3 = rig.fundingTx(fundingOutputs);
    await rig.mine([fund3.raw]);
    const pair3 = rebasePair(prog, loaded.proofBytes, loaded.pubStmtBytes, finalOutputs, fund3.txid, fundingOutputs);

    // TX 1 tampers tested directly against live unspent R_VAULT UTXOs (policy + consensus!)
    const tx1Tampers = [
      {
        name: '1. TX1 Vault satoshi theft (-1 sat on OUT 0)',
        raw: encodeTransaction({
          ...pair3.tx1,
          outputs: pair3.tx1.outputs.map((o, i) => (i === 0 ? {...o, valueSatoshis: o.valueSatoshis - 1n} : o)),
        }),
      },
      ...(opts.token ? [{
        name: '2. TX1 Vault CashToken theft (-1 FT on OUT 0)',
        raw: encodeTransaction({
          ...pair3.tx1,
          outputs: pair3.tx1.outputs.map((o, i) => (i === 0 ? {...o, token: {...o.token, amount: o.token.amount - 1n}} : o)),
        }),
      }] : [{
        name: '2. TX1 Extra unauthorized output appended',
        raw: encodeTransaction({
          ...pair3.tx1,
          outputs: [...pair3.tx1.outputs, {lockingBytecode: RECIPIENT_LOCKING, valueSatoshis: 1000n}],
        }),
      }]),
      {
        name: '3. TX1 Forged R_STAGE2 commit1 byte flip on OUT 0',
        raw: encodeTransaction({
          ...pair3.tx1,
          outputs: pair3.tx1.outputs.map((o, i) => (i === 0 ? {...o, lockingBytecode: flipBit(o.lockingBytecode, 5)} : o)),
        }),
      },
      {
        name: '4. TX1 Tampered Tree_w Merkle sibling (IN 1 push 2)',
        raw: mutateTxItem(pair3.tx1, pair3.tx1Items, 1, 2, (b) => flipBit(b, 0)).raw,
      },
      {
        name: '5. TX1 Tampered Tree_pre Merkle sibling (IN 4 push 2)',
        raw: mutateTxItem(pair3.tx1, pair3.tx1Items, 4, 2, (b) => flipBit(b, 0)).raw,
      },
      {
        name: '6. TX1 Tampered a_final polynomial (IN 7 push 0)',
        raw: mutateTxItem(pair3.tx1, pair3.tx1Items, 7, 0, (b) => flipBit(b, 0)).raw,
      },
      {
        name: '7. TX1 Attack #14: Input-reordering (Victim R_VAULT placed at IN 1, R_HELPER at IN 0)',
        raw: encodeTransaction({
          ...pair3.tx1,
          inputs: [pair3.tx1.inputs[1], pair3.tx1.inputs[0], ...pair3.tx1.inputs.slice(2)],
        }),
      },
    ];

    console.log(`[4/4] Adversarial Tamper & CSV=${STAGE2_REVERT_CSV_BLOCKS} Revert Suite on live unspent UTXOs (policy + block consensus):`);
    let rejected = 0;
    for (const tc of tx1Tampers) {
      const rP = await tma(tc.raw);
      if (rP.allowed) throw new Error(`SECURITY FAILURE! Mempool ACCEPTED ${tc.name}`);
      if (!isScriptRejection(rP.reason)) throw new Error(`${tc.name} non-script reject: ${rP.reason}`);
      const badBlk = rig.buildBlock([tc.raw]);
      const rC = await rpc.attempt('validateblocktemplate', badBlk.hex);
      if (rC.ok) throw new Error(`SECURITY FAILURE! Consensus ACCEPTED ${tc.name}`);
      if (!isScriptRejection(rC.error)) throw new Error(`${tc.name} block non-script reject: ${rC.error}`);
      rejected++;
      console.log(`      [REJECTED] ${tc.name}`);
    }

    // Now mine honest TX 1 + a fee-payer UTXO so live unspent P2SH32 R_STAGE2 UTXOs exist on-chain,
    // then test ALL TX 2 tampers AND the CSV=6 permissionless revert path!
    const revertFeeFund = rig.fundingTx([{lockingBytecode: RIG_LOCKING, valueSatoshis: 10_000n}]);
    await rig.mine([pair3.tx1Raw, revertFeeFund.raw]);
    const tx2Tail = [Uint8Array.of(1), pair3.redeemStage2];
    const tx2Tampers = [
      {
        name: '8. TX2 Live CTX output value tamper (+1 sat)',
        raw: encodeTransaction({
          ...pair3.tx2,
          outputs: pair3.tx2.outputs.map((o, i) => (i === 0 ? {...o, valueSatoshis: o.valueSatoshis + 1n} : o)),
        }),
      },
      {
        name: opts.token ? '9. TX2 Live CTX CashToken NFT commitment tamper' : '9. TX2 Live CTX output locking tamper',
        raw: encodeTransaction({
          ...pair3.tx2,
          outputs: pair3.tx2.outputs.map((o, i) => {
            if (i !== 0) return o;
            if (opts.token && o.token?.nft) {
              return {...o, token: {...o.token, nft: {...o.token.nft, commitment: flipBit(o.token.nft.commitment, 0)}}};
            }
            return {...o, lockingBytecode: flipBit(o.lockingBytecode, 5)};
          }),
        }),
      },
      {
        name: '10. TX2 Tampered PubStmtBytes PROG_HASH_GL16 (IN 0 push 0)',
        raw: mutateTxItem(pair3.tx2, pair3.tx2Items, 0, 0, (b) => flipBit(b, 0), tx2Tail).raw,
      },
      {
        name: '11. TX2 Tampered code2Blob (IN 1 push 0)',
        raw: mutateTxItem(pair3.tx2, pair3.tx2Items, 1, 0, (b) => flipBit(b, 10), tx2Tail).raw,
      },
      {
        name: '12. TX2 Tampered GKR4(L=16) proof (IN 2 push 1)',
        raw: mutateTxItem(pair3.tx2, pair3.tx2Items, 2, 1, (b) => flipBit(b, 0), tx2Tail).raw,
      },
      {
        name: '13. TX2 Tampered L1_PLONK AIR outEvals (IN 3 push 1)',
        raw: mutateTxItem(pair3.tx2, pair3.tx2Items, 3, 1, (b) => flipBit(b, 0), tx2Tail).raw,
      },
      {
        name: '14. TX2 Tampered a_final_pref_chk (IN 3 push 3 -> commit1 mismatch)',
        raw: mutateTxItem(pair3.tx2, pair3.tx2Items, 3, 3, (b) => flipBit(b, 0), tx2Tail).raw,
      },
    ];

    for (const tc of tx2Tampers) {
      const rP = await tma(tc.raw);
      if (rP.allowed) throw new Error(`SECURITY FAILURE! Mempool ACCEPTED ${tc.name}`);
      if (!isScriptRejection(rP.reason)) throw new Error(`${tc.name} non-script reject: ${rP.reason}`);
      const badBlk = rig.buildBlock([tc.raw]);
      const rC = await rpc.attempt('validateblocktemplate', badBlk.hex);
      if (rC.ok) throw new Error(`SECURITY FAILURE! Consensus ACCEPTED ${tc.name}`);
      if (!isScriptRejection(rC.error)) throw new Error(`${tc.name} block non-script reject: ${rC.error}`);
      rejected++;
      console.log(`      [REJECTED] ${tc.name}`);
    }

    // Build signed 2-input permissionless CSV revert tx (IN 0 = R_STAGE2 Vault, IN 1 = RIG_LOCKING fee-payer -> 0 sat loss to Vault!)
    const buildSignedRevert = (seqNum, {feeCoin = null, extraChangeProps = {}, extraOuts = []} = {}) => {
      const coin = feeCoin ?? {
        txid: revertFeeFund.txid,
        vout: 0,
        output: {lockingBytecode: RIG_LOCKING, valueSatoshis: 10_000n},
      };
      const r = buildRevertTxIvc(prog, pair3.tx1TxidUi, pair3.redeemStage2, pair3.tx2SourceOutputs[0], {
        feeInput: coin,
        changeOutput: {lockingBytecode: RIG_LOCKING, valueSatoshis: coin.output.valueSatoshis - 2_000n, ...extraChangeProps},
        sequenceNumber: seqNum,
      });
      const baseTx = extraOuts.length ? {...r.tx, outputs: [...r.tx.outputs, ...extraOuts]} : r.tx;
      const digest = hash256(generateSigningSerializationBch(
        {inputIndex: 1, sourceOutputs: r.sourceOutputs, transaction: baseTx},
        {coveredBytecode: RIG_LOCKING, signingSerializationType: Uint8Array.of(SIGHASH_ALL_FORKID)},
      ));
      const sig = secp256k1.signMessageHashSchnorr(RIG_KEY, digest);
      if (typeof sig === 'string') throw new Error(sig);
      const signedTx = {
        ...baseTx,
        inputs: [
          baseTx.inputs[0],
          {
            ...baseTx.inputs[1],
            unlockingBytecode: cat(
              encodeDataPush(cat(sig, Uint8Array.of(SIGHASH_ALL_FORKID))),
              encodeDataPush(RIG_PUBKEY),
            ),
          },
        ],
      };
      const raw = encodeTransaction(signedTx);
      return {tx: signedTx, raw, bytes: raw.length, txidHex: bytesToHex(hashTransactionUiOrder(raw))};
    };

    // Mine 4 empty blocks so pair3.tx1 has EXACTLY 5 confirmations (< 6):
    //   - Attack #15a (nSequence=5): BIP68-final at 5 confs, so BCHN executes script & REJECTS via OP_CHECKSEQUENCEVERIFY!
    //   - Attack #15b (nSequence=6): REJECTED by BIP68 (`non-BIP68-final` / `bad-txns-nonfinal`) at 5 confs!
    for (let k = 0; k < STAGE2_REVERT_CSV_BLOCKS - 2; k++) await rig.mine();

    const badRevertSeq5 = buildSignedRevert(STAGE2_REVERT_CSV_BLOCKS - 1);
    {
      const rP = await tma(badRevertSeq5.raw);
      if (rP.allowed) throw new Error('SECURITY FAILURE! Mempool ACCEPTED CSV seq=5 revert');
      if (!isScriptRejection(rP.reason)) throw new Error(`CSV seq=5 non-script reject: ${rP.reason}`);
      const rC = await rpc.attempt('validateblocktemplate', rig.buildBlock([badRevertSeq5.raw]).hex);
      if (rC.ok) throw new Error('SECURITY FAILURE! Consensus ACCEPTED CSV seq=5 revert');
      if (!isScriptRejection(rC.error)) throw new Error(`CSV seq=5 block non-script reject: ${rC.error}`);
      rejected++;
      console.log(`      [REJECTED] 15. Attack #15a: Premature CSV revert (nSequence=${STAGE2_REVERT_CSV_BLOCKS - 1} < ${STAGE2_REVERT_CSV_BLOCKS} at 5 confs, script CSV check)`);
    }

    const honestRevert = buildSignedRevert(STAGE2_REVERT_CSV_BLOCKS);
    {
      const rP = await tma(honestRevert.raw);
      if (rP.allowed) throw new Error('SECURITY FAILURE! Mempool ACCEPTED CSV=6 revert at 5 confirmations!');
      if (!/non-BIP68-final/i.test(rP.reason)) throw new Error(`Unexpected 5-conf reject reason: ${rP.reason}`);
      const rC = await rpc.attempt('validateblocktemplate', rig.buildBlock([honestRevert.raw]).hex);
      if (rC.ok) throw new Error('SECURITY FAILURE! Consensus ACCEPTED CSV=6 revert at 5 confirmations!');
      if (!/bad-txns-nonfinal/i.test(rC.error)) throw new Error(`Unexpected 5-conf block reject: ${rC.error}`);
      rejected++;
      console.log(`      [REJECTED] 16. Attack #15b: Premature CSV=${STAGE2_REVERT_CSV_BLOCKS} revert at ${STAGE2_REVERT_CSV_BLOCKS - 1} confs (policy=${rP.reason}, consensus=${rC.error})`);
    }

    // Mine 1 more block so pair3.tx1 has EXACTLY 6 confirmations:
    //   - First test Attack #17: Minting-NFT cloning on Revert OUT 1 (using live Minting NFT UTXO so CashTokens
    //     consensus passes & BCHN MUST reject via our `1 OUTPUTTOKENCATEGORY == empty` script check!)
    //   - And Attack #18: Extra OUT 2 (`TXOUTPUTCOUNT == 3 > 2`, script check!)
    //   - Then broadcast honest CSV=6 revert -> ACCEPTED & MINED!
    await rig.mine();
    const revertExtraTampers = [
      ...(opts.token ? [{
        name: '17. Attack #17: Revert Minting-NFT cloning on OUT 1 (script `1 OUTPUTTOKENCATEGORY == empty` check)',
        raw: buildSignedRevert(STAGE2_REVERT_CSV_BLOCKS, {
          feeCoin: rig.faucet,
          extraChangeProps: {
            token: {
              category: rig.faucet.output.token.category,
              amount: rig.faucet.output.token.amount,
              nft: {capability: 'minting', commitment: hexToBytes('bad0bad0')},
            },
          },
        }).raw,
      }] : []),
      {
        name: `${opts.token ? '18' : '17'}. Attack #18: Revert extra output appended (TXOUTPUTCOUNT == 3 > 2, script check)`,
        raw: buildSignedRevert(STAGE2_REVERT_CSV_BLOCKS, {
          extraOuts: [{lockingBytecode: RIG_LOCKING, valueSatoshis: 1_000n}],
        }).raw,
      },
    ];
    for (const tc of revertExtraTampers) {
      const rP = await tma(tc.raw);
      if (rP.allowed) throw new Error(`SECURITY FAILURE! Mempool ACCEPTED ${tc.name}`);
      if (!isScriptRejection(rP.reason)) throw new Error(`${tc.name} non-script reject: ${rP.reason}`);
      const rC = await rpc.attempt('validateblocktemplate', rig.buildBlock([tc.raw]).hex);
      if (rC.ok) throw new Error(`SECURITY FAILURE! Consensus ACCEPTED ${tc.name}`);
      if (!isScriptRejection(rC.error)) throw new Error(`${tc.name} block non-script reject: ${rC.error}`);
      rejected++;
      console.log(`      [REJECTED] ${tc.name}`);
    }

    const revTma = await tma(honestRevert.raw);
    if (!revTma.allowed) throw new Error(`Honest CSV=${STAGE2_REVERT_CSV_BLOCKS} revert REJECTED at 6 confs: ${revTma.reason}`);
    const revSend = await sendRaw(honestRevert.raw);
    if (!revSend.sent) throw new Error(`Honest CSV revert sendrawtransaction failed: ${revSend.reason}`);
    const revBlk = await rig.generate();
    if (!revBlk.txids.includes(honestRevert.txidHex)) throw new Error('Honest CSV revert tx not mined!');
    const restored = await rpc.call('gettxout', honestRevert.txidHex, 0);
    if (!restored || restored.scriptPubKey.hex !== bytesToHex(prog.lockingVault)) {
      throw new Error('Restored UTXO scriptPubKey != R_VAULT!');
    }
    if (Math.round(restored.value * 1e8) !== Number(VAULT_SATS)) {
      throw new Error(`Restored UTXO value mismatch: ${restored.value} vs ${VAULT_SATS}`);
    }
    if (opts.token) {
      if (!restored.tokenData || restored.tokenData.amount !== String(finalOutputs[0].token.amount)) {
        throw new Error(`Restored UTXO CashToken mismatch: ${JSON.stringify(restored.tokenData)}`);
      }
    }
    console.log(`      [RESTORED] Honest CSV=${STAGE2_REVERT_CSV_BLOCKS} permissionless revert (${honestRevert.bytes} B) ACCEPTED & MINED at 6 confs -> exact R_VAULT (${VAULT_SATS} sats${opts.token ? ' + CashToken NFT/FT' : ''}) restored!`);

    const totalTampers = tx1Tampers.length + tx2Tampers.length + 2 + revertExtraTampers.length;
    console.log('\n========================================================================');
    console.log(`ALL MULTI-CHUNK IVC BCHN SMOKE CHECKS PASSED!`);
    console.log(`  Node       : ${bin.version} (regtest, upgrade12=0, acceptnonstdtxn=0, par=1)`);
    console.log(`  Program    : ${opts.program} (K=${loaded.meta.k_chunks} chunks, ${loaded.meta.total_cycles.toLocaleString()} cycles, ${loaded.meta.total_p2_calls} P2 calls)`);
    console.log(`  TX 1 + TX 2: ${pair1.tx1Bytes.toLocaleString()} B (${TX1_N_INPUTS} in) + ${pair1.tx2Bytes.toLocaleString()} B (${TX2_N_INPUTS} in) = ${pair1.totalBytes.toLocaleString()} B`);
    console.log(`  Locks      : R_VAULT=${prog.lockingVault.length} B | R_HELPER=${prog.lockingHelper.length} B | R_STAGE2=${pair1.lockingStage2.length} B P2SH32 (redeem=${pair1.redeemStage2.length} B, CSV=${STAGE2_REVERT_CSV_BLOCKS})`);
    console.log(`  Mempool    : 0-CONF CHAIN ACCEPTED & MINED IN SAME BLOCK`);
    console.log(`  Consensus  : 1-BLOCK CONNECTED${medBench !== null ? ` (median single-thread Verify ${totalTxins} txins: ${medBench.toFixed(2)} ms)` : ''}`);
    console.log(`  Tampers    : ${rejected}/${totalTampers} REJECTED (policy & consensus) + Honest CSV=${STAGE2_REVERT_CSV_BLOCKS} Revert MINED & VERIFIED`);
    console.log('========================================================================');
  } finally {
    if (node) await node.stop();
  }
}

main().catch((err) => {
  console.error('\nFAILED:', err?.stack || err);
  process.exit(1);
});
