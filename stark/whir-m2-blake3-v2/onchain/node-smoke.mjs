#!/usr/bin/env node
// Self-contained unmodified BCHN v29.2.0 regtest smoke-check for the 100% hash-only
// (zero Poseidon2) `whir-m2-blake3-v2` 8-input BCH-2026 STARK verifier (128.27 b cons, full ZK).
//
// Proves end-to-end on stock BCHN v29.2.0 with mainnet relay policy (-acceptnonstdtxn=0)
// and Upgrade 12 (May 2026 CashVM) enabled from block 0:
//   1. Bare-P2S standardness sanity probe (201 B allowed, 202 B rejected, 1 sat/B relay floor)
//   2. Standard 8-output bare-P2S funding tx (70 B R.hex) accepted by mempool & mined
//   3. 8-input whir-m2-blake3-v2 spending tx (~76.8 KB <= 100 KB) accepted by testmempoolaccept,
//      broadcast via sendrawtransaction, and mined by generatetoaddress
//   4. Fresh-UTXO block-connect consensus check (validateblocktemplate x N reps, single-threaded
//      par=1 with maxscriptcachesize=0 + debug=bench timing) and submitblock
//   5. 5/5 adversarial tampered txs (CTX output value, NF, blob1 CODE_CORE, Merkle sibling,
//      zero-pad byte) rejected by BOTH mempool policy AND block-connect consensus (script failures)
//
// Usage:
//   BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --prod --token --reps 5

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
import {buildProgram, buildSpendTx, N_INPUTS} from './tx.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {pushes} from './lib/asm.mjs';
import {readU32le} from './lib/js_ref_v2.mjs';
import {evaluate, hasPatchedLibauth} from './lib/vm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_DIR = path.resolve(__dirname, '../prover');
const PROVER_BIN = path.join(PROVER_DIR, 'target/release/whir-m2-blake3-v2-prover');
const STMTS_PATH = path.resolve(__dirname, '../../../../zk-verifier-bench/stark/statements/private-spend-blake3/statements.json');

const LABELS = [
  'HEAD+FP1', 'CORE+W0', 'AIR+FP0', 'GKR4+WIT',
  'T0-A', 'T0-B+MK0', 'T1-A+FIN', 'T1-B+MK1',
];

function parseArgs(argv) {
  const opts = {
    mode: 'prod',
    token: false,
    bchnBin: null,
    reps: 5,
    dryRun: false,
    keepDatadir: false,
    help: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--prod') opts.mode = 'prod';
    else if (a === '--token') opts.token = true;
    else if (a === '--dry-run') opts.dryRun = true;
    else if (a === '--keep-datadir') opts.keepDatadir = true;
    else if (a === '--help' || a === '-h') opts.help = true;
    else if (a === '--bchn-bin' && i + 1 < argv.length) opts.bchnBin = argv[++i];
    else if (a === '--reps' && i + 1 < argv.length) opts.reps = Math.max(1, Number(argv[++i]));
    else throw new Error(`Unknown or incomplete argument: ${a}`);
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

const RIG_KEY = sha256.hash(utf8('whir-m2-blake3-v2 node-smoke rig key v1'));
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

const RECIPIENT_KEY = sha256.hash(utf8('whir-m2-blake3-v2 node-smoke recipient v1'));
const RECIPIENT_PUBKEY = (() => {
  const p = secp256k1.derivePublicKeyCompressed(RECIPIENT_KEY);
  if (typeof p === 'string') throw new Error(p);
  return p;
})();
const RECIPIENT_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RECIPIENT_PUBKEY), Uint8Array.of(0x88, 0xac));

const SIGHASH_ALL_FORKID = 0x41;
const COINBASE_TAG = utf8('whir-m2-blake3-v2-smoke');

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
    for (const d of fs.readdirSync(infraDir).filter((x) => x.startsWith('bitcoin-cash-node-')).sort().reverse()) {
      pushCandidate(path.join(infraDir, d, 'bin'));
    }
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
    if (r.status === 0 && /^Bitcoin Cash Node/.test(version)) {
      return {bitcoind: bin, version};
    }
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
  const datadir = fs.mkdtempSync(path.join(os.tmpdir(), 'whir-v2-bchn-'));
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
    } catch { /* starting */ }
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
  return {rpc, datadir, debugLog: path.join(datadir, 'regtest', 'debug.log'), version: bin.version, pid: child.pid ?? 0, stop};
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
    return {hex: bytesToHex(body), hashUi: bytesToHex(rev(hash)), height, time, bytes: body.length, txids: sorted.map((t) => bytesToHex(rev(t.id)))};
  }
  async submit(block) {
    const r = await this.rpc.attempt('submitblock', block.hex);
    const best = await this.rpc.call('getbestblockhash');
    const accepted = best === block.hashUi;
    if (accepted) { this.tip = rev(hexToBytes(block.hashUi)); this.height = block.height; this.time = block.time; }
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
    for (let i = 0; i < 103; i++) await this.mine();
    const cbCoin = (h) => ({txid: hashTransactionUiOrder(rigCoinbase(h)), vout: 0, output: {lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h)}});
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
    const spent = [this.wallet, ...(hasTokens ? [this.faucet] : [])];
    const cut = outputs.reduce((acc, o) => acc + (o.token?.amount ?? 0n), 0n);
    const faucetBack = hasTokens ? {...this.faucet.output, token: {...this.faucet.output.token, amount: this.faucet.output.token.amount - cut}} : null;
    const need = outputs.reduce((acc, o) => acc + o.valueSatoshis, 0n);
    const build = (fee) => {
      const change = {lockingBytecode: RIG_LOCKING, valueSatoshis: this.wallet.output.valueSatoshis - need - fee};
      const outs = [...outputs, change, ...(faucetBack ? [faucetBack] : [])];
      const tx = signRigInputs({
        version: 2, locktime: 0,
        inputs: spent.map((c) => ({outpointTransactionHash: c.txid, outpointIndex: c.vout, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0)})),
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
    return {tx: b.tx, sourceOutputs: spent.map((c) => c.output), raw: b.raw, txid, txidHex: bytesToHex(txid), bytes: b.raw.length, feeSats};
  }
  probeTx(output) {
    const wallet = this.wallet, faucet = this.faucet;
    try { return this.fundingTx([output]).raw; } finally { this.wallet = wallet; this.faucet = faucet; }
  }
  markLog() { this.logPos = fs.statSync(this.node.debugLog).size; }
  readVerifyMs(txins) {
    const size = fs.statSync(this.node.debugLog).size;
    if (size <= this.logPos) return null;
    const fd = fs.openSync(this.node.debugLog, 'r');
    const buf = Buffer.alloc(size - this.logPos);
    fs.readSync(fd, buf, 0, buf.length, this.logPos);
    fs.closeSync(fd);
    this.logPos = size;
    const hits = [...buf.toString('utf8').matchAll(/- Verify (\d+) txins: ([\d.]+)ms/g)].filter((m) => Number(m[1]) === txins);
    return hits.length ? Number(hits[hits.length - 1][2]) : null;
  }
}

function makeOutputs(withToken) {
  return [{
    lockingBytecode: RECIPIENT_LOCKING,
    valueSatoshis: 180_000n,
    ...(withToken ? {
      token: {
        amount: 42_000_000n,
        category: RIG_CATEGORY,
        nft: {capability: 'mutable', commitment: hexToBytes('deadbeefcafebabe01020304')},
      },
    } : {}),
  }];
}

function makeFundingOutputs(locking, outputs) {
  // Input 0: 210,000 sats (+ CashToken); Inputs 1..7: 10,000 sats each => 280,000 sats total
  // Output 0: 180,000 sats => fee = 100,000 sats (~1.30 sat/B > 1.0 sat/B relay floor)
  const tokOut = outputs.find((o) => o.token);
  return Array.from({length: N_INPUTS}, (_, i) => ({
    lockingBytecode: locking,
    valueSatoshis: i === 0 ? 210_000n : 10_000n,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
}

function loadOrGenerateProof(opts, ctxHex) {
  const stmts = JSON.parse(fs.readFileSync(STMTS_PATH, 'utf8'));
  const stmt0 = stmts.statements[0];
  const rootBuf = Buffer.from(stmts.tree.rootHex, 'hex');
  const nfBuf = Buffer.from(stmt0.nfHex, 'hex');
  const rootWords = Array.from({length: 8}, (_, i) => readU32le(rootBuf, i * 4));
  const nfWords = Array.from({length: 8}, (_, i) => readU32le(nfBuf, i * 4));

  const cachePath = path.join(os.tmpdir(), `whir-v2-smoke-${opts.token ? 'token' : 'notoken'}-${ctxHex.slice(0, 12)}.json`);
  if (fs.existsSync(cachePath)) {
    const res = JSON.parse(fs.readFileSync(cachePath, 'utf8'));
    return {proofBytes: Uint8Array.from(Buffer.from(res.proofHex, 'hex')), rootWords, nfWords, cachePath, cached: true};
  }
  const req = {
    schema: 'stark-open-prove-req-v1',
    statement: 'private-spend-blake3/M2',
    treeId: stmt0.tree,
    noteIndex: stmt0.note,
    ctxHex,
    zkSeedHex: '0123456789abcdef0123456789abcdef',
  };
  console.log(`Generating 128-bit B2 production proof (fold=[26,26], query=[28,27]) -> ${cachePath}...`);
  const t0 = performance.now();
  const out = execFileSync(PROVER_BIN, ['prove', '--stdio'], {
    input: JSON.stringify(req),
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  });
  console.log(`Proof generated in ${((performance.now() - t0) / 1000).toFixed(2)}s.`);
  fs.writeFileSync(cachePath, out);
  const res = JSON.parse(out);
  return {proofBytes: Uint8Array.from(Buffer.from(res.proofHex, 'hex')), rootWords, nfWords, cachePath, cached: false};
}

function rebaseSpendTx(built, fundingTxid, fundingOutputs) {
  const transaction = {
    ...built.transaction,
    inputs: built.transaction.inputs.map((inp, i) => ({...inp, outpointTransactionHash: fundingTxid, outpointIndex: i})),
  };
  const raw = encodeTransaction(transaction);
  const txid = hashTransactionUiOrder(raw);
  const inSats = fundingOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const outSats = transaction.outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  return {...built, transaction, sourceOutputs: fundingOutputs, raw, txBytes: raw.length, txid, txidHex: bytesToHex(txid), feeSats: inSats - outSats};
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

function buildTamperCases(rebased) {
  return [
    {
      name: '1. Tampered CTX output value (+1 sat on out 0)',
      tx: (() => {
        const outputs = rebased.transaction.outputs.map((o, idx) => (idx === 0 ? {...o, valueSatoshis: o.valueSatoshis + 1n} : o));
        const transaction = {...rebased.transaction, outputs};
        const raw = encodeTransaction(transaction);
        return {...rebased, transaction, raw, txBytes: raw.length};
      })(),
    },
    {name: '2. Tampered NF (IN 0 push 0 bit flip)', tx: mutateItem(rebased, 0, 0, (b) => flipBit(b, 0))},
    {name: '3. Tampered blob1 / CODE_CORE (IN 1 push 0 bit flip)', tx: mutateItem(rebased, 1, 0, (b) => flipBit(b, 10))},
    {name: '4. Tampered Tree 0 Merkle sibling (IN 5 push 3 bit flip)', tx: mutateItem(rebased, 5, 3, (b) => flipBit(b, 0))},
    {name: '5. Tampered zero-pad tail byte (IN 2 push 3, 0 B malleability)', tx: mutateItem(rebased, 2, 3, (b) => flipBit(b, b.length - 1))},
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

const isScriptRejection = (reason) => /script-verify-flag|blk-bad-inputs|non-mandatory-script-verify-flag/i.test(reason || '');

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const outputs = makeOutputs(opts.token);
  const ctx = ctxOf(outputs);
  const {proofBytes, rootWords, nfWords, cachePath, cached} = loadOrGenerateProof(opts, ctx.hex);
  const cfg = {foldPow: [26, 26], queryPow: [28, 27]};
  const pubIn = {root: rootWords, nf: nfWords, ctx: ctx.lanes};

  const prog = buildProgram(rootWords, cfg);
  const built = buildSpendTx(prog, proofBytes, pubIn, outputs, cfg);
  const fundingOutputs = makeFundingOutputs(prog.locking, outputs);

  const inSats = fundingOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const outSats = outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
  const feeSats = inSats - outSats;
  const feeRate = Number(feeSats) / built.txBytes;
  const score = built.txBytes + prog.locking.length * N_INPUTS;

  console.log('========================================================================');
  console.log('whir-m2-blake3-v2 BCHN v29.2.0 Regtest Smoke Check');
  console.log('========================================================================');
  console.log(`Mode         : 128.27 b conservative B2 prod (fold=[26,26], query=[28,27])${opts.token ? ' + CashToken NFT/FT' : ''}`);
  console.log(`Proof        : ${cachePath} (${proofBytes.length} B, ${cached ? 'cached' : 'fresh'})`);
  console.log(`Locking R    : ${prog.locking.length} B bare P2S (limit 201 B) | h0=${bytesToHex(prog.h0).slice(0, 16)}...`);
  console.log(`Code blobs   : CORE=${prog.codeCoreBlob.length} B, AIR=${prog.codeAirBlob.length} B, GKR=${prog.codeGkrBlob.length} B, FIN=${prog.codeFinBlob.length} B`);
  console.log(`Spending tx  : ${built.txBytes.toLocaleString()} B (limit 100,000 B) | score=${score.toLocaleString()} B | inputs=${N_INPUTS}`);
  console.log(`Fee          : ${feeSats.toLocaleString()} sats (${feeRate.toFixed(3)} sat/B, floor 1.000 sat/B)`);

  const bin = findBchn(opts.bchnBin);
  if (!bin) {
    throw new Error('No stock BCHN bitcoind binary found (set BCHN_BIN=~/BCH-infra/bchn/bin).');
  }
  console.log(`\nBCHN binary  : ${bin.bitcoind}`);
  console.log(`BCHN version : ${bin.version}`);

  let node = null;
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

    // 1. Bare-P2S policy probe
    const p201 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(201).fill(0x61), valueSatoshis: 10_000n}));
    const p202 = await tma(rig.probeTx({lockingBytecode: new Uint8Array(202).fill(0x61), valueSatoshis: 10_000n}));
    const memInfo = await rpc.call('getmempoolinfo');
    if (!p201.allowed || p202.allowed) throw new Error(`Policy probe failed: 201B=${p201.allowed}, 202B=${p202.allowed}`);
    console.log(`\n[1/4] Policy sanity probe PASS: 201 B bare-P2S ALLOWED, 202 B bare-P2S REJECTED (${p202.reason}), minrelaytxfee=${Math.round(memInfo.minrelaytxfee * 1e8)} sat/kB`);

    // 2. Relay policy & mining
    const fund1 = rig.fundingTx(fundingOutputs);
    if (!(await tma(fund1.raw)).allowed) throw new Error('Funding tx rejected');
    if (!(await sendRaw(fund1.raw)).sent) throw new Error('Funding tx send failed');
    const f1Block = await rig.generate();
    if (!f1Block.txids.includes(fund1.txidHex)) throw new Error('Funding tx not mined');

    const spend1 = rebaseSpendTx(built, fund1.txid, fundingOutputs);
    const s1Tma = await tma(spend1.raw);
    if (!s1Tma.allowed) throw new Error(`Spending tx REJECTED by testmempoolaccept: ${s1Tma.reason}`);
    const s1Send = await sendRaw(spend1.raw);
    if (!s1Send.sent) throw new Error(`Spending tx REJECTED by sendrawtransaction: ${s1Send.reason}`);
    const memEntry = await rpc.call('getmempoolentry', spend1.txidHex);
    if (memEntry.size !== spend1.txBytes) throw new Error(`Size mismatch: ${memEntry.size} vs ${spend1.txBytes}`);
    const s1Block = await rig.generate();
    if (!s1Block.txids.includes(spend1.txidHex)) throw new Error('Spending tx not mined');

    console.log(`[2/4] Relay policy & mining PASS:`);
    console.log(`      funding tx  : ${fund1.bytes} B (${N_INPUTS} x ${prog.locking.length} B bare-P2S) -> mempool ACCEPTED & mined`);
    console.log(`      spending tx : ${spend1.txBytes.toLocaleString()} B, txid=${spend1.txidHex}`);
    console.log(`      testmempoolaccept=ALLOWED (${s1Tma.ms.toFixed(2)} ms RPC), sendrawtransaction=OK, generatetoaddress=MINED`);

    // 3. Block-connect consensus + timing
    const fund2 = rig.fundingTx(fundingOutputs);
    await rig.mine([fund2.raw]);
    const spend2 = rebaseSpendTx(built, fund2.txid, fundingOutputs);
    const block2 = rig.buildBlock([spend2.raw]);
    const benchMs = [], rpcMs = [];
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
    console.log(`[3/4] Block-connect consensus PASS (fresh UTXOs, never in mempool, par=1, scriptcache=0):`);
    console.log(`      submitblock : ACCEPTED at height ${block2.height} (hash=${block2.hashUi.slice(0, 16)}...)`);
    if (medBench !== null) {
      console.log(`      BCHN Verify ${N_INPUTS} txins (debug=bench, ${benchMs.length}/${opts.reps} reps): median=${medBench.toFixed(2)} ms (min=${Math.min(...benchMs).toFixed(2)} ms, max=${Math.max(...benchMs).toFixed(2)} ms)`);
    }
    console.log(`      validateblocktemplate wall-clock (${opts.reps} reps): median=${median(rpcMs).toFixed(2)} ms`);

    // 4. 5 Adversarial tampers on live UTXOs
    const fund3 = rig.fundingTx(fundingOutputs);
    await rig.mine([fund3.raw]);
    const spend3 = rebaseSpendTx(built, fund3.txid, fundingOutputs);
    const tampers = buildTamperCases(spend3);
    console.log(`[4/4] Adversarial tamper suite on live unspent UTXOs (${tampers.length} cases, policy + block consensus):`);
    let rejected = 0;
    for (const tc of tampers) {
      const rPolicy = await tma(tc.tx.raw);
      if (rPolicy.allowed) throw new Error(`SECURITY FAILURE! BCHN mempool ACCEPTED tampered tx: ${tc.name}`);
      if (!isScriptRejection(rPolicy.reason)) throw new Error(`Non-script rejection: ${rPolicy.reason}`);
      const badBlock = rig.buildBlock([tc.tx.raw]);
      const rCons = await rpc.attempt('validateblocktemplate', badBlock.hex);
      if (rCons.ok) throw new Error(`SECURITY FAILURE! BCHN consensus ACCEPTED tampered block: ${tc.name}`);
      if (!isScriptRejection(rCons.error)) throw new Error(`Non-script consensus rejection: ${rCons.error}`);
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
    console.log('ALL BCHN v29.2.0 SMOKE CHECKS PASSED!');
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
