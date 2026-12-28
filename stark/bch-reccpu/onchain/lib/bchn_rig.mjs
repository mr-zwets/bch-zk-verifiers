// Shared Walletless Unmodified BCHN v29.2.0 Regtest Harness (`bchn_rig.mjs`)
// Used by BOTH `onchain/node-smoke.mjs` (1-TX 32K) and `onchain/node-smoke-ivc.mjs` (2-TX 64K IVC).
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import net from 'node:net';
import {spawn, spawnSync} from 'node:child_process';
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

export const utf8 = (s) => new TextEncoder().encode(s);
export const bytesToHex = (b) => Buffer.from(b).toString('hex');
export const hexToBytes = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
export const cat = (...arrs) => {
  const out = new Uint8Array(arrs.reduce((n, x) => n + x.length, 0));
  let off = 0;
  for (const x of arrs) { out.set(x, off); off += x.length; }
  return out;
};
export const u32le = (n) => {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n >>> 0, true);
  return b;
};
export const varint = (n) => (
  n < 0xfd ? Uint8Array.of(n)
    : n <= 0xffff ? Uint8Array.of(0xfd, n & 0xff, n >> 8)
      : cat(Uint8Array.of(0xfe), u32le(n))
);
export const rev = (b) => Uint8Array.from(b).reverse();
export const cmpBytes = (a, b) => Buffer.compare(a, b);
export const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
export const median = (xs) => {
  const s = [...xs].sort((a, b) => a - b);
  const n = s.length;
  return n % 2 ? s[(n - 1) >> 1] : (s[n / 2 - 1] + s[n / 2]) / 2;
};

export const SIGHASH_ALL_FORKID = 0x41;
export const RIG_SUPPLY = 1n << 62n;

export const scriptNum = (n) => (
  n === 0 ? Uint8Array.of(0)
    : n <= 16 ? Uint8Array.of(0x50 + n)
      : encodeDataPush(bigIntToVmNumber(BigInt(n)))
);

export const subsidy = (h) => {
  const halvings = Math.floor(h / 150);
  return halvings >= 64 ? 0n : 5_000_000_000n >> BigInt(halvings);
};

export function merkleRoot(ids) {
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

export function findBchn(explicitPath) {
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
    const dirs = fs.readdirSync(infraDir)
      .filter((d) => d.startsWith('bitcoin-cash-node-'))
      .sort()
      .reverse();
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

export class RpcError extends Error {
  constructor(method, code, text) {
    super(`${method}: (${code}) ${text}`);
    this.method = method;
    this.code = code;
    this.text = text;
  }
}

export class Rpc {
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

export function buildNodeConf(rpcPort, p2pPort) {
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

export async function startNode(bin, {keepDatadir = false, datadirPrefix = 'bch-l1plonk-bchn-'} = {}) {
  const datadir = fs.mkdtempSync(path.join(os.tmpdir(), datadirPrefix));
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
    rpc,
    datadir,
    debugLog: path.join(datadir, 'regtest', 'debug.log'),
    version: bin.version,
    pid: child.pid ?? 0,
    stop,
  };
}

/**
 * Create a deterministic key/coinbase/category profile and walletless `Rig` factory.
 * Preserves exact deterministic `RIG_CATEGORY` and `RECIPIENT_LOCKING` for each smoke script
 * so cached prod proofs in `/tmp/` remain 100% reusable!
 */
export function createRigProfile({rigSeed, recipientSeed, coinbaseTag, initBlocks = 103}) {
  const RIG_KEY = sha256.hash(utf8(rigSeed));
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

  const RECIPIENT_KEY = sha256.hash(utf8(recipientSeed));
  const RECIPIENT_PUBKEY = (() => {
    const p = secp256k1.derivePublicKeyCompressed(RECIPIENT_KEY);
    if (typeof p === 'string') throw new Error(p);
    return p;
  })();
  const RECIPIENT_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RECIPIENT_PUBKEY), Uint8Array.of(0x88, 0xac));

  const COINBASE_TAG = utf8(coinbaseTag);
  const rigCoinbase = (h) => encodeTransaction({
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

  const RIG_CATEGORY = hashTransactionUiOrder(rigCoinbase(1));

  const signRigInputs = (tx, sourceOutputs) => {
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
  };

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
      for (let i = 0; i < initBlocks; i++) await this.mine();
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

  return {
    RIG_KEY, RIG_PUBKEY, RIG_LOCKING, RIG_ADDRESS,
    RECIPIENT_LOCKING, RIG_CATEGORY, rigCoinbase, signRigInputs, Rig,
  };
}
