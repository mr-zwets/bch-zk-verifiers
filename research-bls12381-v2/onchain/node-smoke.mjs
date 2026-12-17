#!/usr/bin/env node
// Self-contained unmodified BCHN v29.1.0 regtest smoke-check for the 4-input
// Bare P2S BLS12-381 Groth16 BCH-native v2 verifier (32,967 B, 0 B zero-padding).
//
// Proves end-to-end on stock BCHN v29.1.0 with mainnet relay policy (-acceptnonstdtxn=0)
// and Upgrade 12 (May 2026 CashVM) enabled from block 0:
//   1. Bare-P2S standardness sanity probe (201 B allowed, 202 B rejected)
//   2. Standard 4-output Bare-P2S funding tx (68 B locking) accepted by mempool & mined
//   3. 4-input bls12381-v2 spending tx (`committed`, 32,695 B raw / 32,967 B score) accepted
//      by testmempoolaccept, broadcast via sendrawtransaction, and mined by generatetoaddress
//   4. Worst-case `ALL15` (`n_q = 116`) spending tx accepted by mempool & mined
//   5. Fresh-UTXO single-threaded block-connect consensus timing (validateblocktemplate x 5 reps,
//      par=1, maxscriptcachesize=0, debug=bench)
//   6. 6/6 adversarial tampered txs (n0+1, A off-curve, BLOB bit flip, CL handoff tamper,
//      +p canonical alias, trailing push after BLOB) rejected by BOTH mempool AND block-connect!
//
// Usage: node node-smoke.mjs [--reps 5] [--bchn-bin <path>]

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
import {FIXTURES, G1, mint, mod, p} from './math.mjs';
import {ALL15} from './worst.mjs';
import {finishWitness, leN, prove, pushesOf, rdle, STMT, txPushes} from './protocol.mjs';
import {blob, locking, pushesFor, R, unlockingsOf, encodeWith} from './transaction.mjs';

const args = process.argv.slice(2);
let REPS = 5;
let EXPLICIT_BIN = null;
for (let i = 0; i < args.length; i++) {
  if (args[i] === '--reps' && i + 1 < args.length) REPS = Math.max(1, Number(args[++i]));
  else if (args[i] === '--bchn-bin' && i + 1 < args.length) EXPLICIT_BIN = args[++i];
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
const u32le = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; };
const varint = (n) => (n < 0xfd ? Uint8Array.of(n) : n <= 0xffff ? Uint8Array.of(0xfd, n & 0xff, n >> 8) : cat(Uint8Array.of(0xfe), u32le(n)));
const rev = (b) => Uint8Array.from(b).reverse();
const cmpBytes = (a, b) => Buffer.compare(a, b);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const median = (xs) => { const s = [...xs].sort((a, b) => a - b); const n = s.length; return n % 2 ? s[(n - 1) >> 1] : (s[n / 2 - 1] + s[n / 2]) / 2; };

const RIG_KEY = sha256.hash(utf8('bls12381-v2 node-smoke rig key'));
const RIG_PUBKEY = secp256k1.derivePublicKeyCompressed(RIG_KEY);
const RIG_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RIG_PUBKEY), Uint8Array.of(0x88, 0xac));
const RIG_ADDRESS = lockingBytecodeToCashAddress({bytecode: RIG_LOCKING, prefix: 'bchreg'}).address;
const SIGHASH_ALL_FORKID = 0x41;
const COINBASE_TAG = utf8('bls12381-v2-smoke');

const scriptNum = (n) => (n === 0 ? Uint8Array.of(0) : n <= 16 ? Uint8Array.of(0x50 + n) : encodeDataPush(bigIntToVmNumber(BigInt(n))));
const subsidy = (h) => { const halvings = Math.floor(h / 150); return halvings >= 64 ? 0n : 5_000_000_000n >> BigInt(halvings); };

function rigCoinbase(h) {
  return encodeTransaction({
    version: 2, locktime: 0,
    inputs: [{outpointTransactionHash: new Uint8Array(32), outpointIndex: 0xffffffff, sequenceNumber: 0xffffffff, unlockingBytecode: cat(scriptNum(h), encodeDataPush(COINBASE_TAG))}],
    outputs: [{lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h)}],
  });
}

function signRigInputs(tx, sourceOutputs) {
  const inputs = tx.inputs.map((input, i) => {
    const digest = hash256(generateSigningSerializationBch(
      {inputIndex: i, sourceOutputs, transaction: tx},
      {coveredBytecode: RIG_LOCKING, signingSerializationType: Uint8Array.of(SIGHASH_ALL_FORKID)},
    ));
    const sig = secp256k1.signMessageHashSchnorr(RIG_KEY, digest);
    return {...input, unlockingBytecode: cat(encodeDataPush(cat(sig, Uint8Array.of(SIGHASH_ALL_FORKID))), encodeDataPush(RIG_PUBKEY))};
  });
  return {...tx, inputs};
}

function merkleRoot(ids) {
  let level = ids;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) next.push(hash256(cat(level[i], level[i + 1] ?? level[i])));
    level = next;
  }
  return level[0];
}

function findBchn(explicitPath) {
  const candidates = [];
  const pushC = (p) => { if (!p) return; candidates.push(fs.existsSync(p) && fs.statSync(p).isDirectory() ? path.join(p, 'bitcoind') : p); };
  pushC(explicitPath);
  pushC(process.env.BCHN_BIN);
  pushC(path.join(os.homedir(), 'BCH-infra', 'bitcoin-cash-node-29.1.0', 'bin'));
  const infraDir = path.join(os.homedir(), 'BCH-infra');
  if (fs.existsSync(infraDir)) {
    for (const d of fs.readdirSync(infraDir).filter((d) => d.startsWith('bitcoin-cash-node-')).sort().reverse()) pushC(path.join(infraDir, d, 'bin'));
  }
  const which = spawnSync('which', ['bitcoind'], {encoding: 'utf8'});
  if (which.status === 0 && which.stdout.trim()) pushC(which.stdout.trim());
  for (const bin of [...new Set(candidates)]) {
    if (!bin || !fs.existsSync(bin)) continue;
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
    srv.listen(0, '127.0.0.1', () => { const port = srv.address().port; srv.close(() => resolve(port)); });
  });
}

class RpcError extends Error {
  constructor(method, code, text) { super(`${method}: (${code}) ${text}`); this.method = method; this.code = code; this.text = text; }
}

class Rpc {
  constructor(datadir, port) { this.datadir = datadir; this.port = port; this.auth = ''; }
  cookie() {
    if (!this.auth) this.auth = 'Basic ' + Buffer.from(fs.readFileSync(path.join(this.datadir, 'regtest', '.cookie'), 'utf8').trim()).toString('base64');
    return this.auth;
  }
  async call(method, ...params) {
    const r = await fetch(`http://127.0.0.1:${this.port}/`, {
      method: 'POST', headers: {'content-type': 'application/json', authorization: this.cookie()},
      body: JSON.stringify({jsonrpc: '1.0', id: 1, method, params}),
    });
    const j = await r.json();
    if (j.error) throw new RpcError(method, j.error.code, j.error.message);
    return j.result;
  }
  async attempt(method, ...params) {
    try { return {ok: true, result: await this.call(method, ...params)}; }
    catch (e) { if (e instanceof RpcError) return {ok: false, error: e.text, code: e.code}; throw e; }
  }
}

async function startNode(bin) {
  const datadir = fs.mkdtempSync(path.join(os.tmpdir(), 'bls12381-v2-bchn-'));
  const rpcPort = await freePort(), p2pPort = await freePort();
  fs.writeFileSync(path.join(datadir, 'bitcoin.conf'), [
    'regtest=1', '[regtest]', `rpcport=${rpcPort}`, `port=${p2pPort}`,
    'rpcbind=127.0.0.1', 'rpcallowip=127.0.0.1', 'listen=0', 'dnsseed=0', 'connect=0',
    'disablewallet=1', 'server=1', 'txindex=0', 'upgrade12activationheight=0',
    'acceptnonstdtxn=0', 'maxscriptcachesize=0', 'maxsigcachesize=0',
    'par=1', 'debug=bench', 'logtimemicros=1', 'printtoconsole=0', 'persistmempool=0', 'rpcservertimeout=600',
  ].join('\n') + '\n');
  const child = spawn(bin.bitcoind, [`-datadir=${datadir}`], {stdio: 'ignore'});
  let exited = false;
  const gone = new Promise((resolve) => child.once('exit', () => { exited = true; resolve(); }));
  const kill = () => { if (!exited) child.kill('SIGTERM'); };
  process.once('exit', kill);
  const rpc = new Rpc(datadir, rpcPort);
  let stopped = false;
  const stop = async () => {
    if (stopped) return; stopped = true;
    if (!exited) { try { await rpc.call('stop'); } catch { kill(); } await Promise.race([gone, sleep(15_000)]); if (!exited) { child.kill('SIGKILL'); await gone; } }
    process.removeListener('exit', kill);
    fs.rmSync(datadir, {recursive: true, force: true});
  };
  for (let i = 0; i < 300; i++) {
    if (exited) break;
    try { if (fs.existsSync(path.join(datadir, 'regtest', '.cookie'))) { await rpc.call('getblockcount'); break; } } catch {}
    await sleep(100);
  }
  if (exited) { await stop(); throw new Error('BCHN exited during startup'); }
  return {rpc, datadir, debugLog: path.join(datadir, 'regtest', 'debug.log'), version: bin.version, stop};
}

class Rig {
  constructor(node) { this.node = node; this.rpc = node.rpc; this.tip = new Uint8Array(32); this.height = 0; this.time = 0; this.bits = 0x207fffff; this.wallet = null; this.logPos = 0; }
  async sync() {
    const info = await this.rpc.call('getblockchaininfo');
    const hdr = await this.rpc.call('getblockheader', info.bestblockhash);
    this.height = info.blocks; this.tip = rev(hexToBytes(info.bestblockhash)); this.time = Math.max(hdr.time, this.time); this.bits = parseInt(hdr.bits, 16);
  }
  buildBlock(txs) {
    const height = this.height + 1, cb = rigCoinbase(height);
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
    return {hex: bytesToHex(body), hashUi: bytesToHex(rev(hash)), height, time, bytes: body.length};
  }
  async submit(block) {
    const r = await this.rpc.attempt('submitblock', block.hex);
    const accepted = (await this.rpc.call('getbestblockhash')) === block.hashUi;
    if (accepted) { this.tip = rev(hexToBytes(block.hashUi)); this.height = block.height; this.time = block.time; }
    return {accepted, reason: r.ok ? r.result : r.error};
  }
  async mine(txs = []) { const b = this.buildBlock(txs); const s = await this.submit(b); if (!s.accepted) throw new Error(`submitblock failed: ${s.reason}`); return b; }
  async generate() { const [hash] = await this.rpc.call('generatetoaddress', 1, RIG_ADDRESS); const block = await this.rpc.call('getblock', hash, 1); await this.sync(); return {hash, txids: block.tx}; }
  async init() {
    await this.sync();
    for (let i = 0; i < 103; i++) await this.mine();
    this.wallet = {txid: hashTransactionUiOrder(rigCoinbase(2)), vout: 0, output: {lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(2)}};
  }
  fundingTx(outputs) {
    const need = outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
    const build = (fee) => {
      const change = {lockingBytecode: RIG_LOCKING, valueSatoshis: this.wallet.output.valueSatoshis - need - fee};
      const tx = signRigInputs({version: 2, locktime: 0, inputs: [{outpointTransactionHash: this.wallet.txid, outpointIndex: this.wallet.vout, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0)}], outputs: [...outputs, change]}, [this.wallet.output]);
      return {tx, raw: encodeTransaction(tx), change, changeIndex: outputs.length};
    };
    const size = build(0n).raw.length;
    const b = build(BigInt(2 * size));
    const txid = hashTransactionUiOrder(b.raw);
    this.wallet = {txid, vout: b.changeIndex, output: b.change};
    return {raw: b.raw, txid, txidHex: bytesToHex(txid), bytes: b.raw.length};
  }
  probeTx(output) { const w = this.wallet; try { return this.fundingTx([output]).raw; } finally { this.wallet = w; } }
  markLog() { this.logPos = fs.statSync(this.node.debugLog).size; }
  readBench(txins) {
    const size = fs.statSync(this.node.debugLog).size;
    if (size <= this.logPos) return {verifyMs: null, connectMs: null, raw: ''};
    const fd = fs.openSync(this.node.debugLog, 'r');
    const buf = Buffer.alloc(size - this.logPos);
    fs.readSync(fd, buf, 0, buf.length, this.logPos);
    fs.closeSync(fd);
    this.logPos = size;
    const text = buf.toString('utf8');
    const vHits = [...text.matchAll(/- Verify (\d+) txins: ([\d.]+)ms/g)].filter((m) => Number(m[1]) === txins);
    const cHits = [...text.matchAll(/- Connect (\d+) transactions: ([\d.]+)ms/g)];
    return {
      verifyMs: vHits.length ? Number(vHits[vHits.length - 1][2]) : null,
      connectMs: cHits.length ? Number(cHits[cHits.length - 1][2]) : null,
      raw: text,
    };
  }
}

function buildSpendRaw(unl, fundTxid) {
  // 4 inputs @ 25,000 sats = 100,000 sats; 1 output @ 50,000 sats => fee = 50,000 sats (~1.5 sat/B > 1.0 sat/B relay floor)
  const tx = {
    version: 2, locktime: 0,
    inputs: unl.map((u, i) => ({outpointTransactionHash: fundTxid, outpointIndex: i, sequenceNumber: 0, unlockingBytecode: Uint8Array.from(u)})),
    outputs: [{lockingBytecode: RIG_LOCKING, valueSatoshis: 50_000n}],
  };
  return encodeTransaction(tx);
}

const isScriptRejection = (reason) => /script-verify-flag|blk-bad-inputs|non-mandatory-script-verify-flag/i.test(reason || '');

async function main() {
  const bin = findBchn(EXPLICIT_BIN);
  if (!bin) throw new Error('BCHN bitcoind not found (tried ~/BCH-infra/bitcoin-cash-node-29.1.0/bin and PATH)');
  console.log(`Found ${bin.version} at ${bin.bitcoind}`);

  const node = await startNode(bin);
  try {
    const rig = new Rig(node);
    await rig.init();

    // 1. Bare-P2S standardness probe (201 B ok, 202 B rejected)
    const p201 = await node.rpc.call('testmempoolaccept', [bytesToHex(rig.probeTx({lockingBytecode: new Uint8Array(201).fill(0x51), valueSatoshis: 10_000n}))]);
    const p202 = await node.rpc.call('testmempoolaccept', [bytesToHex(rig.probeTx({lockingBytecode: new Uint8Array(202).fill(0x51), valueSatoshis: 10_000n}))]);
    if (!p201[0].allowed || p202[0].allowed) throw new Error(`Bare P2S probe unexpected: 201=${p201[0].allowed}, 202=${p202[0].allowed}`);
    console.log(`[1/6] Bare-P2S standardness probe OK (201 B allowed, 202 B rejected: ${p202[0]['reject-reason']}); our locking=${locking.length} B`);

    // 2. Fund & mine 4 Bare-P2S outputs for `committed`
    const fundOuts = Array.from({length: 4}, () => ({lockingBytecode: Uint8Array.from(locking), valueSatoshis: 25_000n}));
    const fund1 = rig.fundingTx(fundOuts);
    const f1Acc = await node.rpc.call('testmempoolaccept', [bytesToHex(fund1.raw)]);
    if (!f1Acc[0].allowed) throw new Error(`Funding tx rejected: ${f1Acc[0]['reject-reason']}`);
    await node.rpc.call('sendrawtransaction', bytesToHex(fund1.raw));
    await rig.generate();
    console.log(`[2/6] 4-output Bare-P2S funding tx (${fund1.bytes} B) accepted & mined`);

    // 3. Test `committed` spend: testmempoolaccept + validateblocktemplate x REPS + sendrawtransaction + generatetoaddress
    const honest = prove(FIXTURES.committed);
    const basePushes = txPushes(honest, blob);
    const unlCommitted = unlockingsOf(basePushes);
    const rawCommitted = buildSpendRaw(unlCommitted, fund1.txid);
    const tma1 = await node.rpc.call('testmempoolaccept', [bytesToHex(rawCommitted)]);
    if (!tma1[0].allowed) throw new Error(`committed spend rejected by mempool: ${tma1[0]['reject-reason']}`);

    // Measure single-threaded block-connect validation latency via validateblocktemplate x REPS (before mining!)
    const blkCommitted = rig.buildBlock([rawCommitted]);
    const times = [], walls = [], connects = [];
    for (let rep = 0; rep < REPS; rep++) {
      rig.markLog();
      const t0 = performance.now();
      const vbt = await node.rpc.attempt('validateblocktemplate', blkCommitted.hex);
      const wall = performance.now() - t0;
      if (!vbt.ok) throw new Error(`validateblocktemplate failed: ${vbt.error}`);
      const b = rig.readBench(4);
      times.push(b.verifyMs ?? wall);
      connects.push(b.connectMs ?? wall);
      walls.push(wall);
    }
    const medMs = median(times), medConnectMs = median(connects), medWallMs = median(walls);
    await node.rpc.call('sendrawtransaction', bytesToHex(rawCommitted));
    const gen1 = await rig.generate();
    const txidCommitted = bytesToHex(hashTransactionUiOrder(rawCommitted));
    if (!gen1.txids.includes(txidCommitted)) throw new Error('committed tx not mined');
    console.log(`[3/6] committed spend (${rawCommitted.length} B raw, ${locking.length * 4 + rawCommitted.length} B with P2PKH out) ACCEPTED by mempool & MINED! par=1 connect=${medConnectMs.toFixed(2)} ms, verify4=${medMs.toFixed(2)} ms, wall=${medWallMs.toFixed(2)} ms (connect runs: ${connects.map((x) => x.toFixed(2)).join(', ')} ms)`);

    // 4. Worst-case ALL15 (n_q = 116)
    const fund2 = rig.fundingTx(fundOuts);
    await node.rpc.call('sendrawtransaction', bytesToHex(fund2.raw));
    await rig.generate();
    const {pushes: pAll15} = pushesFor(mint([ALL15, ALL15]));
    const rawAll15 = buildSpendRaw(unlockingsOf(pAll15), fund2.txid);
    const tmaAll15 = await node.rpc.call('testmempoolaccept', [bytesToHex(rawAll15)]);
    if (!tmaAll15[0].allowed) throw new Error(`ALL15 spend rejected by mempool: ${tmaAll15[0]['reject-reason']}`);
    const blkAll15 = rig.buildBlock([rawAll15]);
    rig.markLog();
    const t0All15 = performance.now();
    const vbtAll15 = await node.rpc.attempt('validateblocktemplate', blkAll15.hex);
    const wallAll15 = performance.now() - t0All15;
    if (!vbtAll15.ok) throw new Error(`ALL15 validateblocktemplate failed: ${vbtAll15.error}`);
    const bAll15 = rig.readBench(4);
    await node.rpc.call('sendrawtransaction', bytesToHex(rawAll15));
    await rig.generate();
    console.log(`[4/6] ALL15 worst-case spend (${rawAll15.length} B raw) ACCEPTED by mempool & MINED! par=1 connect=${bAll15.connectMs?.toFixed(2)} ms, verify4=${bAll15.verifyMs?.toFixed(2)} ms, wall=${wallAll15.toFixed(2)} ms`);

    // 5. Fund fresh UTXOs for adversarial tamper tests (both mempool AND validateblocktemplate must reject!)
    const fund3 = rig.fundingTx(fundOuts);
    await node.rpc.call('sendrawtransaction', bytesToHex(fund3.raw));
    await rig.generate();
    const idx = (h, name) => pushesOf(h).findIndex((x) => x.name === name);
    const cloneP = () => basePushes.map((a) => a.map((b) => Buffer.from(b)));

    const tampers = [
      {
        name: '1. Public input n0 + 1',
        unl: (() => { const ps = cloneP(); const g = ps[0][idx(0, 'G')]; leN(rdle(g, STMT.n0, 32) + 1n, 32).copy(g, STMT.n0); return unlockingsOf(ps); })(),
      },
      {
        name: '2. Proof point A off-curve (yA + 1, consistent witness)',
        unl: (() => {
          const A = FIXTURES.committed.proof.a.toAffine();
          const pa = G1.fromAffine({x: A.x, y: mod(A.y + 1n)});
          return unlockingsOf(txPushes(prove({inputs: FIXTURES.committed.inputs, proof: {...FIXTURES.committed.proof, a: pa}}, {forge: true}), blob));
        })(),
      },
      {
        name: '3. BLOB program part tampered (IN 3 bit flip)',
        unl: (() => { const ps = cloneP(); ps[3][idx(3, 'BLOB')][100] ^= 1; return unlockingsOf(ps); })(),
      },
      {
        name: '4. Handoff claim CL tampered (IN 1 R~_1 + 1)',
        unl: (() => { const ps = cloneP(); ps[1][idx(1, 'CL')][0] ^= 1; return unlockingsOf(ps); })(),
      },
      {
        name: '5. Non-canonical xA + p alias (consistent transcript)',
        unl: (() => {
          const regs = honest.regions.map((g) => Buffer.from(g));
          leN(rdle(regs[0], STMT.xA, 48) + p, 48).copy(regs[0], STMT.xA);
          return unlockingsOf(txPushes(finishWitness(honest, regs), blob));
        })(),
      },
      {
        name: '6. Trailing push appended after BLOB (IN 1)',
        unl: (() => { const u = unlockingsOf(cloneP()); u[1] = Buffer.concat([Buffer.from(u[1]), Buffer.of(0x01, 0x00)]); return u; })(),
      },
    ];

    let rejCount = 0;
    for (const tc of tampers) {
      const raw = buildSpendRaw(tc.unl, fund3.txid);
      const tma = await node.rpc.call('testmempoolaccept', [bytesToHex(raw)]);
      const vbt = await node.rpc.attempt('validateblocktemplate', rig.buildBlock([raw]).hex);
      const memOk = !tma[0].allowed && isScriptRejection(tma[0]['reject-reason']);
      const blkOk = !vbt.ok && isScriptRejection(vbt.error);
      if (!memOk || !blkOk) throw new Error(`Tamper case failed: ${tc.name} mem=${JSON.stringify(tma[0])} blk=${JSON.stringify(vbt)}`);
      rejCount++;
      console.log(`  [REJECTED] ${tc.name} -> mempool: ${tma[0]['reject-reason']} | block: ${vbt.error}`);
    }
    console.log(`[5/6] Adversarial tamper checks: ${rejCount}/${tampers.length} rejected by BOTH mempool policy AND block-connect consensus!`);

    // 6. Clean summary JSON
    const summary = {
      bchnVersion: bin.version,
      lockingBytes: locking.length,
      committedRawBytes: rawCommitted.length,
      committedConnectMedianMs: +medConnectMs.toFixed(2),
      committedConnectRunsMs: connects.map((x) => +x.toFixed(2)),
      committedWallMedianMs: +medWallMs.toFixed(2),
      all15RawBytes: rawAll15.length,
      all15ConnectMs: bAll15.connectMs ? +bAll15.connectMs.toFixed(2) : null,
      all15WallMs: +wallAll15.toFixed(2),
      tamperRejected: `${rejCount}/${tampers.length}`,
    };
    fs.writeFileSync(new URL('./bchn-smoke.json', import.meta.url), JSON.stringify(summary, null, 2) + '\n');
    console.log('[6/6] ALL BCHN v29.1.0 REGTEST CHECKS PASSED:', JSON.stringify(summary));
  } finally {
    await node.stop();
  }
}

main().catch((e) => { console.error(e); process.exit(1); });
