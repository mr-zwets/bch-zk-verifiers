// Stage 4 Rust Bridge Guest (`rust_rollup_bridge.elf`) Witness Encoder,
// Bit-Exact DM-GL16 Poseidon2 `p2L2Root`, Live-Pin ELF Compiler, and Emulator Wrapper.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {
  binToHex,
  buildExitTree,
  computeTicketDigest,
  concat,
  FORCED_EXIT_BOND_SATS,
  MIN_DEPOSIT_SATS,
  MIN_WITHDRAWAL_SATS,
  NUM_ACCOUNTS,
  p2pkhLock,
  readU32le,
  u32le,
  u64le,
} from './rollup.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
export const GUESTS_RS_DIR = path.resolve(__dirname, '../../guests-rs');
export const PROVER_DIR = path.resolve(__dirname, '../../prover');
export const PROVER_BIN = path.join(PROVER_DIR, 'target/release/bch-reccpu-prover');

// =========================================================================
// Bit-Exact Goldilocks DM-GL16 Poseidon2 (`compress16_u32` in `dm_gl16.rs`)
// =========================================================================
const P = 0xffffffff00000001n;
const DOMAIN_GUEST_P2 = 0x5032475500000000n;
const DOMAIN_P2_ACCT = 0x52424138; // "RBA8"

const RC_INIT = [
  [
    0xf7c109b60b59b537n, 0xcf563b71d3ee3071n, 0x94f1fd88b26268aen, 0x8e221715e495c582n,
    0x2b7974dd0b02d87bn, 0x2dcee8f15b84acf0n, 0xf85817774c694b0bn, 0x2b8e89cc43127cf7n,
    0xe69cd64fe58c1812n, 0xb0771f554cd33942n, 0x10979a85e11b007an, 0x1fb1ab93bc2d2e57n,
    0xdc7c6d2d52d3a064n, 0xae5434d5a62f79f6n, 0x969f3efbbbbf53dan, 0x2c7837f3622e54f5n,
  ],
  [
    0x4bd0eeb87a1e1c53n, 0x7eefa60e5818b560n, 0xe7cf0bdc4b6c709fn, 0xc34230a154abdd91n,
    0x42fe5cc0274bac01n, 0x0f28ae413fa71a4dn, 0x6dbabe622646cb06n, 0x9e818f6e162d3a79n,
    0x1cb6785a4c1ad7c0n, 0x477e452d7a36a63cn, 0x58cb29ec0f2e17a6n, 0xaeda42710a853d9an,
    0xb3fa00101b1cd77bn, 0x80177cf092264ecfn, 0x22ee1f7087caa6e3n, 0x42e20bc52bb493c7n,
  ],
  [
    0x75c60577886e3ed8n, 0x2fc81c5285c31bbcn, 0xb670d66590377cd1n, 0x4ac069aed0dfad1bn,
    0x6f000543fbdbdb63n, 0xd20e32df5e0af0bbn, 0x1de5ac910137ee9cn, 0x82a9003608f1fcc9n,
    0x37b3068ee138e8e7n, 0xefef4b417130a338n, 0xf8f0e9cf3bd86770n, 0xd80944e0ce22f2d7n,
    0x3b4d8440d3784b97n, 0x64f5b2ef22e32c9fn, 0xfe44623d0226ff2bn, 0x41437667a9a698a3n,
  ],
  [
    0x70d364493f0d90b7n, 0xbdad506e12e9624cn, 0xeda261c0006d10e0n, 0xdeec34c9e98d359an,
    0x343f613656ca6c2an, 0xfb62a5576dbc2055n, 0x864af01279efae37n, 0x95746544370924cbn,
    0xbea8b467633f1f68n, 0x800b515fde6fd4aan, 0xaa7bc94670dd74a9n, 0x23287ad0c311deacn,
    0xdb61913711a85b7en, 0x0980acd2f11a576dn, 0x37aca4ec5253b4cdn, 0x304773a275ee32c1n,
  ],
];

const RC_INT = [
  0xbd01fbeda9f4d7c8n, 0x723af21f4f5ccde5n, 0x2d12cb97a2e9d937n, 0xc96b282fc4fcd331n,
  0xa87c548d41f6c7b2n, 0xc33110d595b5b867n, 0x2016667de63bd5a9n, 0x163507d9222d28acn,
  0x4b5de72cf982a73bn, 0x13c0187e22426e45n, 0xedaa1fb053ccb50bn, 0xe67b793aea2fef7bn,
  0x35881639f256ed51n, 0xf4b5bed54f1596a7n, 0xe2d08b68ae907a65n, 0xa47c44ff8dda239fn,
  0x974e7c6b7dd5dbcan, 0x6251656316920ba9n, 0x3f150040623a9b75n, 0x072d4ff779313906n,
  0xdb69ea19a305eff1n, 0xeafe790f6e0d8f5cn, 0x85dd3ff737b9e3efn, 0x2445fe12bb713076n,
  0x30967065d6670678n, 0xcaddfead241dd955n,
];

const RC_FINAL = [
  [
    0xfbbb67a1f7720965n, 0x9125c9f2160ecee2n, 0xbffcc758eb6259bfn, 0x23d4c7a8e4ac3bcdn,
    0x8aa1806ac0426dd3n, 0xda5a120d22e3c55cn, 0x1f19221c5c570903n, 0xb7f1b275078a8580n,
    0x4a5575aa8d7d6333n, 0x80d0e89d76ddcd99n, 0xf23e4f23a6aee265n, 0x1aacf2a9124a83f7n,
    0x38d05d354d261cbcn, 0x224e936ff9d58d5bn, 0x2b1e358e4e31c32en, 0x688e2555bbc3af7dn,
  ],
  [
    0x29036d4b96dad348n, 0x73d544ee792c846fn, 0x5745457044bb654bn, 0x4be4acc2a9d87964n,
    0x1425bae6f938e749n, 0x43bd84442ad4c6e1n, 0x9e8e4a5440c11acdn, 0xd1afa6b2a7efdaabn,
    0x90e24abfc09cb25cn, 0xd89d409d4a06ba66n, 0x8f167f10936b538en, 0x5d96559694d83cbcn,
    0x6bb720ef74449c20n, 0xe450e355b8658905n, 0xd73af8b7e09fe686n, 0x4e463bb80cb84185n,
  ],
  [
    0xa06383f202303d73n, 0x3efda405aa671353n, 0x18bb7e5d73cf69a3n, 0x43d14038bbfb241en,
    0x7c7ad6c158b478d9n, 0x112fe3c76ae3e470n, 0x5f9c31253bb48a43n, 0x47b8f51d4f56fe9en,
    0xb9ca58bb9b72c6f8n, 0x86d9cda38fb884c2n, 0x7502c4a98b4c8c68n, 0x7eb000a78825f03cn,
    0x8beff0d9d89f1927n, 0x5d502f278f636e69n, 0xd7919a2d0a4598f5n, 0x0c3c5942eb4432c8n,
  ],
  [
    0xf892ed54cc626c89n, 0x4a0efa6a124164aen, 0x48d2d7c29cbbd971n, 0x850a0c3178a4c1fcn,
    0xcf0446d4ac6c1fd7n, 0xaa20980f4ce3a315n, 0x64421e5f88f1a7dcn, 0xda01e85f8c0f1940n,
    0xb3b4e25a0e92925en, 0xf4e2d481777dd0b5n, 0x8ae1f73643ca7f5dn, 0x3d215c7c84147bc0n,
    0xb4ab1cb91ccba9cen, 0x39075d74de43d2f9n, 0x71425baf5b3e6153n, 0x735e39fad2ece536n,
  ],
];

const fAdd = (a, b) => { const s = a + b; return s >= P ? s - P : s; };
const fSub = (a, b) => (a >= b ? a - b : a + P - b);
const fMul = (a, b) => (a * b) % P;
function sbox7(x) {
  const x2 = fMul(x, x);
  const x4 = fMul(x2, x2);
  const x3 = fMul(x2, x);
  return fMul(x4, x3);
}
function applyMe(st) {
  for (let g = 0; g < 4; g++) {
    const b = 4 * g;
    const x0 = st[b], x1 = st[b + 1], x2 = st[b + 2], x3 = st[b + 3];
    const t01 = fAdd(x0, x1);
    const t23 = fAdd(x2, x3);
    const t0123 = fAdd(t01, t23);
    const t01123 = fAdd(t0123, x1);
    const t01233 = fAdd(t0123, x3);
    st[b + 3] = fAdd(t01233, fAdd(x0, x0));
    st[b + 1] = fAdd(t01123, fAdd(x2, x2));
    st[b] = fAdd(t01123, t01);
    st[b + 2] = fAdd(t01233, t23);
  }
  const s = [0n, 0n, 0n, 0n];
  for (let g = 0; g < 4; g++) {
    for (let k = 0; k < 4; k++) s[k] = fAdd(s[k], st[4 * g + k]);
  }
  for (let g = 0; g < 4; g++) {
    for (let k = 0; k < 4; k++) st[4 * g + k] = fAdd(st[4 * g + k], s[k]);
  }
}
function applyMi(st) {
  let sum = st[0];
  for (let i = 1; i < 16; i++) sum = fAdd(sum, st[i]);
  st[0] = fSub(sum, fAdd(st[0], st[0]));
  st[1] = fAdd(st[1], sum);
  for (let i = 2; i < 16; i++) {
    st[i] = fAdd((st[i] << BigInt(i - 1)) % P, sum);
  }
}
function dmGl16Permute(st) {
  applyMe(st);
  for (let r = 0; r < 4; r++) {
    for (let i = 0; i < 16; i++) st[i] = sbox7(fAdd(st[i], RC_INIT[r][i]));
    applyMe(st);
  }
  for (let r = 0; r < 26; r++) {
    st[0] = sbox7(fAdd(st[0], RC_INT[r]));
    applyMi(st);
  }
  for (let r = 0; r < 4; r++) {
    for (let i = 0; i < 16; i++) st[i] = sbox7(fAdd(st[i], RC_FINAL[r][i]));
    applyMe(st);
  }
}

export function dmGl16Compress16U32(inp16) {
  const x = new Array(16);
  x[0] = fAdd(BigInt(inp16[0] >>> 0), DOMAIN_GUEST_P2);
  for (let i = 1; i < 16; i++) x[i] = BigInt(inp16[i] >>> 0);
  const y = x.slice();
  dmGl16Permute(y);
  const out = new Uint32Array(8);
  for (let k = 0; k < 4; k++) {
    const s = fAdd(y[k], x[k]);
    out[2 * k] = Number(s & 0xffffffffn) >>> 0;
    out[2 * k + 1] = Number((s >> 32n) & 0xffffffffn) >>> 0;
  }
  return out;
}

export function accountToWords8(acct) {
  const w = new Uint32Array(8);
  w[0] = acct.exitEpoch >>> 0;
  for (let i = 0; i < 5; i++) w[1 + i] = readU32le(acct.l1ExitPkh, 4 * i);
  const bal = BigInt(acct.balance);
  if (bal < 0n || bal > 0xffffffffn) throw new Error(`balance ${bal} exceeds u32`);
  w[6] = Number(bal & 0xffffffffn) >>> 0;
  w[7] = 0;
  return w;
}

export function p2L2Root(accounts) {
  if (accounts.length !== NUM_ACCOUNTS) throw new Error(`expected ${NUM_ACCOUNTS} accounts`);
  const buf = new Uint32Array(16);
  for (let i = 0; i < 8; i++) {
    const aw = accountToWords8(accounts[i]);
    for (let k = 0; k < 7; k++) buf[8 + k] = aw[k];
    buf[15] = DOMAIN_P2_ACCT;
    const out = dmGl16Compress16U32(buf);
    for (let k = 0; k < 8; k++) buf[k] = out[k];
  }
  const bytes = new Uint8Array(32);
  for (let k = 0; k < 8; k++) bytes.set(u32le(buf[k]), 4 * k);
  return bytes;
}

// =========================================================================
// Stage 4 Rollup Bridge State Transition + Witness Encoder
// =========================================================================
export function cloneAccounts(accounts) {
  return accounts.map((a) => ({
    acctId: a.acctId,
    exitEpoch: a.exitEpoch >>> 0,
    l1ExitPkh: Uint8Array.from(a.l1ExitPkh),
    balance: BigInt(a.balance),
  }));
}

export function applyBridgeBatch({
  vaultCatInternal,
  oldBatchId,
  accountsBefore,
  deposits = [],    // [{ acctId, refundPkh, amount }]
  forcedExits = [], // [{ acctId, destPkh, reqNonce, bond }]
  ops = [],         // [{ type:'transfer', from, to, amount, fee } | { type:'withdraw', from, amount, destPkh }]
  daBlob = new Uint8Array(0),
}) {
  const accounts = cloneAccounts(accountsBefore);
  const oldL2StateRoot = p2L2Root(accounts);

  // 2. Deposits
  for (const d of deposits) {
    if (d.acctId < 1 || d.acctId >= 8) throw new Error(`invalid deposit acctId ${d.acctId}`);
    if (BigInt(d.amount) < MIN_DEPOSIT_SATS) throw new Error(`deposit below min`);
    const a = accounts[d.acctId];
    a.balance += BigInt(d.amount);
    if (a.l1ExitPkh.every((b) => b === 0)) a.l1ExitPkh = Uint8Array.from(d.refundPkh);
  }

  // 3. Forced exits (TWO-CASE RULE — processed BEFORE L2 ops!)
  const withdrawals = [];
  for (const f of forcedExits) {
    if (BigInt(f.bond) < FORCED_EXIT_BOND_SATS) throw new Error(`forced-exit bond below min`);
    accounts[0].balance += BigInt(f.bond);
    if (f.acctId >= 1 && f.acctId < 8) {
      const a = accounts[f.acctId];
      const pkhMatch = a.l1ExitPkh.every((b, i) => b === f.destPkh[i]);
      if (a.exitEpoch === (f.reqNonce >>> 0) && pkhMatch && a.balance >= MIN_WITHDRAWAL_SATS) {
        withdrawals.push({ lock25: p2pkhLock(f.destPkh), amount: a.balance });
        a.balance = 0n;
        a.exitEpoch = (a.exitEpoch + 1) >>> 0;
      }
    }
  }

  // 4. Unified L2 ops
  for (const op of ops) {
    const aFrom = accounts[op.from];
    if (op.type === 'transfer') {
      const tot = BigInt(op.amount) + BigInt(op.fee);
      if (aFrom.balance < tot) throw new Error(`insufficient balance on acct ${op.from}`);
      aFrom.balance -= tot;
      accounts[op.to].balance += BigInt(op.amount);
      accounts[0].balance += BigInt(op.fee);
    } else if (op.type === 'withdraw') {
      if (BigInt(op.amount) < MIN_WITHDRAWAL_SATS) throw new Error(`withdrawal below min`);
      if (aFrom.balance < BigInt(op.amount)) throw new Error(`insufficient balance on acct ${op.from}`);
      aFrom.balance -= BigInt(op.amount);
      withdrawals.push({ lock25: p2pkhLock(op.destPkh), amount: BigInt(op.amount) });
    } else {
      throw new Error(`unknown op type ${op.type}`);
    }
  }

  const newL2StateRoot = p2L2Root(accounts);
  const exitTree = buildExitTree(accounts);
  const { digest: ticketDigest, daHash, preimage } = computeTicketDigest({
    vaultCatInternal,
    oldBatchId,
    oldL2StateRoot,
    newL2StateRoot,
    newExitRoot: exitTree.root,
    daBlob,
    deposits,
    forcedExits,
    withdrawals,
  });

  return {
    accountsAfter: accounts,
    oldL2StateRoot,
    newL2StateRoot,
    exitTree,
    newExitRoot: exitTree.root,
    daHash,
    withdrawals,
    ticketDigest,
    ticketPreimage: preimage,
  };
}

function bytesToPaddedU32Words(bytes) {
  const nWords = (bytes.length + 3) >> 2;
  const padded = new Uint8Array(nWords * 4);
  padded.set(bytes);
  const words = [];
  for (let i = 0; i < nWords; i++) words.push(readU32le(padded, 4 * i));
  return words;
}

/**
 * Encode the exact binary little-endian u32 witness for `rust_rollup_bridge.elf`.
 */
export function encodeBridgeWitness({
  oldBatchId,
  accountsBefore,
  deposits = [],
  forcedExits = [],
  ops = [],
  daBlob = new Uint8Array(0),
  // TX 2 CTX preimage fields:
  nOut,                  // 2 (SEQ) or 3 (PUB + bond refund)
  out0Val,               // bigint >= 20_000n
  verifierCatInternal,   // 32-byte internal category (same as tx.outputs[0].token.category)
  rVaultBytes,           // 61 B (PUB) or 105 B (SEQ) bare-P2S locking bytecode
  out1Val,               // bigint >= 1_200n
  out2Val = 0n,          // bigint (only used if nOut === 3)
  out2Lock25 = new Uint8Array(25), // 25-byte P2PKH (only used if nOut === 3)
}) {
  const words = [];
  const pushU32 = (x) => words.push(Number(x) >>> 0);
  const pushU64 = (x) => {
    const b = BigInt(x);
    pushU32(b & 0xffffffffn);
    pushU32((b >> 32n) & 0xffffffffn);
  };
  const pushBytesWords = (b) => {
    for (const w of bytesToPaddedU32Words(b)) words.push(w);
  };

  // Header [0..5]
  pushU32(oldBatchId);
  pushU32(deposits.length);
  pushU32(forcedExits.length);
  pushU32(ops.length);
  pushU32(daBlob.length);

  // 8 accounts [5..69]
  for (let i = 0; i < 8; i++) {
    for (const w of accountToWords8(accountsBefore[i])) words.push(w);
  }

  // Deposits (8 words each)
  for (const d of deposits) {
    pushU32(d.acctId);
    pushBytesWords(d.refundPkh);
    pushU64(d.amount);
  }

  // Forced exits (9 words each)
  for (const f of forcedExits) {
    pushU32(f.acctId);
    pushBytesWords(f.destPkh);
    pushU32(f.reqNonce);
    pushU64(f.bond);
  }

  // Unified L2 ops
  for (const op of ops) {
    if (op.type === 'transfer') {
      pushU32(op.from);
      pushU32(op.to);
      pushU32(op.amount);
      pushU32(op.fee);
    } else if (op.type === 'withdraw') {
      pushU32(op.from);
      pushU32(8);
      pushU32(op.amount);
      pushBytesWords(op.destPkh);
    } else {
      throw new Error(`unknown op type ${op.type}`);
    }
  }

  // daBlob words
  pushBytesWords(daBlob);

  // CTX preimage section
  pushU32(nOut);
  pushU64(out0Val);
  pushBytesWords(verifierCatInternal);
  pushU32(rVaultBytes.length);
  pushBytesWords(rVaultBytes);
  pushU64(out1Val);
  if (nOut === 3) {
    pushU64(out2Val);
    pushBytesWords(out2Lock25);
  }

  const out = new Uint8Array(words.length * 4);
  for (let i = 0; i < words.length; i++) out.set(u32le(words[i]), 4 * i);
  return { words, bytes: out };
}

/**
 * Compile `rust_rollup_bridge.elf` pinned to exact live deployment parameters (Step 3 of Acyclic Genesis DAG).
 */
export function compileBridgeElf({
  vaultCatInternal,
  ticketGateHash,
  sequencerExitPkh,
  outPath = path.join(GUESTS_RS_DIR, 'build/rust_rollup_bridge.elf'),
}) {
  const targetDir = path.join(GUESTS_RS_DIR, 'target/chunk_optz');
  const env = {
    ...process.env,
    BRIDGE_VAULT_CAT_HEX: binToHex(vaultCatInternal),
    BRIDGE_TICKET_GATE_HASH_HEX: binToHex(ticketGateHash),
    BRIDGE_SEQ_EXIT_PKH_HEX: binToHex(sequencerExitPkh),
    RUSTFLAGS:
      '-C target-feature=+relax -C relocation-model=static -C jump-tables=false -C link-arg=-Tlinker_chunk.ld -C link-arg=--gc-sections -C link-arg=--nmagic',
    CARGO_TARGET_DIR: targetDir,
  };
  execFileSync('cargo', ['build', '--release', '--bin', 'rust_rollup_bridge'], {
    cwd: GUESTS_RS_DIR,
    env,
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  const built = path.join(targetDir, 'riscv32im-unknown-none-elf/release/rust_rollup_bridge');
  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.copyFileSync(built, outPath);
  return outPath;
}

/**
 * Run `bch-reccpu-prover emu-ivc` on `rust_rollup_bridge` and parse JSON telemetry.
 */
export function runBridgeEmu({ elfPath, witnessBytes, ctxHex }) {
  const tmpFile = path.join(
    os.tmpdir(),
    `bridge-wit-${process.pid}-${Date.now()}-${Math.random().toString(16).slice(2)}.bin`,
  );
  fs.writeFileSync(tmpFile, witnessBytes);
  try {
    const stdout = execFileSync(
      PROVER_BIN,
      [
        'emu-ivc',
        '--program',
        'rust_rollup_bridge',
        '--elf',
        elfPath,
        '--witness',
        tmpFile,
        '--ctx',
        ctxHex,
      ],
      { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] },
    );
    return JSON.parse(stdout.trim());
  } finally {
    try { fs.unlinkSync(tmpFile); } catch {}
  }
}
