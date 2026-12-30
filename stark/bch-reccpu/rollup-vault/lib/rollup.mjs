// Canonical Stage 4 BCH-2026 CashTokens Rollup Vault Library (v3.1)
// Shared across Milestone 1 (libauth VM + cashcheck + verify-genesis),
// Milestone 2 (VerifierMintGate + tx-ivc.mjs), and Milestone 3 (Rust guest + live BCHN v29.2.0).
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {
  assertSuccess,
  bigIntToVmNumber,
  binToHex,
  encodeDataPush,
  encodeTransaction,
  generateSigningSerializationBch,
  hash160,
  hash256,
  hashTransaction,
  hexToBin,
  instantiateSecp256k1,
  OpcodesBchSpec,
  SigningSerializationFlag,
} from '@bitauth/libauth';

export const MIN_VAULT_SATS = 2_000n;
export const MIN_DEPOSIT_SATS = 10_000n;
export const MIN_WITHDRAWAL_SATS = 1_000n;
export const FORCED_EXIT_BOND_SATS = 200_000n;
export const MIN_TICKET_SATS = 1_200n;
export const MIN_VERIFIER_SATS = 20_000n;
export const MAX_DA_BLOB_BYTES = 1_024;
export const NUM_ACCOUNTS = 8;

export const T_DEPOSIT_REFUND = 144;
export const T_FORCE_EXIT = 144;
export const T_FORCE_CANCEL = 288;
export const T_INACTIVITY_ESCAPE = 4320;
export const T_TICKET_STALE = 144;

export const sha256 = (b) => Uint8Array.from(createHash('sha256').update(b).digest());
export const reverseBytes = (b) => Uint8Array.from(b).reverse();
export const concat = (...parts) => Uint8Array.from(Buffer.concat(parts.map((p) => Buffer.from(p))));

export function u8(n) { return Uint8Array.of(Number(n) & 0xff); }
export function u32le(n) {
  const v = BigInt(n);
  const b = new Uint8Array(4);
  for (let i = 0; i < 4; i++) b[i] = Number((v >> BigInt(8 * i)) & 0xffn);
  return b;
}
export function u64le(n) {
  const v = BigInt(n);
  const b = new Uint8Array(8);
  for (let i = 0; i < 8; i++) b[i] = Number((v >> BigInt(8 * i)) & 0xffn);
  return b;
}
export function readU32le(b, off = 0) {
  return (b[off] | (b[off + 1] << 8) | (b[off + 2] << 16) | ((b[off + 3] << 24) >>> 0)) >>> 0;
}
export function readU64le(b, off = 0) {
  let v = 0n;
  for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(b[off + i]);
  return v;
}

export const p2pkhLock = (pkh20) => concat(Uint8Array.of(0x76, 0xa9, 0x14), pkh20, Uint8Array.of(0x88, 0xac));
export const p2sh32Lock = (hash32) => concat(Uint8Array.of(0xaa, 0x20), hash32, Uint8Array.of(0x87));
export const p2sh32Hash = (redeemScript) => hash256(redeemScript);
export const p2sh32FromRedeem = (redeemScript) => p2sh32Lock(p2sh32Hash(redeemScript));

// 104-byte VaultState codec (matches CashScript Speedrun struct VaultState byte-for-byte)
export function encodeVaultState({
  version = 1,
  mode = 0,
  batchId = 0,
  l2StateRoot = new Uint8Array(32),
  exitRoot = new Uint8Array(32),
  reserved = new Uint8Array(2),
  claimedMask = 0,
  claimedPad = new Uint8Array(31),
}) {
  const out = concat(
    u8(version),
    u8(mode),
    u32le(batchId),
    l2StateRoot,
    exitRoot,
    reserved,
    u8(claimedMask),
    claimedPad,
  );
  if (out.length !== 104) throw new Error(`VaultState length ${out.length} != 104`);
  return out;
}

export function decodeVaultState(b) {
  if (b.length !== 104) throw new Error(`VaultState length ${b.length} != 104`);
  return {
    version: b[0],
    mode: b[1],
    batchId: readU32le(b, 2),
    l2StateRoot: b.slice(6, 38),
    exitRoot: b.slice(38, 70),
    reserved: b.slice(70, 72),
    claimedMask: b[72],
    claimedPad: b.slice(73, 104),
  };
}

// 36-byte AccountLeaf codec (matches CashScript Speedrun struct AccountLeaf byte-for-byte)
export function encodeAccountLeaf({ acctId, exitEpoch = 0, l1ExitPkh = new Uint8Array(20), balance = 0n }) {
  const epochB = exitEpoch instanceof Uint8Array ? exitEpoch : u32le(exitEpoch);
  const out = concat(u32le(acctId), epochB, l1ExitPkh, u64le(balance));
  if (out.length !== 36) throw new Error(`AccountLeaf length ${out.length} != 36`);
  return out;
}

// Depth-2 paired-leaf SHA-256 exitRoot over 8 accounts
export function buildExitTree(accounts) {
  if (accounts.length !== NUM_ACCOUNTS) throw new Error(`expected ${NUM_ACCOUNTS} accounts`);
  const leavesRaw = accounts.map((a, i) => {
    if (a.acctId !== i) throw new Error(`account index mismatch ${a.acctId} != ${i}`);
    return encodeAccountLeaf(a);
  });
  const l0 = [0, 1, 2, 3].map((k) => sha256(concat(u8(0x00), leavesRaw[2 * k], leavesRaw[2 * k + 1])));
  const l1 = [0, 1].map((k) => sha256(concat(u8(0x01), l0[2 * k], l0[2 * k + 1])));
  const root = sha256(concat(u8(0x01), l1[0], l1[1]));
  return { leavesRaw, l0, l1, root };
}

export function getExitProof(tree, acctId) {
  const pairIdx = acctId >> 1;
  const peerId = acctId ^ 1;
  const s0 = tree.l0[pairIdx ^ 1];
  const s1 = tree.l1[(pairIdx >> 1) ^ 1];
  return {
    acct: tree.leavesRaw[acctId],
    peerAcct: tree.leavesRaw[peerId],
    s0,
    s1,
    root: tree.root,
  };
}

// Single-pass concatenated 32-byte ProofTicket digest
export function computeTicketDigest({
  vaultCatInternal,
  oldBatchId,
  oldL2StateRoot,
  newL2StateRoot,
  newExitRoot,
  daBlob,
  deposits = [],   // [{ acctId, refundPkh, amount }]
  forcedExits = [], // [{ acctId, destPkh, reqNonce, bond }]
  withdrawals = [], // [{ lock25, amount }]
}) {
  const daHash = sha256(daBlob);
  const depItems = concat(...deposits.map((d) => concat(u32le(d.acctId), d.refundPkh, u64le(d.amount))));
  const fexItems = concat(...forcedExits.map((f) => concat(u32le(f.acctId), f.destPkh, u32le(f.reqNonce), u64le(f.bond))));
  const wdrItems = concat(...withdrawals.map((w) => concat(w.lock25, u64le(w.amount))));
  const preimage = concat(
    Buffer.from('bch-rollup-v2', 'ascii'),
    vaultCatInternal,
    u32le(oldBatchId),
    oldL2StateRoot,
    newL2StateRoot,
    newExitRoot,
    daHash,
    u8(deposits.length),
    depItems,
    u8(forcedExits.length),
    fexItems,
    u8(withdrawals.length),
    wdrItems,
  );
  return { digest: sha256(preimage), daHash, preimage };
}

export function beaconLockBytes(oldBatchId, daHash) {
  return concat(hexToBin('6a2c424348524c503101'), u32le(oldBatchId), daHash);
}

// CashScript artifact instantiation (exact reverse constructor push order)
export function loadArtifact(dir, name) {
  return JSON.parse(fs.readFileSync(path.join(dir, `${name}.json`), 'utf8'));
}

export function artifactBaseBytecode(artifact) {
  const parts = [];
  for (const tok of artifact.bytecode.trim().split(/\s+/)) {
    if (!tok) continue;
    if (tok.startsWith('OP_')) {
      const op = OpcodesBchSpec[tok];
      if (op === undefined) throw new Error(`unknown opcode in artifact: ${tok}`);
      parts.push(Uint8Array.of(op));
    } else {
      parts.push(encodeDataPush(hexToBin(tok)));
    }
  }
  return concat(...parts);
}

export function buildRedeemScript(artifact, ctorArgs) {
  // cashc pushes constructor args in REVERSE declaration order before base bytecode
  const pushes = [...ctorArgs].reverse().map((arg) => encodeDataPush(arg));
  return concat(...pushes, artifactBaseBytecode(artifact));
}

export function buildUnlockingScript(fnArgs, selectorIndex, redeemScript) {
  // CashScript ABI function args pushed in REVERSE declaration order (so arg0 is closest to top), then selector, then redeemScript
  const items = [...fnArgs].reverse();
  if (selectorIndex !== null && selectorIndex !== undefined) {
    items.push(bigIntToVmNumber(BigInt(selectorIndex)));
  }
  items.push(redeemScript);
  return concat(...items.map((x) => encodeDataPush(x)));
}

export function compileSystemContracts({
  artifactDir,
  vaultArtifactDir = artifactDir,
  vaultCatUi,
  verifierCatUi,
}) {
  const vaultCatInternal = reverseBytes(vaultCatUi);
  const verifierCatInternal = reverseBytes(verifierCatUi);

  const depArt = loadArtifact(artifactDir, 'DepositInbox');
  const fexArt = loadArtifact(artifactDir, 'ForcedExitQueue');
  const tktArt = loadArtifact(artifactDir, 'ProofTicketGate');
  const vltArt = loadArtifact(vaultArtifactDir, 'RollupVault');

  // ProofTicketGate(vaultCat)
  const ticketGateRedeem = buildRedeemScript(tktArt, [vaultCatInternal]);
  const ticketGateHash = p2sh32Hash(ticketGateRedeem);
  const ticketGateLock = p2sh32Lock(ticketGateHash);

  // Suffixes: cashc reverse ctor pushes:
  // DepositInbox(vaultCat, verifierCat, l2AcctId, refundPkh) -> [refundPkh, l2AcctId, verifierCat, vaultCat, base]
  const depositSuffix = concat(
    encodeDataPush(verifierCatInternal),
    encodeDataPush(vaultCatInternal),
    artifactBaseBytecode(depArt),
  );
  // ForcedExitQueue(vaultCat, verifierCat, l2AcctId, destPkh, reqNonce) -> [reqNonce, destPkh, l2AcctId, verifierCat, vaultCat, base]
  const fexSuffix = concat(
    encodeDataPush(verifierCatInternal),
    encodeDataPush(vaultCatInternal),
    artifactBaseBytecode(fexArt),
  );

  // RollupVault(vaultCat, verifierCat, ticketGateHash, depositSuffix, fexSuffix)
  const vaultRedeem = buildRedeemScript(vltArt, [
    vaultCatInternal,
    verifierCatInternal,
    ticketGateHash,
    depositSuffix,
    fexSuffix,
  ]);
  const vaultLock = p2sh32FromRedeem(vaultRedeem);

  const depositInstance = (acctId, refundPkh) => {
    const redeem = buildRedeemScript(depArt, [vaultCatInternal, verifierCatInternal, u32le(acctId), refundPkh]);
    return { redeem, lock: p2sh32FromRedeem(redeem), hash: p2sh32Hash(redeem) };
  };
  const forcedExitInstance = (acctId, destPkh, reqNonce) => {
    const redeem = buildRedeemScript(fexArt, [vaultCatInternal, verifierCatInternal, u32le(acctId), destPkh, u32le(reqNonce)]);
    return { redeem, lock: p2sh32FromRedeem(redeem), hash: p2sh32Hash(redeem) };
  };

  return {
    vaultCatUi,
    verifierCatUi,
    vaultCatInternal,
    verifierCatInternal,
    artifacts: { depArt, fexArt, tktArt, vltArt },
    depositSuffix,
    fexSuffix,
    ticketGateRedeem,
    ticketGateHash,
    ticketGateLock,
    vaultRedeem,
    vaultLock,
    depositInstance,
    forcedExitInstance,
  };
}

let secpPromise = null;
export const getSecp = () => (secpPromise ??= instantiateSecp256k1());

export async function makeKeypair(seedByte) {
  const secp = await getSecp();
  const priv = new Uint8Array(32).fill(seedByte);
  const pub = assertSuccess(secp.derivePublicKeyCompressed(priv));
  const pkh = hash160(pub);
  const lock = p2pkhLock(pkh);
  return { priv, pub, pkh, lock };
}

export async function signSchnorrInput({ tx, sourceOutputs, inputIndex, coveredBytecode, priv }) {
  const secp = await getSecp();
  const hashType = SigningSerializationFlag.allOutputs | SigningSerializationFlag.forkId | SigningSerializationFlag.utxos;
  const preimage = generateSigningSerializationBch(
    { inputIndex, sourceOutputs, transaction: tx },
    { coveredBytecode, signingSerializationType: Uint8Array.of(hashType) },
  );
  const sighash = hash256(preimage);
  const sig64 = assertSuccess(secp.signMessageHashSchnorr(priv, sighash));
  return concat(sig64, Uint8Array.of(hashType));
}

export async function signP2PKHInput({ tx, sourceOutputs, inputIndex, keypair }) {
  const sig = await signSchnorrInput({
    tx,
    sourceOutputs,
    inputIndex,
    coveredBytecode: keypair.lock,
    priv: keypair.priv,
  });
  return concat(encodeDataPush(sig), encodeDataPush(keypair.pub));
}

export function encodeRecordedLine({ tx, sourceOutputs, tests }) {
  const rawHex = binToHex(encodeTransaction(tx));
  const coins = sourceOutputs.map((so) => ({
    satoshis: so.valueSatoshis.toString(),
    lock: binToHex(so.lockingBytecode),
    ...(so.token ? {
      token: {
        category: binToHex(so.token.category),
        amount: (so.token.amount ?? 0n).toString(),
        ...(so.token.nft ? {
          nft: {
            capability: so.token.nft.capability,
            commitment: binToHex(so.token.nft.commitment),
          },
        } : {}),
      },
    } : {}),
  }));
  return `${JSON.stringify({ tests, coins, transaction: rawHex })}\n`;
}

export { encodeTransaction, hashTransaction, bigIntToVmNumber, binToHex, hexToBin, hash256 };
