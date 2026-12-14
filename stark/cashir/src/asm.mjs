// CashIR CashVM (BCH 2026) Assembler & Opcode Definitions
import {bigIntToVmNumber, encodeDataPush} from '@bitauth/libauth';

export const P = (1n << 64n) - (1n << 32n) + 1n;
export const P2 = 2n * P;
export const SL = 17;
export const SHL = 8 * SL; // 136 bits
export const B_SLOT = 1n << BigInt(SHL);
export const P_PACKED = P * (1n + B_SLOT + B_SLOT * B_SLOT);
export const BIAS_LANE = 54n * P * P;
export const BIAS_PACKED = BIAS_LANE * (1n + B_SLOT + B_SLOT * B_SLOT);
export const B0 = Uint8Array.of(0);

export const OP = {
  0: 0x00, FALSE: 0x00, PUSHDATA1: 0x4c, PUSHDATA2: 0x4d, '1NEGATE': 0x4f, 1: 0x51, TRUE: 0x51,
  NOP: 0x61, IF: 0x63, NOTIF: 0x64, BEGIN: 0x65, UNTIL: 0x66, ELSE: 0x67, ENDIF: 0x68, VERIFY: 0x69, RETURN: 0x6a,
  TOALTSTACK: 0x6b, FROMALTSTACK: 0x6c, '2DROP': 0x6d, '2DUP': 0x6e, '3DUP': 0x6f, '2OVER': 0x70, '2ROT': 0x71, '2SWAP': 0x72,
  IFDUP: 0x73, DEPTH: 0x74, DROP: 0x75, DUP: 0x76, NIP: 0x77, OVER: 0x78, PICK: 0x79, ROLL: 0x7a, ROT: 0x7b, SWAP: 0x7c, TUCK: 0x7d,
  CAT: 0x7e, SPLIT: 0x7f, NUM2BIN: 0x80, BIN2NUM: 0x81, SIZE: 0x82, INVERT: 0x83, AND: 0x84, OR: 0x85, XOR: 0x86,
  EQUAL: 0x87, EQUALVERIFY: 0x88, DEFINE: 0x89, INVOKE: 0x8a, '1ADD': 0x8b, '1SUB': 0x8c, LSHIFTNUM: 0x8d, RSHIFTNUM: 0x8e,
  NEGATE: 0x8f, ABS: 0x90, NOT: 0x91, '0NOTEQUAL': 0x92, ADD: 0x93, SUB: 0x94, MUL: 0x95, DIV: 0x96, MOD: 0x97,
  LSHIFTBIN: 0x98, RSHIFTBIN: 0x99, BOOLAND: 0x9a, BOOLOR: 0x9b, NUMEQUAL: 0x9c, NUMEQUALVERIFY: 0x9d, NUMNOTEQUAL: 0x9e,
  LESSTHAN: 0x9f, GREATERTHAN: 0xa0, LESSTHANOREQUAL: 0xa1, GREATERTHANOREQUAL: 0xa2, MIN: 0xa3, MAX: 0xa4, WITHIN: 0xa5,
  REVERSEBYTES: 0xbc, RIPEMD160: 0xa6, SHA1: 0xa7, SHA256: 0xa8, HASH160: 0xa9, HASH256: 0xaa,
  INPUTINDEX: 0xc0, ACTIVEBYTECODE: 0xc1, TXVERSION: 0xc2, TXINPUTCOUNT: 0xc3, TXOUTPUTCOUNT: 0xc4, TXLOCKTIME: 0xc5,
  UTXOVALUE: 0xc6, UTXOBYTECODE: 0xc7, OUTPOINTTXHASH: 0xc8, OUTPOINTINDEX: 0xc9, INPUTBYTECODE: 0xca,
  INPUTSEQUENCENUMBER: 0xcb, OUTPUTVALUE: 0xcc, OUTPUTBYTECODE: 0xcd, UTXOTOKENCATEGORY: 0xce, UTXOTOKENCOMMITMENT: 0xcf,
  UTXOTOKENAMOUNT: 0xd0, OUTPUTTOKENCATEGORY: 0xd1, OUTPUTTOKENCOMMITMENT: 0xd2, OUTPUTTOKENAMOUNT: 0xd3,
};

export const numBytes = (n) => bigIntToVmNumber(BigInt(n));
export const pushNum = (n) => [...encodeDataPush(numBytes(n))];
export const pushData = (b) => [...encodeDataPush(Uint8Array.from(b))];
export const pushPrefix = (len) => {
  const full = encodeDataPush(new Uint8Array(len));
  return Uint8Array.from(full.subarray(0, full.length - len));
};
export const pushes = (items) => Uint8Array.from(items.flatMap((b) => [...encodeDataPush(Uint8Array.from(b))]));

export function asm(...parts) {
  const out = [];
  const add = (p) => {
    if (Array.isArray(p)) { p.forEach(add); return; }
    if (p instanceof Uint8Array) { out.push(...pushData(p)); return; }
    if (typeof p === 'bigint' || typeof p === 'number') { out.push(...pushNum(p)); return; }
    if (typeof p === 'string') {
      const c = OP[p.replace(/^OP_/, '')];
      if (c === undefined) throw new Error('unknown opcode ' + p);
      out.push(c);
      return;
    }
    if (p && p.raw) { out.push(...p.raw); return; }
    throw new Error('bad asm part ' + String(p));
  };
  parts.forEach(add);
  return Uint8Array.from(out);
}

/**
 * Find exact Goldilocks rotation shift: x === ±2^s (mod P) with s in [0, 95].
 * Also returns positive shift `posShift = neg ? s + 96 : s` since 2^96 ≡ -1 (mod P)!
 */
export function goldilocksRotShift(x) {
  const target = ((BigInt(x) % P) + P) % P;
  for (let s = 0; s < 96; s++) {
    const p2 = (1n << BigInt(s)) % P;
    if (p2 === target) return {s, neg: false, posShift: s};
    if ((P - p2) % P === target) return {s, neg: true, posShift: s + 96};
  }
  return null;
}

export const hex = (b) => Buffer.from(b).toString('hex');
export const fromHex = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
