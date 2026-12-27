// M1 CTX introspection script (identical to spec/FORMAT.md "CTX serialization").
import {createHash} from 'node:crypto';
import {asm} from './asm.mjs';

const B0 = Uint8Array.of(0);

// Script: [] -> [CTXB] (32 bytes: 4 u64-LE lanes, each < 2^56, matching transcript observation of CTX[0..4])
export function ctxCode() {
  return asm(
    'TXOUTPUTCOUNT', 'DUP', 4, 'NUM2BIN', 'SWAP', 0,
    'BEGIN',
    'DUP', 'OUTPUTVALUE', 8, 'NUM2BIN',
    'OVER', 'OUTPUTTOKENCATEGORY', 'SIZE', 1, 'NUM2BIN', 'SWAP', 'CAT', 'CAT',
    'OVER', 'OUTPUTTOKENCOMMITMENT', 'SIZE', 2, 'NUM2BIN', 'SWAP', 'CAT', 'CAT',
    'OVER', 'OUTPUTTOKENAMOUNT', 8, 'NUM2BIN', 'CAT',
    'OVER', 'OUTPUTBYTECODE', 'SIZE', 4, 'NUM2BIN', 'SWAP', 'CAT', 'CAT',
    3, 'ROLL', 'SWAP', 'CAT', 'ROT', 'ROT', '1ADD',
    '2DUP', 'NUMEQUAL', 'UNTIL',
    'DROP', 'DROP', 'SHA256',
    7, 'SPLIT', 7, 'SPLIT', 7, 'SPLIT', 7, 'SPLIT', 'DROP',
    B0, 'CAT', 'SWAP', B0, 'CAT', 'SWAP', 'CAT', 'SWAP', B0, 'CAT', 'SWAP', 'CAT', 'SWAP', B0, 'CAT', 'SWAP', 'CAT',
  );
}

const u = (n, len) => {
  const b = Buffer.alloc(len);
  let v = BigInt(n);
  for (let i = 0; i < len; i++) { b[i] = Number(v & 0xffn); v >>= 8n; }
  return b;
};

export function categoryBytes(token) {
  if (!token) return Buffer.alloc(0);
  const cat = Buffer.from(token.category).reverse();
  const cap = token.nft?.capability === 'mutable' ? [1] : token.nft?.capability === 'minting' ? [2] : [];
  return Buffer.concat([cat, Buffer.from(cap)]);
}

export function serializeOutputs(outputs) {
  const parts = [u(outputs.length, 4)];
  for (const o of outputs) {
    const cat = categoryBytes(o.token);
    const com = Buffer.from(o.token?.nft?.commitment ?? []);
    const lb = Buffer.from(o.lockingBytecode);
    parts.push(u(o.valueSatoshis, 8), u(cat.length, 1), cat, u(com.length, 2), com, u(o.token?.amount ?? 0n, 8), u(lb.length, 4), lb);
  }
  return Buffer.concat(parts);
}

export function ctxOf(outputs) {
  const h = createHash('sha256').update(serializeOutputs(outputs)).digest();
  const lanes = [0, 1, 2, 3].map((k) => {
    let v = 0n;
    for (let i = 6; i >= 0; i--) v = (v << 8n) | BigInt(h[7 * k + i]);
    return v;
  });
  const bytes = Buffer.concat([0, 1, 2, 3].map((k) => Buffer.concat([h.subarray(7 * k, 7 * k + 7), B0])));
  return {hash: h, hex: h.toString('hex'), lanes, bytes};
}
