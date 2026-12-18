// Compiles the Stage 3 (`REC3-RV32IM-v1`) 3-Tx Chained TCAT BCH-2026 P2S Verifier (128.63-bit conservative Johnson) and writes:
//   - R_tx1.hex, R_tx2.hex, R_tx3.hex       (bare-P2S locking bytecodes, 70 B each <= 201 B limit, ZERO hash cycle!)
//   - code_core_tx1.hex, code_core_tx2.hex, code_core_tx3.hex (per-tx CODE_CORE blobs <= 10,000 B)
//   - blob_*.hex                            (all 14 SHA-256-pinned outer AIR, RV32IM AIR/Leaf, and INPUB blobs)
//
// Usage: node onchain/encode.mjs [--prod | --dev | --pow 8] [--tcat <64-hex>] [--out-dir onchain/out]
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram, DEFAULT_TCAT} from './tx.mjs';
import {PROD_POW_CFG, DEV_POW_CFG} from './lib/js_ref.mjs';
import {INNER_PROD_CFG, INNER_DEV_CFG} from './lib/outer_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const arg = (flag, def) => {
  const i = args.indexOf(flag);
  return i >= 0 && i + 1 < args.length ? args[i + 1] : def;
};

const outDir = arg('--out-dir', path.join(__dirname, 'out'));
const powArg = arg('--pow', null);
const tcatHex = arg('--tcat', null);
const tcat = tcatHex ? Uint8Array.from(Buffer.from(tcatHex, 'hex')) : DEFAULT_TCAT;
if (tcat.length !== 32) throw new Error(`--tcat must be 32 bytes (64 hex chars), got ${tcat.length} bytes`);

const isDev = args.includes('--dev') || powArg === '8';
const cfg = powArg !== null
  ? {foldPow: [Number(powArg), Number(powArg), Number(powArg)], queryPow: [Number(powArg), Number(powArg), Number(powArg)]}
  : (isDev ? DEV_POW_CFG : PROD_POW_CFG);
const innerCfg = isDev ? INNER_DEV_CFG : INNER_PROD_CFG;

const prog = buildProgram(cfg, {tcat, innerCfg});
fs.mkdirSync(outDir, {recursive: true});

for (const k of ['tx1', 'tx2', 'tx3']) {
  fs.writeFileSync(path.join(outDir, `R_${k}.hex`), Buffer.from(prog[k].locking).toString('hex') + '\n');
  fs.writeFileSync(path.join(outDir, `code_core_${k}.hex`), Buffer.from(prog[k].codeCoreBlob).toString('hex') + '\n');
}
for (const [name, buf] of Object.entries(prog.blobs)) {
  fs.writeFileSync(path.join(outDir, `blob_${name}.hex`), Buffer.from(buf).toString('hex') + '\n');
}

console.log(`REC3-RV32IM-v1 3-Tx TCAT BCH-2026 P2S verifier compiled (${isDev ? 'DEV' : 'PROD'}, out_pow=${cfg.foldPow}/${cfg.queryPow}, in_pow=${innerCfg.foldPow}/${innerCfg.queryPow}):`);
console.log(`  TCAT (VM order) : ${Buffer.from(tcat).toString('hex')}`);
for (const k of ['tx1', 'tx2', 'tx3']) {
  console.log(`  R_${k}.hex       : ${String(prog[k].locking.length).padStart(3)} B (limit 201 B)  h0=${Buffer.from(prog[k].h0).toString('hex')}`);
  console.log(`  code_core_${k}   : ${String(prog[k].codeCoreBlob.length).padStart(4)} B (limit 10,000 B, ${prog[k].nInputs} inputs)`);
}
for (const [name, m] of Object.entries(prog.meta)) {
  console.log(`  blob_${name.padEnd(8)} : ${String(m.len).padStart(4)} B  sha256=${Buffer.from(m.hash).toString('hex')}`);
}
