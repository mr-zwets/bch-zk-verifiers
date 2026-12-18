// Compiles the recursive-whir 12-input BCH-2026 P2S verifier (Gate 2a, 128.67-bit conservative Johnson) and writes:
//   - R.hex           (shared <= 201 B P2S locking bytecode — 70 B!)
//   - blob1.hex       (IN 1 CODE_CORE <= 10,000 B, loaded by all 12 inputs)
//   - blob_airK.hex   (shared Outer AIR kernel library)
//   - blob_a0.hex, blob_a1a.hex, blob_a1b.hex, blob_b0ab1.hex, blob_b0b.hex, blob_airIn.hex, blob_inpubA.hex
// Usage: node onchain/encode.mjs [--pow 8 | --dev | --prod] [--out-dir onchain/out]
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram} from './tx.mjs';
import {PROD_POW_CFG, DEV_POW_CFG} from './lib/js_ref.mjs';
import {INNER_PROD_CFG, INNER_DEV8_CFG} from './lib/rec_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const arg = (flag, def) => {
  const i = args.indexOf(flag);
  return i >= 0 && i + 1 < args.length ? args[i + 1] : def;
};

const outDir = arg('--out-dir', path.join(__dirname, 'out'));
const powArg = arg('--pow', null);
const isDev = args.includes('--dev') || powArg === '8';
const cfg = powArg !== null
  ? {foldPow: [Number(powArg), Number(powArg), Number(powArg)], queryPow: [Number(powArg), Number(powArg), Number(powArg)]}
  : (isDev ? DEV_POW_CFG : PROD_POW_CFG);
const innerCfg = isDev ? INNER_DEV8_CFG : INNER_PROD_CFG;

const prog = buildProgram(cfg, {innerCfg});
fs.mkdirSync(outDir, {recursive: true});
fs.writeFileSync(path.join(outDir, 'R.hex'), Buffer.from(prog.locking).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob1.hex'), Buffer.from(prog.codeCoreBlob).toString('hex') + '\n');
for (const [name, buf] of Object.entries(prog.blobs)) {
  fs.writeFileSync(path.join(outDir, `blob_${name}.hex`), Buffer.from(buf).toString('hex') + '\n');
}

console.log(`recursive-whir 12-input P2S verifier compiled (${isDev ? 'DEV' : 'PROD'}, out_pow=${cfg.foldPow}/${cfg.queryPow}, in_pow=${innerCfg.foldPow}/${innerCfg.queryPow}):`);
console.log(`  R.hex       : ${prog.locking.length} B (limit 201 B) -> ${path.join(outDir, 'R.hex')}`);
console.log(`  blob1.hex   : ${prog.codeCoreBlob.length} B (raw ${prog.rawCoreLen} B, limit 10,000 B) -> ${path.join(outDir, 'blob1.hex')}`);
console.log(`  h0          : ${Buffer.from(prog.h0).toString('hex')}`);
for (const [name, m] of Object.entries(prog.meta)) {
  console.log(`  blob_${name.padEnd(6)} : ${String(m.len).padStart(4)} B  sha256=${Buffer.from(m.hash).toString('hex')}`);
}
