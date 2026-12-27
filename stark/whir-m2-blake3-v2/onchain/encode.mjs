// Compiles the whir-m2-blake3-v2 8-input BCH-2026 P2S verifier and writes:
//   - R.hex      (shared <= 201 B P2S locking bytecode)
//   - blob1.hex  (IN 1 CODE_CORE <= 10,000 B, loaded by all 8 inputs)
//   - blob2.hex  (IN 2 CODE_AIR  <= 10,000 B, loaded only by IN 2)
//   - blob3.hex  (IN 3 CODE_GKR4 <= 10,000 B, loaded only by IN 3)
//   - blob4.hex  (IN 6 CODE_FIN  <= 10,000 B, loaded only by IN 6 & IN 7)
// Usage: node onchain/encode.mjs [--root-hex <64-hex>] [--out-dir onchain/out]
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram} from './tx.mjs';
import {readU32le} from './lib/js_ref_v2.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const arg = (flag, def) => {
  const i = args.indexOf(flag);
  return i >= 0 && i + 1 < args.length ? args[i + 1] : def;
};

const outDir = arg('--out-dir', path.join(__dirname, 'out'));
const rootHex = arg('--root-hex', '3506842422d8f37ea2229970a8405194231682516366b5a7cd42fa87a6ff29ab');
const rootBuf = Buffer.from(rootHex, 'hex');
if (rootBuf.length !== 32) throw new Error('--root-hex must be 32 bytes (64 hex chars)');
const rootWords = Array.from({length: 8}, (_, i) => readU32le(rootBuf, i * 4));
const cfg = {foldPow: [26, 26], queryPow: [28, 27]};

const prog = buildProgram(rootWords, cfg);
fs.mkdirSync(outDir, {recursive: true});
fs.writeFileSync(path.join(outDir, 'R.hex'), Buffer.from(prog.locking).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob1.hex'), Buffer.from(prog.codeCoreBlob).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob2.hex'), Buffer.from(prog.codeAirBlob).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob3.hex'), Buffer.from(prog.codeGkrBlob).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob4.hex'), Buffer.from(prog.codeFinBlob).toString('hex') + '\n');

console.log(`whir-m2-blake3-v2 P2S verifier compiled (B2 prod: foldPow=${cfg.foldPow}, queryPow=${cfg.queryPow}):`);
console.log(`  R.hex     : ${prog.locking.length} B (limit 201 B) -> ${path.join(outDir, 'R.hex')}`);
console.log(`  blob1.hex : ${prog.codeCoreBlob.length} B (raw ${prog.rawCoreLen} B, limit 10,000 B) -> ${path.join(outDir, 'blob1.hex')}`);
console.log(`  blob2.hex : ${prog.codeAirBlob.length} B (limit 10,000 B) -> ${path.join(outDir, 'blob2.hex')}`);
console.log(`  blob3.hex : ${prog.codeGkrBlob.length} B (limit 10,000 B) -> ${path.join(outDir, 'blob3.hex')}`);
console.log(`  blob4.hex : ${prog.codeFinBlob.length} B (limit 10,000 B) -> ${path.join(outDir, 'blob4.hex')}`);
console.log(`  h0        : ${Buffer.from(prog.h0).toString('hex')}`);
console.log(`  hAir      : ${Buffer.from(prog.hAir).toString('hex')}`);
console.log(`  hGkr      : ${Buffer.from(prog.hGkr).toString('hex')}`);
console.log(`  hFin      : ${Buffer.from(prog.hFin).toString('hex')}`);
