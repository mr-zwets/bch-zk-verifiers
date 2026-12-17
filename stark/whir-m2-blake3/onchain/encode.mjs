// Compiles the whir-m2-blake3 12-input BCH-2026 P2S verifier and writes:
//   - R.hex      (shared <= 201 B P2S locking bytecode)
//   - blob1.hex  (IN 1 CODE_CORE <= 10,000 B, loaded by all 12 inputs)
//   - blob2.hex  (IN 2 CODE_AIR  <= 10,000 B, loaded only by IN 2)
// Usage: node onchain/encode.mjs [--meta /tmp/m2-prod-00.json] [--out-dir onchain/out]
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {buildProgram} from './tx.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const arg = (flag, def) => {
  const i = args.indexOf(flag);
  return i >= 0 && i + 1 < args.length ? args[i + 1] : def;
};

const metaPath = arg('--meta', null);
const outDir = arg('--out-dir', path.join(__dirname, 'out'));
let rootWords = [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555, 0x66666666, 0x77777777, 0x88888888];
let cfg = {foldPow: [21, 27, 21], queryPow: [28, 28, 27]};

if (metaPath) {
  const meta = JSON.parse(fs.readFileSync(metaPath, 'utf8'));
  rootWords = meta.rootWords;
  cfg = {foldPow: meta.foldPow, queryPow: meta.queryPow};
}

const prog = buildProgram(rootWords, cfg);
fs.mkdirSync(outDir, {recursive: true});
fs.writeFileSync(path.join(outDir, 'R.hex'), Buffer.from(prog.locking).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob1.hex'), Buffer.from(prog.codeCoreBlob).toString('hex') + '\n');
fs.writeFileSync(path.join(outDir, 'blob2.hex'), Buffer.from(prog.codeAirBlob).toString('hex') + '\n');

console.log(`whir-m2-blake3 P2S verifier compiled (foldPow=${cfg.foldPow}, queryPow=${cfg.queryPow}):`);
console.log(`  R.hex     : ${prog.locking.length} B (limit 201 B) -> ${path.join(outDir, 'R.hex')}`);
console.log(`  blob1.hex : ${prog.codeCoreBlob.length} B (raw ${prog.rawCoreLen} B, limit 10,000 B) -> ${path.join(outDir, 'blob1.hex')}`);
console.log(`  blob2.hex : ${prog.codeAirBlob.length} B (limit 10,000 B) -> ${path.join(outDir, 'blob2.hex')}`);
console.log(`  h0        : ${Buffer.from(prog.h0).toString('hex')}`);
console.log(`  hAir      : ${Buffer.from(prog.hAir).toString('hex')}`);
