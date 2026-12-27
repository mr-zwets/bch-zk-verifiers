// Compiles the 1-Hop L0a (RV32IM) -> L1_PLONK 11-input <= 96 KB BCH-2026 bare-P2S verifier
// (`128.21 b` conservative [BCIKS20] Johnson) with on-chain `PROG_HASH_GL16` pinning in `R` and writes:
//   - R.hex         (shared 120 B <= 201 B bare-P2S locking bytecode pinning PROG_HASH_GL16 + h0!)
//   - blob1.hex     (IN 1 universal CODE_CORE <= 10,000 B, shared across ALL RV32IM ELFs)
//   - blob_gkr4.hex (IN 2 Gate 0a GKR4 logLeaves=15 library)
//   - blob_air.hex  (IN 3 L1_PLONK 160-constraint AIR + 4-frac LogUp leaf library)
//   - manifest.json (sizes, SHA-256 digests, pinned PROG_HASH_GL16, immutable RT_PRE, PoW config)
//
// Usage: node bch-zk-verifiers/stark/bch-reccpu/onchain/encode.mjs [--stage 3a|3b|3b-p2] [--program <name>] [--prog-hash <80hex>] [--prod | --dev8] [--out-dir <dir>]
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {
  buildProgram, N_INPUTS, INPUT_LABELS,
  PROG_HASH_ROLLUP_HEX, PROG_HASH_FIB_HEX,
  PROG_HASH_3B_HEX, RT_PRE_3B_PROD_HEX, RT_PRE_3B_DEV8_HEX,
  PROG_HASH_3B_P2_HEX, RT_PRE_3B_P2_PROD_HEX, RT_PRE_3B_P2_DEV8_HEX,
} from './tx.mjs';
import {PLONK_PROD_CFG, PLONK_DEV8_CFG, domainHeaderPlonk} from './lib/l1_plonk_air_cashvm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const arg = (flag, def) => {
  const i = args.indexOf(flag);
  return i >= 0 && i + 1 < args.length ? args[i + 1] : def;
};

const outDir = path.resolve(arg('--out-dir', path.join(__dirname, 'out')));
const isDev8 = args.includes('--dev8') || args.includes('--dev') || args.includes('--fast');
const cfg = isDev8 ? PLONK_DEV8_CFG : PLONK_PROD_CFG;
const stage = arg('--stage', '3a');
if (stage !== '3a' && stage !== '3b' && stage !== '3b-p2') {
  throw new Error(`--stage must be 3a, 3b, or 3b-p2 (got ${stage})`);
}
const known = stage === '3b-p2'
  ? PROG_HASH_3B_P2_HEX
  : (stage === '3b' ? PROG_HASH_3B_HEX : {rollup: PROG_HASH_ROLLUP_HEX, fib: PROG_HASH_FIB_HEX});
const defaultProg = stage === '3b-p2' ? 'rust_rollup_pq_signed' : (stage === '3b' ? 'sha256' : 'rollup');
const programName = arg('--program', defaultProg);
const progHashHex = arg('--prog-hash', known[programName]);
if (!progHashHex) throw new Error(`unknown Stage ${stage} program "${programName}" (${Object.keys(known).join(', ')}); or pass --prog-hash`);

const rtPreOverride = stage === '3b-p2'
  ? {rtPre: isDev8 ? RT_PRE_3B_P2_DEV8_HEX : RT_PRE_3B_P2_PROD_HEX}
  : (stage === '3b' ? {rtPre: isDev8 ? RT_PRE_3B_DEV8_HEX : RT_PRE_3B_PROD_HEX} : {});
const prog = buildProgram(cfg, {
  progHash: progHashHex,
  ...rtPreOverride,
});
fs.mkdirSync(outDir, {recursive: true});

const hex = (b) => Buffer.from(b).toString('hex');
fs.writeFileSync(path.join(outDir, 'R.hex'), hex(prog.locking) + '\n');
fs.writeFileSync(path.join(outDir, 'blob1.hex'), hex(prog.codeCoreBlob) + '\n');
fs.writeFileSync(path.join(outDir, 'blob_gkr4.hex'), hex(prog.blobs.gkr4) + '\n');
fs.writeFileSync(path.join(outDir, 'blob_air.hex'), hex(prog.blobs.air) + '\n');

const manifest = {
  stage,
  profile: isDev8 ? 'dev8' : 'prod',
  program: args.includes('--prog-hash') ? 'custom' : programName,
  progHashHex: prog.progHashHex,
  securityBitsConservativeJohnson: isDev8 ? null : 128.21,
  nInputs: N_INPUTS,
  inputLabels: INPUT_LABELS,
  powCfg: cfg,
  domainHeaderHex: hex(domainHeaderPlonk(cfg)),
  rtPreHex: prog.rtPreHex,
  locking: {
    file: 'R.hex',
    bytes: prog.locking.length,
    limitBytes: 201,
    pinsProgHashGl16: true,
  },
  codeCore: {
    file: 'blob1.hex',
    universalAcrossElfs: true,
    bytes: prog.codeCoreBlob.length,
    rawBytes: prog.rawCoreLen,
    savedBytes: prog.compactStats?.savedBytes ?? 0,
    outlinesAdded: prog.compactStats?.outlinesAdded ?? 0,
    sha256: hex(prog.h0),
  },
  blobs: {
    gkr4: {
      file: 'blob_gkr4.hex',
      bytes: prog.meta.gkr4.len,
      rawBytes: prog.meta.gkr4.rawBytes,
      sha256: hex(prog.meta.gkr4.hash),
    },
    air: {
      file: 'blob_air.hex',
      bytes: prog.meta.air.len,
      rawBytes: prog.meta.air.rawBytes,
      sha256: hex(prog.meta.air.hash),
    },
  },
};
fs.writeFileSync(path.join(outDir, 'manifest.json'), JSON.stringify(manifest, null, 2) + '\n');

console.log(`L1_PLONK ${N_INPUTS}-input bare-P2S verifier compiled (${isDev8 ? 'DEV8 pow=8' : 'PROD 128.21b conservative [BCIKS20] Johnson'}, program=${manifest.program}, foldPow=${JSON.stringify(cfg.foldPow)}, queryPow=${JSON.stringify(cfg.queryPow)}):`);
console.log(`  R.hex         : ${String(prog.locking.length).padStart(4)} B (limit 201 B, pins PROG_HASH_GL16) -> ${path.join(outDir, 'R.hex')}`);
console.log(`  PROG_HASH_GL16: ${prog.progHashHex}`);
console.log(`  blob1.hex     : ${String(prog.codeCoreBlob.length).padStart(4)} B (raw ${prog.rawCoreLen} B, saved ${prog.compactStats?.savedBytes ?? 0} B, UNIVERSAL) sha256=${hex(prog.h0)}`);
console.log(`  blob_gkr4.hex : ${String(prog.meta.gkr4.len).padStart(4)} B (raw ${prog.meta.gkr4.rawBytes} B) sha256=${hex(prog.meta.gkr4.hash)}`);
console.log(`  blob_air.hex  : ${String(prog.meta.air.len).padStart(4)} B (raw ${prog.meta.air.rawBytes} B) sha256=${hex(prog.meta.air.hash)}`);
console.log(`  RT_PRE        : ${prog.rtPreHex}`);
console.log(`  manifest.json : ${path.join(outDir, 'manifest.json')}`);
