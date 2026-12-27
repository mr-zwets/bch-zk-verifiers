// Gate 0b Verification & Benchmark Harness for M2-BLAKE3-v2 `blob_air`!
//   1. Fetches exact Rust reference vector from `whir-m2-blake3-v2-prover gate0b-vec`
//   2. Compiles `blob_air` with `bch-reccpu/onchain/lib/compact_v2.mjs` (both 'density' & 'size' modes)
//   3. Evaluates on `bchStdPatched` (stock BCHN 29.1.0+ OP_DEFINE billing) & `bchStd`
//   4. Verifies BIT-EXACT parity of BOTH `air_v` (24B) and `leaf_v` (24B) vs Rust
//   5. Asserts Gate 0b targets: `blob_air <= 5,800 B` and `opCost <= 6,200,000`!
import {execFileSync} from 'node:child_process';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {asm, fromHex, hex} from './lib/asm.mjs';
import {evaluate, VMS, hasPatchedLibauth} from './lib/vm.mjs';
import {GID, AID, buildTier0GlobalDefs, buildAirV2RawBlob} from './lib/air_v2.mjs';
import {
  compactProgramV2, GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
} from '../../bch-reccpu/onchain/lib/compact_v2.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/whir-m2-blake3-v2-prover');

const vecJson = execFileSync(PROVER_BIN, ['gate0b-vec'], {encoding: 'utf8'});
const vec = JSON.parse(vecJson);

const tier0 = buildTier0GlobalDefs();
const rawAir = buildAirV2RawBlob(vec.rootWords);

const runTest = (label, airBlob) => {
  const unlocking = asm(
    fromHex(vec.rZcHex),
    fromHex(vec.colHex),
    fromHex(vec.nfHex),
    fromHex(vec.alphaAirHex),
    fromHex(vec.gammaHex),
    fromHex(vec.betaHex),
    fromHex(vec.rGroupHex),
    fromHex(vec.lambdaLuHex),
  );
  const expected = Uint8Array.from([...fromHex(vec.airVHex), ...fromHex(vec.leafVHex)]);
  const locking = asm(
    {raw: tier0},
    airBlob, 98, 'DEFINE', 98, 'INVOKE',
    'CAT', expected, 'EQUALVERIFY', 1,
  );
  const vmName = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
  const r = evaluate(vmName, locking, unlocking);
  const rStd = evaluate(hasPatchedLibauth ? 'bchStdPatched' : 'bchStd', locking, unlocking);
  console.log(
    `[${label}] blob_air=${airBlob.length} B | parity=${r.accepted} | opCost=${r.opCost.toLocaleString()} | instr=${r.instr.toLocaleString()} | hashIters=${r.iters} | err=${r.error ?? 'none'} | stdErr=${rStd.error ?? 'none'}`,
  );
  if (!r.accepted) {
    console.error('  stackTop:', r.stackTop);
    process.exit(1);
  }
  return r;
};

console.log(`Rust Gate 0b vector: airV=${vec.airVHex}, leafV=${vec.leafVHex}`);
console.log(`Tier-0 global defs: ${tier0.length} B`);

const rRaw = runTest('RAW', rawAir);

const cDensity = compactProgramV2(rawAir, {
  globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
  localOneBytePool: LOCAL_ONE_BYTE_POOL,
  pinnedIds: new Set([AID.AIR_LEAF_MAIN]),
  frozenOrigIds: new Set([
    AID.SUB_PK, AID.SUB_RAW, AID.ADD_PK, AID.ONE_M_PK, AID.FINISH_N, AID.FINISH_D,
    AID.RECON_A, AID.RECON_B, AID.COMBINE4_PK, AID.ENC4_PK, AID.ENC5_PK,
  ]),
  mode: 'density',
  minSave: 4,
});
const rDens = runTest('COMPACT_V2_DENSITY', cDensity.bytecode);

const cSize = compactProgramV2(rawAir, {
  globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
  localOneBytePool: LOCAL_ONE_BYTE_POOL,
  pinnedIds: new Set([AID.AIR_LEAF_MAIN]),
  frozenOrigIds: new Set([
    AID.SUB_PK, AID.SUB_RAW, AID.ADD_PK, AID.ONE_M_PK, AID.FINISH_N, AID.FINISH_D,
    AID.RECON_A, AID.RECON_B, AID.COMBINE4_PK, AID.ENC4_PK, AID.ENC5_PK,
  ]),
  mode: 'size',
  minSave: 4,
});
const rSize = runTest('COMPACT_V2_SIZE', cSize.bytecode);

console.log(`Density outlines=${cDensity.outlines.length}, 1B-local=${JSON.stringify(cDensity.oneByteAssigned.map((x) => `${x.id}(calls=${x.staticCalls})`))}`);
console.log(`Size    outlines=${cSize.outlines.length}, 1B-local=${JSON.stringify(cSize.oneByteAssigned.map((x) => `${x.id}(calls=${x.staticCalls})`))}`);

if (cDensity.bytecode.length > 5800 || rDens.opCost > 6_200_000) {
  console.error(`Gate 0b target check: blob=${cDensity.bytecode.length} (<=5800), opCost=${rDens.opCost} (<=6.2M)`);
  process.exit(1);
}
console.log('Gate 0b PASSED: bit-exact Rust parity + size <= 5,800 B + opCost <= 6.2M!');
