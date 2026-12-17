import fs from 'node:fs';
import {buildProgram as buildM1} from '../whir-m1-d13-v2/onchain/tx.mjs';
import {buildProgram as buildVM} from '../minivm-v2/onchain/tx.mjs';
import {parseProgramDefs, compactProgram} from '../whir-m1-d13-v2/onchain/lib/compact.mjs';
import {rcPhaseTable, u64le} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';

// 1. Measure RC_PHASE_BLOB zero-run compression (exact bytes saved!)
const rct = rcPhaseTable();
const rcRaw = Buffer.concat(Array.from({length: 32}, (_, c) => Buffer.concat([u64le(rct[0][c]), u64le(rct[1][c]), u64le(rct[2][c])])));
// Compress runs of >= 6 zeros with `0 <n> NUM2BIN CAT`
function compressZeros(buf, minZ = 6) {
  const ops = [];
  let i = 0, first = true, lit = [];
  const flush = () => { if (!lit.length) return; ops.push(Uint8Array.from(lit)); if (!first) ops.push('CAT'); first = false; lit = []; };
  while (i < buf.length) {
    let z = 0; while (i + z < buf.length && buf[i + z] === 0) z++;
    if (z >= minZ) { flush(); ops.push(0, z, 'NUM2BIN'); if (!first) ops.push('CAT'); first = false; i += z; }
    else lit.push(buf[i++]);
  }
  flush();
  return asm(...ops);
}
const rcComp = compressZeros(rcRaw, 6);
console.log(`RC_PHASE_BLOB: raw=${rcRaw.length + 3} B -> zero-run=${rcComp.length} B (saves ${rcRaw.length + 3 - rcComp.length} B!)`);

// 2. Compare M1 vs MiniVM-v2 exact compacted function table & hot/cold compactor sensitivity!
const tree = JSON.parse(fs.readFileSync('/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/statements/private-spend/tree.json', 'utf8'));
const rootLanes = tree.root.map(BigInt);
const cfg = {foldPow: 27, queryPow: 28};

const m1Base = buildM1(rootLanes, cfg, {compact: true});
const m1Defs = parseProgramDefs(m1Base.codeBlob).defs;
const vmBase = buildVM(cfg, {compact: true});
const vmDefs = parseProgramDefs(vmBase.codeBlob).defs;

// Measure M1 with different compactor thresholds (hotMinBytes / hotMinTokens) and dropping unused/cold frozen IDs
console.log(`\nBaseline M1: blob1=${m1Base.codeBlob.length} B, defs=${m1Defs.length} (raw=${m1Base.rawCodeLen} B)`);
console.log(`Baseline VM: blob1=${vmBase.codeBlob.length} B, defs=${vmDefs.length} (raw=${vmBase.rawCodeLen} B)`);

// Check why M1 has 116 defs vs VM's 83 defs (33 extra outlined helpers!)
const m1RawDefs = parseProgramDefs(buildM1(rootLanes, cfg, {compact: false, maxCodeLen: 20000}).codeBlob).defs;
const vmRawDefs = parseProgramDefs(buildVM(cfg, {compact: false, maxCodeLen: 20000}).codeBlob).defs;
console.log(`Raw defs: M1=${m1RawDefs.length} (+${m1Defs.length - m1RawDefs.length} outlined helpers), VM=${vmRawDefs.length} (+${vmDefs.length - vmRawDefs.length} outlined helpers)`);

// Measure M1 blob1 if hotMinBytes/Tokens is tightened (fewer outlined helpers -> cleaner & faster!) vs loosened
for (const [hb, ht] of [[8, 3], [12, 5], [16, 6]]) {
  const m = buildM1(rootLanes, cfg, {compact: true, hotMinBytes: hb, hotMinTokens: ht});
  const d = parseProgramDefs(m.codeBlob).defs.length;
  console.log(`  M1 hot=(${hb}B, ${ht}tok): blob1=${m.codeBlob.length} B (delta ${m.codeBlob.length - m1Base.codeBlob.length}), defs=${d}`);
}
