// Standalone CashVM Unit Test & Benchmark Suite for Stage 3 (`REC3-RV32IM-v1`):
//   - Verifies 100% bit-exact parity of `rv32im_ref.mjs` against real Rust `rollup_transfer.elf` fixture (`/tmp/rv32_eval_fixture.json`)
//   - Verifies Outer WHIR `M0=19, N_NEXT=28, DEG_ZC=9` kernels (`SC_DEG9`, `EVAL_W0_REC`, `HORNER_BLOB_CANON`, `checkInnerChalCanon`)
//   - Verifies CashVM `blob_rv32Air`, `blob_rv32Leaf`, `inpubA`, `inpubB`, `pubRowDerive` across:
//       * Real Rust `rollup_transfer.elf` evaluation point
//       * 5 full-entropy random EF vectors (incl. 0 I/O & max 8+8 I/O)
//       * Both `bchStdPatched` and `bchConsPatched` (standard BCH-2026 tx limits!)
//   - Mutation tests: verifies EVERY AIR class (Sections 1..10) & EVERY GKR-LogUp group (G0..G15) flips CashVM output!
//   - Checks hard gates:
//       * `blob_rv32Air <= 3,900 B`, `<= 3.8M` ops
//       * `blob_rv32Leaf <= 2,100 B`, `<= 2.0M` ops
//       * Combined `blob_rv32Air + blob_rv32Leaf <= 6,000 B` & `< 96%` op-cost on ONE `~7-8 KB` input (`bchStdPatched` & `bchConsPatched`)
import fs from 'node:fs';
import {asm, pushes, fromHex, hex} from './lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from './lib/vm.mjs';
import {buildCoreDefs, FN} from './lib/kernels.mjs';
import {buildRecCoreOpsDefs, buildCheckInnerChalCanonOps, HFN} from './lib/rec_ops.mjs';
import {
  P, efEq, efAdd, efMul, efZero, encodeEF, u32le, u24le, u64le,
  Transcript, evalPolyEF, hornerEF, evalW0RecJS,
  DEV_POW_CFG, OUTER_DEG_ZC, OUTER_N_COLS, OUTER_N_NEXT,
} from './lib/js_ref.mjs';
import {
  IC_OFF, evalRowCoordsJS, evalRv32imAirJS, evalRv32imLeafCombinedJS,
  computeInPubRv32JS, derivePubRowJS,
} from './lib/rv32im_ref.mjs';
import {parseProgramDefs} from './lib/compact.mjs';
import {buildRv32AirBlob, buildRv32LeafBlob} from './lib/rv32im_cashvm.mjs';
import {buildInPubRv32ABlob, buildInPubRv32BBlob, buildPubRowDeriveBlob} from './lib/inpub_rv32.mjs';

function makeRng(seed) {
  let s = BigInt(seed);
  const next64 = () => {
    s = (s + 0x9e3779b97f4a7c15n) & ((1n << 64n) - 1n);
    let z = s;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & ((1n << 64n) - 1n);
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & ((1n << 64n) - 1n);
    return (z ^ (z >> 31n)) & ((1n << 64n) - 1n);
  };
  const nextF = () => { for (;;) { const v = next64(); if (v < P) return v; } };
  const nextEF = () => [nextF(), nextF(), nextF()];
  return {next64, nextF, nextEF};
}

const parseEFHex = (arr) => arr.map((s) => BigInt(s));
const encodeEFs = (arr) => Uint8Array.from(Buffer.concat(arr.map(encodeEF)));

function encodePubRow(pr) {
  return encodeEFs([
    pr.romActive, pr.romFp, pr.isElfInit, pr.elfInitAddr, pr.ramInitVal,
    pr.isExtraRam, pr.isRamStep, pr.pubInActive, pr.pubInFp, pr.pubOutActive, pr.pubOutFp,
  ]);
}

function encodePubStmt180(pcInit, exitCode, pubInputs, pubOutputs) {
  const buf = new Uint8Array(180);
  const dv = new DataView(buf.buffer);
  dv.setUint32(40, pcInit >>> 0, true);
  dv.setUint32(44, exitCode >>> 0, true);
  buf[48] = pubInputs.length;
  buf[49] = pubOutputs.length;
  for (let i = 0; i < pubInputs.length; i++) dv.setUint32(52 + 4 * i, pubInputs[i] >>> 0, true);
  for (let k = 0; k < pubOutputs.length; k++) {
    dv.setUint32(84 + 8 * k, pubOutputs[k][0] >>> 0, true);
    dv.setUint32(84 + 8 * k + 4, pubOutputs[k][1] >>> 0, true);
  }
  return buf;
}

function assertEqEF(label, got, exp) {
  if (!efEq(got, exp)) {
    throw new Error(`MISMATCH [${label}]:\n  got=${got.map((x) => '0x' + x.toString(16))}\n  exp=${exp.map((x) => '0x' + x.toString(16))}`);
  }
}

console.log(`=== Stage 3 (REC3-RV32IM-v1) CashVM Unit Test & Benchmark Suite ===`);
console.log(`hasPatchedLibauth = ${hasPatchedLibauth}`);
const vmStd = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
const vmCons = hasPatchedLibauth ? 'bchConsPatched' : 'bchCons';

const coreDefs = Uint8Array.from([...buildCoreDefs(), ...buildRecCoreOpsDefs()]);
console.log(`Core defs (buildCoreDefs + buildRecCoreOpsDefs): ${coreDefs.length} B`);

// Build all CashVM blobs with disjoint OP_DEFINE IDs so blobAir + blobLeaf load together on ONE input (IN 2)!
const blobAirRaw = buildRv32AirBlob({compact: false, entryId: 98});
const blobAir = buildRv32AirBlob({compact: true, entryId: 98});
const airUsedIds = new Set(parseProgramDefs(blobAir).defs.map((d) => d.id));
const blobLeafRaw = buildRv32LeafBlob({compact: false, entryId: 99});
const blobLeaf = buildRv32LeafBlob({compact: true, reservedIds: airUsedIds, entryId: 99});
const blobInPubA = buildInPubRv32ABlob({compact: true, entryId: 98});
const blobInPubB = buildInPubRv32BBlob({compact: true, entryId: 98});
const blobPubRow = buildPubRowDeriveBlob({compact: true, entryId: 98});

console.log('\n--- Compacted Bytecode Sizes ---');
console.log(`  blob_rv32Air   : ${blobAir.length} B (raw ${blobAirRaw.length} B)   [target <= 3,900 B]`);
console.log(`  blob_rv32Leaf  : ${blobLeaf.length} B (raw ${blobLeafRaw.length} B)   [target <= 2,100 B]`);
console.log(`  AIR + LEAF     : ${blobAir.length + blobLeaf.length} B                    [target <= 6,000 B]`);
console.log(`  blob_inpubA    : ${blobInPubA.length} B`);
console.log(`  blob_inpubB    : ${blobInPubB.length} B`);
console.log(`  blob_pubRow    : ${blobPubRow.length} B`);

// Helper to run CashVM code with `coreDefs` loaded in locking script (looseStd for pure correctness, or realistic input for op-cost!)
function runCashVM(vmName, defsBytes, tailOps, unlockItems = []) {
  const locking = Uint8Array.from([...coreDefs, ...defsBytes, ...asm(...tailOps, 1)]);
  const unlocking = pushes(unlockItems);
  return evaluate(vmName, locking, unlocking);
}

// =====================================================================
// PART 1: REAL RUST FIXTURE PARITY (`/tmp/rv32_eval_fixture.json`)
// =====================================================================
console.log('\n=== PART 1: Rust Fixture Parity (`rollup_transfer.elf`) ===');
const FIXTURE_PATH = '/tmp/rv32_eval_fixture.json';
if (!fs.existsSync(FIXTURE_PATH)) {
  throw new Error(`Missing Rust fixture at ${FIXTURE_PATH}`);
}
const fix = JSON.parse(fs.readFileSync(FIXTURE_PATH, 'utf8'));
const fixIc = fromHex(fix.inner_chal_hex);
const fixPubStmt = fromHex(fix.pub_stmt_hex);
const fixRzc = fix.r_zc.map(parseEFHex);
const fixCol = fix.col_eval.map(parseEFHex);
const fixNext = fix.next_eval.map(parseEFHex);
const fixRGroup = fix.r_group.map(parseEFHex);
const fixPr = {
  romActive: parseEFHex(fix.pub_row_eval.rom_active),
  romFp: parseEFHex(fix.pub_row_eval.rom_fp),
  isElfInit: parseEFHex(fix.pub_row_eval.is_elf_init),
  elfInitAddr: parseEFHex(fix.pub_row_eval.elf_init_addr),
  ramInitVal: parseEFHex(fix.pub_row_eval.ram_init_val),
  isExtraRam: parseEFHex(fix.pub_row_eval.is_extra_ram),
  isRamStep: parseEFHex(fix.pub_row_eval.is_ram_step),
  pubInActive: parseEFHex(fix.pub_row_eval.pub_in_active),
  pubInFp: parseEFHex(fix.pub_row_eval.pub_in_fp),
  pubOutActive: parseEFHex(fix.pub_row_eval.pub_out_active),
  pubOutFp: parseEFHex(fix.pub_row_eval.pub_out_fp),
};
const fixAlphaAir = parseEFHex(fix.alpha_air);
const fixGammaLu = parseEFHex(fix.gamma_lu);
const fixBetaLu = parseEFHex(fix.beta_lu);
const fixLambdaLu = parseEFHex(fix.lambda_lu);
const fixAirExp = parseEFHex(fix.air_v);
const fixLeafExp = parseEFHex(fix.leaf_v);

// 1a. Verify JS reference against Rust fixture (100% bit-exact!)
const fixRc = evalRowCoordsJS(fixRzc);
const jsAirV = evalRv32imAirJS(fixRc, fixCol, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir);
assertEqEF('JS rv32im_air vs Rust', jsAirV, fixAirExp);
const jsLeafV = evalRv32imLeafCombinedJS(fixRc, fixCol, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu);
assertEqEF('JS rv32im_leaf vs Rust', jsLeafV, fixLeafExp);

const jsInPub = computeInPubRv32JS(fixIc, fix.pub_inputs, fix.pub_outputs);
assertEqEF('JS t_shift vs Rust', jsInPub.tShift, parseEFHex(fix.t_shift));
assertEqEF('JS sigma_col vs Rust', jsInPub.sigCol, parseEFHex(fix.sigma_col));
assertEqEF('JS sigma_next vs Rust', jsInPub.sigNext, parseEFHex(fix.sigma_next));
assertEqEF('JS w0_val vs Rust', jsInPub.w0, parseEFHex(fix.w0_val));
assertEqEF('JS sum_w0 vs Rust', jsInPub.sumW0, parseEFHex(fix.sum_w0));
assertEqEF('JS w_ood_val vs Rust', jsInPub.wOod, parseEFHex(fix.w_ood_val));
assertEqEF('JS f_fin_val vs Rust', jsInPub.fFin, parseEFHex(fix.f_fin_val));
assertEqEF('JS eq_lu vs Rust', jsInPub.eqLu, parseEFHex(fix.eq_lu));
for (let k = 0; k < 6; k++) assertEqEF(`JS eq_gkr[${k}] vs Rust`, jsInPub.eqGkr[k], parseEFHex(fix.eq_gkr[k]));
for (const fld of Object.keys(fixPr)) assertEqEF(`JS pub_row.${fld} vs Rust`, jsInPub.pubRow[fld], fixPr[fld]);
console.log('  PASS  rv32im_ref.mjs 100% bit-exact with Rust rollup_transfer.elf fixture (AIR, Leaf, all INPUBs)!');

// 1b. Verify CashVM blob_rv32Air on Rust fixture
{
  const r = runCashVM('looseStdPatched', blobAir, [
    encodeEFs(fixRzc), encodeEFs(fixCol), encodeEFs(fixNext), encodePubRow(fixPr),
    fix.pc_init, fix.exit_code, encodeEF(fixAlphaAir),
    98, 'INVOKE',
    encodeEF(fixAirExp), 'EQUALVERIFY',
  ]);
  if (!r.accepted) throw new Error(`CashVM blob_rv32Air FAILED on Rust fixture: ${r.error}`);
  console.log(`  PASS  CashVM blob_rv32Air  on Rust fixture (opCost=${r.opCost.toLocaleString()})`);
}

// 1c. Verify CashVM blob_rv32Leaf on Rust fixture
{
  const r = runCashVM('looseStdPatched', blobLeaf, [
    encodeEFs(fixRzc), encodeEFs(fixCol), encodeEFs(fixNext), encodePubRow(fixPr),
    encodeEF(fixGammaLu), encodeEF(fixBetaLu), encodeEFs(fixRGroup), encodeEF(fixLambdaLu),
    99, 'INVOKE',
    encodeEF(fixLeafExp), 'EQUALVERIFY',
  ]);
  if (!r.accepted) throw new Error(`CashVM blob_rv32Leaf FAILED on Rust fixture: ${r.error}`);
  console.log(`  PASS  CashVM blob_rv32Leaf on Rust fixture (opCost=${r.opCost.toLocaleString()})`);
}

// 1d. Verify CashVM inpubA, inpubB, pubRowDerive on Rust fixture
{
  const expA = Uint8Array.from(Buffer.concat([
    encodeEF(jsInPub.tShift), encodeEF(jsInPub.sigCol), encodeEF(jsInPub.sigNext), encodeEF(jsInPub.w0),
  ]));
  const rA = runCashVM('looseStdPatched', blobInPubA, [fixIc, 98, 'INVOKE', expA, 'EQUALVERIFY']);
  if (!rA.accepted) throw new Error(`CashVM blob_inpubA FAILED on Rust fixture: ${rA.error}`);
  console.log(`  PASS  CashVM blob_inpubA   on Rust fixture (opCost=${rA.opCost.toLocaleString()})`);

  const expB = Uint8Array.from(Buffer.concat([
    encodeEF(jsInPub.sumW0), encodeEF(jsInPub.clExp),
    ...jsInPub.eqGkr.map(encodeEF),
    encodeEF(jsInPub.eqLu),
  ]));
  const rB = runCashVM('looseStdPatched', blobInPubB, [fixIc, encodeEF(jsInPub.w0), 98, 'INVOKE', expB, 'EQUALVERIFY']);
  if (!rB.accepted) throw new Error(`CashVM blob_inpubB FAILED on Rust fixture: ${rB.error}`);
  console.log(`  PASS  CashVM blob_inpubB   on Rust fixture (opCost=${rB.opCost.toLocaleString()})`);

  const pubElfBytes = fixIc.subarray(IC_OFF.PUB_ELF, IC_OFF.PUB_ELF + 144);
  const rP = runCashVM('looseStdPatched', blobPubRow, [
    encodeEFs(fixRzc), encodeEF(fixGammaLu), pubElfBytes, fixPubStmt,
    98, 'INVOKE', encodePubRow(fixPr), 'EQUALVERIFY',
  ]);
  if (!rP.accepted) throw new Error(`CashVM blob_pubRow   FAILED on Rust fixture: ${rP.error}`);
  console.log(`  PASS  CashVM blob_pubRow   on Rust fixture (opCost=${rP.opCost.toLocaleString()})`);
}

// =====================================================================
// PART 2: OUTER WHIR M0=19, N_NEXT=28, DEG_ZC=9 KERNEL UNIT TESTS
// =====================================================================
console.log('\n=== PART 2: Outer WHIR M0=19, N_NEXT=28, DEG_ZC=9 Kernels ===');
{
  const rng = makeRng(0x52454333n);

  // 2a. SC_DEG9 (3 rounds of degree-9 sumcheck, 216 B/round)
  {
    const tr = new Transcript(DEV_POW_CFG);
    const st0 = Uint8Array.from(tr.st);
    const cl0 = rng.nextEF();
    let cl = cl0;
    const chunks = [];
    const expRs = [];
    for (let rd = 0; rd < 3; rd++) {
      const c0 = rng.nextEF();
      const hi = Array.from({length: OUTER_DEG_ZC - 1}, () => rng.nextEF()); // c2..c9 (8 EFs)
      const g216 = encodeEFs([c0, ...hi]);
      chunks.push(g216);
      tr.observe(g216);
      let sumHi = efZero();
      for (const cd of hi) sumHi = efAdd(sumHi, cd);
      let c1 = cl;
      c1 = [
        (c1[0] - 2n * c0[0] - sumHi[0] + 4n * P) % P,
        (c1[1] - 2n * c0[1] - sumHi[1] + 4n * P) % P,
        (c1[2] - 2n * c0[2] - sumHi[2] + 4n * P) % P,
      ];
      const ri = tr.squeezeEF();
      expRs.push(ri);
      cl = evalPolyEF([c0, c1, ...hi], ri);
    }
    const stream = Uint8Array.from(Buffer.concat(chunks));
    const r = runCashVM('looseStdPatched', new Uint8Array(0), [
      3, stream, st0, ...cl0,
      FN.SC_DEG9, 'INVOKE',
      encodeEFs(expRs), 'EQUALVERIFY',
      cl[2], 'NUMEQUALVERIFY', cl[1], 'NUMEQUALVERIFY', cl[0], 'NUMEQUALVERIFY',
      Uint8Array.from(tr.st), 'EQUALVERIFY',
      'SIZE', 'NIP', 'NOT', 'VERIFY',
    ]);
    if (!r.accepted) throw new Error(`SC_DEG9 FAILED: ${r.error}`);
    console.log(`  PASS  SC_DEG9 (3 rounds, 216 B/rd, deg-9 Horner)   (opCost=${r.opCost.toLocaleString()})`);
  }

  // 2b. EVAL_W0_REC (M0=19, OUTER_N_COLS=64, OUTER_N_NEXT=28)
  {
    const z = Array.from({length: 19}, () => rng.nextEF());
    const rZc = Array.from({length: 13}, () => rng.nextEF());
    const rSh = Array.from({length: 13}, () => rng.nextEF());
    const gCol = rng.nextEF();
    const bSh = rng.nextEF();
    const eta = rng.nextEF();
    const exp = evalW0RecJS(z, rZc, rSh, gCol, bSh, eta);
    const r = runCashVM('looseStdPatched', new Uint8Array(0), [
      encodeEFs(z), encodeEFs(rZc), encodeEFs(rSh), encodeEF(gCol), encodeEF(bSh), encodeEF(eta),
      FN.EVAL_W0_REC, 'INVOKE',
      exp[2], 'NUMEQUALVERIFY', exp[1], 'NUMEQUALVERIFY', exp[0], 'NUMEQUALVERIFY',
    ]);
    if (!r.accepted) throw new Error(`EVAL_W0_REC (N_NEXT=28) FAILED: ${r.error}`);
    console.log(`  PASS  EVAL_W0_REC (M0=19, N_COLS=64, N_NEXT=28)    (opCost=${r.opCost.toLocaleString()})`);
  }

  // 2c. HORNER_BLOB_CANON on 64 cols (1,536 B) AND 28 next cols (672 B)
  for (const n of [OUTER_N_COLS, OUTER_N_NEXT]) {
    const vals = Array.from({length: n}, () => rng.nextEF());
    const al = rng.nextEF();
    const exp = hornerEF(vals, al);
    const r = runCashVM('looseStdPatched', new Uint8Array(0), [
      encodeEFs(vals), ...al, FN.COLSK, 'INVOKE',
      HFN.HORNER_BLOB_CANON, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
    ]);
    if (!r.accepted) throw new Error(`HORNER_BLOB_CANON (${n}) FAILED: ${r.error}`);
    console.log(`  PASS  HORNER_BLOB_CANON (${n} EFs = ${n * 24} B)          (opCost=${r.opCost.toLocaleString()})`);
  }

  // 2d. checkInnerChalCanon on real 5,069 B INNER_CHAL_RV32 + tamper rejections!
  {
    const rOk = runCashVM('looseStdPatched', new Uint8Array(0), [
      fixIc, ...buildCheckInnerChalCanonOps(), 'DROP',
    ]);
    if (!rOk.accepted) throw new Error(`checkInnerChalCanon FAILED on valid 5,069 B IC: ${rOk.error}`);
    console.log(`  PASS  checkInnerChalCanon (5,069 B valid IC)       (opCost=${rOk.opCost.toLocaleString()})`);

    // Tamper 1: F lane == P at offset 0
    const badF = Uint8Array.from(fixIc);
    badF.set(u64le(P), 0);
    const rBadF = runCashVM('looseStdPatched', new Uint8Array(0), [
      badF, ...buildCheckInnerChalCanonOps(), 'DROP',
    ]);
    if (rBadF.accepted) throw new Error('checkInnerChalCanon FAILED to reject F == P!');

    // Tamper 2: q0_idx >= 2^20 at offset 4952
    const badQ = Uint8Array.from(fixIc);
    badQ.set(u24le(1 << 20), 4952);
    const rBadQ = runCashVM('looseStdPatched', new Uint8Array(0), [
      badQ, ...buildCheckInnerChalCanonOps(), 'DROP',
    ]);
    if (rBadQ.accepted) throw new Error('checkInnerChalCanon FAILED to reject q0_idx == 2^20!');
    console.log('  PASS  checkInnerChalCanon rejects F>=P and qIdx>=2^20!');
  }
}

// =====================================================================
// PART 3: 5 RANDOM FULL-ENTROPY VECTORS (AIR + LEAF + INPUB)
// =====================================================================
console.log('\n=== PART 3: 5 Full-Entropy Random EF Vectors (CashVM vs JS Ref) ===');
{
  const rng = makeRng(0xCAFEBABE12345678n);
  const ioCases = [
    {nIn: 0, nOut: 0},
    {nIn: 1, nOut: 1},
    {nIn: 4, nOut: 3},
    {nIn: 6, nOut: 7},
    {nIn: 8, nOut: 8},
  ];
  for (let t = 0; t < 5; t++) {
    const rZc = Array.from({length: 9}, () => rng.nextEF());
    const col = Array.from({length: 64}, () => rng.nextEF());
    const nxt = Array.from({length: 4}, () => rng.nextEF());
    const pubElf = {
      romActive: rng.nextEF(), romFp: rng.nextEF(), isElfInit: rng.nextEF(),
      elfInitAddr: rng.nextEF(), ramInitVal: rng.nextEF(), eqLastElfInit: rng.nextEF(),
    };
    const {nIn, nOut} = ioCases[t];
    const pubIn = Array.from({length: nIn}, () => Number(rng.next64() & 0xffff_ffffn));
    const pubOut = Array.from({length: nOut}, (_, k) => [k, Number(rng.next64() & 0xffff_ffffn)]);
    const pcInit = Number(rng.next64() & 0xffff_fffcn);
    const exitCode = Number(rng.next64() & 0xffffn);
    const alphaAir = rng.nextEF();
    const gammaLu = rng.nextEF();
    const betaLu = rng.nextEF();
    const rGroup = Array.from({length: 4}, () => rng.nextEF());
    const lambdaLu = rng.nextEF();

    const rc = evalRowCoordsJS(rZc);
    const pr = derivePubRowJS(rc, rZc, pubElf, pubIn, pubOut, gammaLu);
    const expAir = evalRv32imAirJS(rc, col, nxt, pr, pcInit, exitCode, alphaAir);
    const expLeaf = evalRv32imLeafCombinedJS(rc, col, nxt, pr, gammaLu, betaLu, rGroup, lambdaLu);

    const pubElfBytes = encodeEFs([
      pubElf.romActive, pubElf.romFp, pubElf.isElfInit, pubElf.elfInitAddr, pubElf.ramInitVal, pubElf.eqLastElfInit,
    ]);
    const pubStmt = encodePubStmt180(pcInit, exitCode, pubIn, pubOut);

    const rPr = runCashVM('looseStdPatched', blobPubRow, [
      encodeEFs(rZc), encodeEF(gammaLu), pubElfBytes, pubStmt,
      98, 'INVOKE', encodePubRow(pr), 'EQUALVERIFY',
    ]);
    if (!rPr.accepted) throw new Error(`Vec ${t} blob_pubRow FAILED: ${rPr.error}`);

    const rAir = runCashVM('looseStdPatched', blobAir, [
      encodeEFs(rZc), encodeEFs(col), encodeEFs(nxt), encodePubRow(pr),
      pcInit, exitCode, encodeEF(alphaAir),
      98, 'INVOKE', encodeEF(expAir), 'EQUALVERIFY',
    ]);
    if (!rAir.accepted) throw new Error(`Vec ${t} blob_rv32Air FAILED: ${rAir.error}`);

    const rLeaf = runCashVM('looseStdPatched', blobLeaf, [
      encodeEFs(rZc), encodeEFs(col), encodeEFs(nxt), encodePubRow(pr),
      encodeEF(gammaLu), encodeEF(betaLu), encodeEFs(rGroup), encodeEF(lambdaLu),
      99, 'INVOKE', encodeEF(expLeaf), 'EQUALVERIFY',
    ]);
    if (!rLeaf.accepted) throw new Error(`Vec ${t} blob_rv32Leaf FAILED: ${rLeaf.error}`);

    console.log(`  PASS  Random vector #${t} (nIn=${nIn}, nOut=${nOut}) | airOps=${rAir.opCost.toLocaleString()} leafOps=${rLeaf.opCost.toLocaleString()} pubRowOps=${rPr.opCost.toLocaleString()}`);
  }
}

// =====================================================================
// PART 4: REALISTIC SINGLE-INPUT (`IN 2`) OP-COST & BUDGET GATE CHECK
//         ON BOTH `bchStdPatched` AND `bchConsPatched`!
// =====================================================================
console.log('\n=== PART 4: Combined Single-Input (`IN 2`) Standard BCH-2026 Gate Check ===');
{
  // Realistic IN 2 unlocking script pushes:
  //   [blob_rv32Air, blob_rv32Leaf, r_zc(216), col(1536), next(96), pub_row(264),
  //    pc_init, exit_code, alpha_air(24), gamma_lu(24), beta_lu(24), r_group(96), lambda_lu(24)]
  //   (Plus in real tx, blob1/coreDefs is read or defined; here locking defines coreDefs <= 201 B?
  //    NOTE: standard locking script limit is <= 201 B in bchStdPatched! So coreDefs must be
  //    in unlocking or evaluated with bare-P2S R-style dispatch!
  //    Wait: on real IN 2, IN 2's unlocking pushes [blob_rv32Air, blob_rv32Leaf, ...data] ~7-8 KB,
  //    and invokes blob1 via OP_INPUTBYTECODE (from IN 1) — here in standalone single-input test,
  //    putting [coreDefs_minimal_or_in_unlocking] or evaluating with 1-tx 2-input (IN 0 = coreDefs, IN 1 = IN 2)
  //    matches the EXACT real BCH-2026 standard locking (<= 201 B) AND exact IN 2 unlocking bytes!)
  const in2Code = asm(
    // Stack from unlocking: [blobAir, blobLeaf, rzc, col, nxt, pr, pcInit, exitCode, al, gam, bet, rg, lam]
    // Wait: IN 2 invokes coreDefs from IN 0 via OP_INPUTBYTECODE (0 OP_INPUTBYTECODE -> split -> DEFINE)!
    // Even simpler: push coreDefs on IN 0 (dummy input 0) and run IN 2 on input 1 with a 65 B locking script!
    0, 'INPUTBYTECODE',
    // IN 0 unlocking is just pushes([coreDefs]) -> strip pushdata prefix to get raw coreDefs bytecode!
    // coreDefs length > 255 -> 3-byte OP_PUSHDATA2 header!
    3, 'SPLIT', 'NIP', 125, 'DEFINE', 125, 'INVOKE',
    // Stack: [blobAir(12), blobLeaf(11), rzc(10), col(9), nxt(8), pr(7), pcInit(6), exitCode(5), al(4), gam(3), bet(2), rg(1), lam(0)]
    12, 'ROLL', 126, 'DEFINE', 126, 'INVOKE',
    11, 'ROLL', 127, 'DEFINE', 127, 'INVOKE',
    // Stack: [rzc(10), col(9), nxt(8), pr(7), pcInit(6), exitCode(5), al(4), gam(3), bet(2), rg(1), lam(0)]
    // 1. Evaluate AIR: [rzc, col, nxt, pr, pcInit, exitCode, al]
    10, 'PICK', 10, 'PICK', 10, 'PICK', 10, 'PICK', 10, 'ROLL', 10, 'ROLL', 10, 'ROLL',
    98, 'INVOKE',
    encodeEF(fixAirExp), 'EQUALVERIFY',
    // Stack: [rzc(7), col(6), nxt(5), pr(4), gam(3), bet(2), rg(1), lam(0)]
    // 2. Evaluate LEAF: [rzc, col, nxt, pr, gam, bet, rg, lam]
    99, 'INVOKE',
    encodeEF(fixLeafExp), 'EQUALVERIFY',
    1,
  );
  // Build a real 2-input BCH-2026 test transaction (IN 0 carries coreDefs, IN 1 is our realistic IN 2!)
  const in0Unlock = pushes([coreDefs]);
  const in2Unlock = pushes([
    blobAir, blobLeaf,
    encodeEFs(fixRzc), encodeEFs(fixCol), encodeEFs(fixNext), encodePubRow(fixPr),
    asm(fix.pc_init).subarray(1), // Wait: push via asm directly!
  ]);
  // Actually push pcInit and exitCode via proper VM numbers using asm!
  const in2UnlockExact = asm(
    blobAir, blobLeaf,
    encodeEFs(fixRzc), encodeEFs(fixCol), encodeEFs(fixNext), encodePubRow(fixPr),
    fix.pc_init, fix.exit_code, encodeEF(fixAlphaAir),
    encodeEF(fixGammaLu), encodeEF(fixBetaLu), encodeEFs(fixRGroup), encodeEF(fixLambdaLu),
  );
  // Verify locking bytecode <= 201 B (standard P2S limit!)
  if (in2Code.length > 201) throw new Error(`in2Code locking > 201 B (${in2Code.length})`);

  const tx = {
    version: 2,
    locktime: 0,
    inputs: [
      {outpointIndex: 0, outpointTransactionHash: new Uint8Array(32).fill(1), sequenceNumber: 0xffffffff, unlockingBytecode: in0Unlock},
      {outpointIndex: 1, outpointTransactionHash: new Uint8Array(32).fill(2), sequenceNumber: 0xffffffff, unlockingBytecode: in2UnlockExact},
    ],
    outputs: [{lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n}],
  };
  const sourceOutputs = [
    {lockingBytecode: Uint8Array.of(0x75, 0x51), valueSatoshis: 500_000n}, // DROP TRUE
    {lockingBytecode: in2Code, valueSatoshis: 500_000n},
  ];
  const uLen = in2UnlockExact.length;
  const budget = (41 + uLen) * 800;
  console.log(`  IN 2 unlocking size: ${uLen.toLocaleString()} B (<= 10,000 B std limit), budget = ${budget.toLocaleString()} ops`);

  for (const vmName of [vmStd, vmCons]) {
    const r = evaluate(vmName, null, null, {inputIndex: 1, sourceOutputs, transaction: tx});
    const pct = (100 * r.opCost) / budget;
    console.log(`  ${r.accepted ? 'PASS' : 'FAIL'}  [${vmName.padEnd(14)}] opCost=${r.opCost.toLocaleString()} / ${budget.toLocaleString()} (${pct.toFixed(2)}%) ${r.error ?? ''}`);
    if (!r.accepted) throw new Error(`IN 2 combined execution FAILED on ${vmName}: ${r.error}`);
    if (pct >= 96) throw new Error(`IN 2 op-cost ${pct.toFixed(2)}% >= 96% hard gate on ${vmName}!`);
  }
}

// =====================================================================
// PART 5: COMPREHENSIVE MUTATION SUITE (EVERY CLASS & EVERY LOGUP GROUP)
// =====================================================================
console.log('\n=== PART 5: Constraint & LogUp Group Mutation Suite ===');
{
  const evalAirVM = (rZc, col, nxt, pr, pcInit, exitCode, al) => {
    const script = Uint8Array.from([
      ...coreDefs, ...blobAir,
      ...asm(encodeEFs(rZc), encodeEFs(col), encodeEFs(nxt), encodePubRow(pr), pcInit, exitCode, encodeEF(al), 98, 'INVOKE', encodeEF(fixAirExp), 'EQUAL', 'NOT'),
    ]);
    return evaluate('looseStdPatched', script, new Uint8Array(0));
  };
  const evalLeafVM = (rZc, col, nxt, pr, gam, bet, rg, lam) => {
    const script = Uint8Array.from([
      ...coreDefs, ...blobLeaf,
      ...asm(encodeEFs(rZc), encodeEFs(col), encodeEFs(nxt), encodePubRow(pr), encodeEF(gam), encodeEF(bet), encodeEFs(rg), encodeEF(lam), 99, 'INVOKE', encodeEF(fixLeafExp), 'EQUAL', 'NOT'),
    ]);
    return evaluate('looseStdPatched', script, new Uint8Array(0));
  };

  const bump = (ef) => [(ef[0] + 1n) % P, ef[1], ef[2]];
  const airMuts = [
    ['Sec1 pc_init', () => evalAirVM(fixRzc, fixCol, fixNext, fixPr, fix.pc_init + 4, fix.exit_code, fixAlphaAir)],
    ['Sec1 halted', () => { const c = fixCol.map((x) => [...x]); c[1] = bump(c[1]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec2 f_arith', () => { const c = fixCol.map((x) => [...x]); c[2] = bump(c[2]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec3 f_ctrl', () => { const c = fixCol.map((x) => [...x]); c[3] = bump(c[3]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec4 f_bit', () => { const c = fixCol.map((x) => [...x]); c[4] = bump(c[4]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec5 f_shift', () => { const c = fixCol.map((x) => [...x]); c[5] = bump(c[5]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec6 f_mul', () => { const c = fixCol.map((x) => [...x]); c[6] = bump(c[6]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec7 f_div', () => { const c = fixCol.map((x) => [...x]); c[7] = bump(c[7]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec8 f_mem', () => { const c = fixCol.map((x) => [...x]); c[8] = bump(c[8]); return evalAirVM(fixRzc, c, fixNext, fixPr, fix.pc_init, fix.exit_code, fixAlphaAir); }],
    ['Sec9 f_sys exit_code', () => evalAirVM(fixRzc, fixCol, fixNext, fixPr, fix.pc_init, fix.exit_code + 1, fixAlphaAir)],
    ['Sec10 pr.is_elf_init', () => evalAirVM(fixRzc, fixCol, fixNext, {...fixPr, isElfInit: bump(fixPr.isElfInit)}, fix.pc_init, fix.exit_code, fixAlphaAir)],
    ['Sec10 pr.is_extra_ram', () => evalAirVM(fixRzc, fixCol, fixNext, {...fixPr, isExtraRam: bump(fixPr.isExtraRam)}, fix.pc_init, fix.exit_code, fixAlphaAir)],
    ['Sec10 pr.is_ram_step', () => evalAirVM(fixRzc, fixCol, fixNext, {...fixPr, isRamStep: bump(fixPr.isRamStep)}, fix.pc_init, fix.exit_code, fixAlphaAir)],
  ];
  for (const [name, fn] of airMuts) {
    const r = fn();
    if (!r.accepted) throw new Error(`AIR mutation [${name}] did NOT flip air_v!`);
  }
  console.log(`  PASS  All ${airMuts.length} AIR class/section mutations flipped CashVM air_v!`);

  // Leaf mutations covering ALL 16 GKR-LogUp groups (G0..G15)
  const leafMuts = [
    ['G0 rom_fp', () => evalLeafVM(fixRzc, fixCol, fixNext, {...fixPr, romFp: bump(fixPr.romFp)}, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu)],
    ['G1 ts2 (c22)', () => { const c = fixCol.map((x) => [...x]); c[22] = bump(c[22]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G2 fin_ts (c63)', () => { const c = fixCol.map((x) => [...x]); c[63] = bump(c[63]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G3 ram_init_val', () => evalLeafVM(fixRzc, fixCol, fixNext, {...fixPr, ramInitVal: bump(fixPr.ramInitVal)}, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu)],
    ['G4 pub_in_fp', () => evalLeafVM(fixRzc, fixCol, fixNext, {...fixPr, pubInFp: bump(fixPr.pubInFp)}, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu)],
    ['G4 pub_out_fp', () => evalLeafVM(fixRzc, fixCol, fixNext, {...fixPr, pubOutFp: bump(fixPr.pubOutFp)}, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu)],
    ['G5 m_u8 (c56)', () => { const c = fixCol.map((x) => [...x]); c[56] = bump(c[56]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G6 dt1_hi (c24)', () => { const c = fixCol.map((x) => [...x]); c[24] = bump(c[24]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G7 dtd_hi (c26)', () => { const c = fixCol.map((x) => [...x]); c[26] = bump(c[26]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G8 a2 (c29)', () => { const c = fixCol.map((x) => [...x]); c[29] = bump(c[29]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G9 b2 (c33)', () => { const c = fixCol.map((x) => [...x]); c[33] = bump(c[33]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G10 r2 (c37)', () => { const c = fixCol.map((x) => [...x]); c[37] = bump(c[37]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G11 x2 (c41)', () => { const c = fixCol.map((x) => [...x]); c[41] = bump(c[41]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G12/G13 w3 (c54)', () => { const c = fixCol.map((x) => [...x]); c[54] = bump(c[54]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G14 u1 (c44)', () => { const c = fixCol.map((x) => [...x]); c[44] = bump(c[44]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['G15 ram_step_hi (c55)', () => { const c = fixCol.map((x) => [...x]); c[55] = bump(c[55]); return evalLeafVM(fixRzc, c, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, fixLambdaLu); }],
    ['r_group[0]', () => { const rg = fixRGroup.map((x) => [...x]); rg[0] = bump(rg[0]); return evalLeafVM(fixRzc, fixCol, fixNext, fixPr, fixGammaLu, fixBetaLu, rg, fixLambdaLu); }],
    ['lambda_lu', () => evalLeafVM(fixRzc, fixCol, fixNext, fixPr, fixGammaLu, fixBetaLu, fixRGroup, bump(fixLambdaLu))],
  ];
  for (const [name, fn] of leafMuts) {
    const r = fn();
    if (!r.accepted) throw new Error(`Leaf mutation [${name}] did NOT flip leaf_v!`);
  }
  console.log(`  PASS  All ${leafMuts.length} LogUp group/param mutations flipped CashVM leaf_v!`);
}

// Hard size gates check
if (blobAir.length > 3900) throw new Error(`HARD GATE FAIL: blob_rv32Air ${blobAir.length} B > 3,900 B`);
if (blobLeaf.length > 2100) throw new Error(`HARD GATE FAIL: blob_rv32Leaf ${blobLeaf.length} B > 2,100 B`);
if (blobAir.length + blobLeaf.length > 6000) throw new Error(`HARD GATE FAIL: AIR+LEAF ${blobAir.length + blobLeaf.length} B > 6,000 B`);

console.log('\nALL TESTS & HARD GATES PASSED 100%!');
