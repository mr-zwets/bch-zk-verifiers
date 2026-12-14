// Generate & verify Lean 4 proof certificates for 6 CashIR-compiled kernels!
// Targets zk-verifier-bench/formal/cashvm/CashVM/ via CashIRPrelude + /tmp/lean4/bin/lean.
import fs from 'node:fs';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {P} from '../src/asm.mjs';
import {compileFn} from '../src/compile.mjs';
import {emitLeanCert} from '../src/emit-lean.mjs';
import {
  UNP_EF, MULE_PK, SBOX7_PK_INLINE, SC_DEG2_STEP, POSEIDON2_FULL_ROUND_4, makeRotButterfly,
} from '../kernels/whir_kernels.mjs';

const LEAN_BIN = '/tmp/lean4/bin/lean';
const LEAN_DIR = '/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/cashir/lean';
const LEAN_PATH = `/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/formal/cashvm/.lake/build/lib/lean:${LEAN_DIR}`;

const ROT48 = (1n << 48n) % P;
const ROT_BF_48 = makeRotButterfly(ROT48, 'ROT_BF_48');

const specs = [
  {
    fnDef: UNP_EF,
    opts: {
      expectedStackLean:
        'encodeScriptNum (Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList)) :: ' +
        'encodeScriptNum (Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList)) :: ' +
        'encodeScriptNum (Int.ofNat (decodeNatLE (b24.extract 0 8).data.toList)) :: rest',
    },
  },
  {
    fnDef: MULE_PK,
    opts: {
      expectedStackLean: 'encodeScriptNum (pack17 (efMul a y)) :: rest',
      closingTactics: [
        '  exact ⟨rfl, rfl, rfl⟩',
      ],
    },
  },
  {
    fnDef: SBOX7_PK_INLINE,
    opts: {
      expectedStackLean: 'encodeScriptNum (pack17 (efSbox7 x)) :: rest',
      closingTactics: [
        '  refine ⟨rfl, rfl, ?_⟩',
        '  dsimp only [efSbox7]',
        '  congr 2; apply congrArg pack17',
        '  exact efMul_comm x _',
      ],
    },
  },
  {
    fnDef: SC_DEG2_STEP,
    opts: {
      expectedStackLean: 'encodeScriptNum (pack17 (scDeg2Step c0 c2 claim chal)) :: rest',
      closingTactics: [
        '  refine ⟨rfl, rfl, ?_⟩',
        '  dsimp only',
        '  congr 2; apply congrArg pack17',
        '  unfold scDeg2Step efAdd',
        '  dsimp only [ef_14, ef_11, ef_8, ef_5, ef_2]',
        '  have h20 : c0.c0 + c0.c0 = 2 * c0.c0 := by omega',
        '  have h21 : c0.c1 + c0.c1 = 2 * c0.c1 := by omega',
        '  have h22 : c0.c2 + c0.c2 = 2 * c0.c2 := by omega',
        '  rw [h20, h21, h22, efMul_comm chal]',
      ],
    },
  },
  {
    fnDef: ROT_BF_48,
    opts: {
      expectedStackLean:
        'encodeScriptNum (((v0 - v1 + P) * (Int.ofNat (2 ^ 48) % P)) % P) :: ' +
        'encodeScriptNum ((v0 + v1) % P) :: rest',
      closingTactics: [
        '  refine ⟨rfl, rfl, ?_⟩',
        '  dsimp only',
        '  rw [goldilocks_lshift_rot]',
      ],
    },
  },
  {
    fnDef: POSEIDON2_FULL_ROUND_4,
    opts: {
      expectedStackLean:
        'let y0 := efSbox7 (efAddBase x0 rc0); ' +
        'let y1 := efSbox7 (efAddBase x1 rc1); ' +
        'let y2 := efSbox7 (efAddBase x2 rc2); ' +
        'let y3 := efSbox7 (efAddBase x3 rc3); ' +
        'let (o0, o1, o2, o3) := m4EF y0 y1 y2 y3; ' +
        'encodeScriptNum (pack17 o3) :: encodeScriptNum (pack17 o2) :: encodeScriptNum (pack17 o1) :: encodeScriptNum (pack17 o0) :: rest',
      closingTactics: [
        '  apply Exists.intro',
        '  refine congrArg (fun s => mkSt opsArr 0 [] tx idx _ s []) ?_',
        '  have hy0 : ef_14 = efSbox7 (efAddBase x0 rc0) := by dsimp only [ef_14, ef_11, ef_8, ef_5, ef_2, efSbox7, efAddBase]; exact efMul_comm _ _',
        '  have hy1 : ef_29 = efSbox7 (efAddBase x1 rc1) := by dsimp only [ef_29, ef_26, ef_23, ef_20, ef_17, efSbox7, efAddBase]; exact efMul_comm _ _',
        '  have hy2 : ef_44 = efSbox7 (efAddBase x2 rc2) := by dsimp only [ef_44, ef_41, ef_38, ef_35, ef_32, efSbox7, efAddBase]; exact efMul_comm _ _',
        '  have hy3 : ef_59 = efSbox7 (efAddBase x3 rc3) := by dsimp only [ef_59, ef_56, ef_53, ef_50, ef_47, efSbox7, efAddBase]; exact efMul_comm _ _',
        '  dsimp only [m4EF]',
        '  have ho0 : ef_62 = ⟨(2 * ef_14.c0 + 3 * ef_29.c0 + ef_44.c0 + ef_59.c0) % P, (2 * ef_14.c1 + 3 * ef_29.c1 + ef_44.c1 + ef_59.c1) % P, (2 * ef_14.c2 + 3 * ef_29.c2 + ef_44.c2 + ef_59.c2) % P⟩ := by dsimp only [ef_62]; congr 1 <;> congr 1 <;> omega',
        '  have ho1 : ef_65 = ⟨(ef_14.c0 + 2 * ef_29.c0 + 3 * ef_44.c0 + ef_59.c0) % P, (ef_14.c1 + 2 * ef_29.c1 + 3 * ef_44.c1 + ef_59.c1) % P, (ef_14.c2 + 2 * ef_29.c2 + 3 * ef_44.c2 + ef_59.c2) % P⟩ := by dsimp only [ef_65]; congr 1 <;> congr 1 <;> omega',
        '  have ho2 : ef_68 = ⟨(ef_14.c0 + ef_29.c0 + 2 * ef_44.c0 + 3 * ef_59.c0) % P, (ef_14.c1 + ef_29.c1 + 2 * ef_44.c1 + 3 * ef_59.c1) % P, (ef_14.c2 + ef_29.c2 + 2 * ef_44.c2 + 3 * ef_59.c2) % P⟩ := by dsimp only [ef_68]; congr 1 <;> congr 1 <;> omega',
        '  have ho3 : ef_71 = ⟨(3 * ef_14.c0 + ef_29.c0 + ef_44.c0 + 2 * ef_59.c0) % P, (3 * ef_14.c1 + ef_29.c1 + ef_44.c1 + 2 * ef_59.c1) % P, (3 * ef_14.c2 + ef_29.c2 + ef_44.c2 + 2 * ef_59.c2) % P⟩ := by dsimp only [ef_71]; congr 1 <;> congr 1 <;> omega',
        '  rw [ho0, ho1, ho2, ho3, hy0, hy1, hy2, hy3]',
      ],
    },
  },
];

console.log('=== CashIR Automatic Lean 4 Proof-Certificate Generation & Verification ===\n');

for (const {fnDef, opts} of specs) {
  const compiled = compileFn(fnDef);
  const cert = emitLeanCert(compiled, opts);
  const outPath = path.join(LEAN_DIR, `Cert_${fnDef.name}.lean`);
  fs.writeFileSync(outPath, cert.leanSource, 'utf8');

  const t0 = Date.now();
  try {
    const stdout = execFileSync(LEAN_BIN, [outPath], {
      env: {...process.env, LEAN_PATH},
      encoding: 'utf8',
    });
    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    const axioms = stdout.trim().split('\n').filter((l) => l.includes('depends on axioms')).join(' | ');
    if (stdout.includes('sorryAx') || stdout.includes('ofReduceBool')) {
      throw new Error(`Forbidden axiom detected in ${fnDef.name}: ${axioms}`);
    }
    console.log(`  [VERIFIED] ${fnDef.name.padEnd(24)} ${String(cert.opCount).padStart(3)} ops | ${String(cert.bytes).padStart(4)} B | Lean ${dt}s | ${axioms}`);
  } catch (err) {
    console.error(`  [FAILED] ${fnDef.name} (${outPath}):`);
    console.error(err.stdout || err.message);
    process.exit(1);
  }
}

console.log('\nALL 6 CashIR Lean 4 Proof Certificates VERIFIED (0 errors, 0 sorry, standard axioms only)!');
