// End-to-end CashVM test of the COMPLETE HEAD verifier on the REAL 33,460 B 130.64-bit M1 proof!
import fs from 'node:fs';
import {asm} from './lib/asm.mjs';
import {evaluate} from './lib/vm.mjs';
import {buildCoreDefs, FN} from './lib/kernels.mjs';
import {buildHeadDefs} from './lib/head_ops.mjs';
import {P, sha256, u64le, u32le, encodeEF, parseWhirProof} from './lib/js_ref.mjs';

const jpath = process.argv[2] || '/tmp/whir-m1-prod-00.json';
const vec = JSON.parse(fs.readFileSync(jpath, 'utf8'));
const proofBytes = Buffer.from(vec.proofHex, 'hex');
const rootLanes = vec.root.map(BigInt);
const nfLanes = vec.nf.map(BigInt);
const ctxLanes = vec.ctxLanes.map(BigInt);
const pubIn = {root: rootLanes, nf: nfLanes, ctx: ctxLanes};
const cfg = {foldPow: vec.foldPow, queryPow: vec.queryPow};
const parsed = parseWhirProof(proofBytes, pubIn, cfg);

const CORE = buildCoreDefs();
const HEAD_DEFS = buildHeadDefs(rootLanes);
const ALL_DEFS = Uint8Array.from([...CORE, ...HEAD_DEFS]);

const B0 = Uint8Array.of(0);
const INIT_ST = sha256(Buffer.from('whir-m1-v1'));
const ROOT_BYTES = Buffer.concat(rootLanes.map(u64le));
const NF_BYTES = Buffer.concat(nfLanes.map(u64le));
const CTX_BYTES = Buffer.concat(ctxLanes.map(u64le));

const p0 = parsed.t0Partial(0, 12);
const p1 = parsed.t0Partial(12, parsed.q0Unique.length);
const wantShared = Buffer.concat([
  parsed.rt0,
  ...parsed.alphas0.map(encodeEF),
  encodeEF(parsed.gamma1),
  ...parsed.r1Full.map(encodeEF),
  parsed.rt1,
  Uint8Array.of(parsed.q0Unique.length),
  ...parsed.q0Unique.map(u32le),
  Uint8Array.of(parsed.q1Unique.length),
  ...parsed.q1Unique.map(u32le),
]);

// Helper: build full HEAD verification script (identical to Role 0 in the 6-input tx!)
// Stack in: [NF_32B, CTXB_32B, PROOF_HEAD, PROOF_TAIL, PV0_24B, PV1_24B, PW0_24B, PW1_24B, SHARED_STATE]
function buildHeadBody(foldPow, queryPow) {
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  // Frame items we keep at bottom of stack during HEAD:
  //   Let's keep a super clean explicit frame!
  //   Input: [NF, CTXB, PHEAD, PTAIL, PV0, PV1, PW0, PW1, SHARED]
  const ops = [];
  // 1. Verify NF is 32B and all 4 lanes < P
  ops.push(
    8, 'PICK', 'SIZE', 32, 'NUMEQUALVERIFY',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
  );
  // 2. Init transcript st = SHA256(INIT_ST || ROOT || NF || CTXB)
  ops.push(
    INIT_ST, ROOT_BYTES, 'CAT', 9, 'PICK', 'CAT', 8, 'PICK', 'CAT', 'SHA256', // [..., st]
  );
  // 3. Pop rt0 (32B) from PHEAD (depth 7): observe, keep rt0!
  ops.push(
    7, 'ROLL', 32, 'SPLIT',                                // [NF, CTXB, PTAIL, PV0, PV1, PW0, PW1, SHARED, st, rt0, PHEAD']
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [..., SHARED, rt0, PHEAD', st']
  );
  // 4. Pop h_zc (24B) from PHEAD': observe, unpack -> keep h_zc_24B!
  ops.push(
    'SWAP', 24, 'SPLIT',                                   // [..., rt0, st', h_zcB, PHEAD'']
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [..., rt0, h_zcB, PHEAD'', st'']
    // Squeeze alpha_air (24B), tau (240B), rho_zc (24B):
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB]
    new Uint8Array(0), 10,                                 // [..., rt0, h_zcB, PHEAD'', st''', tau="", cnt=10]
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',      // [..., tau, cnt, st', t_iB]
      3, 'ROLL', 'SWAP', 'CAT',                            // [..., cnt, st', tau']
      'ROT', '1SUB', 'DUP', 'NOT',                         // [..., st', tau', cnt-1, done]
    'UNTIL',
    'DROP', 'TOALTSTACK',                                  // alt: [alpha_airB, tau_240B]
    FN.SQZ_EF, 'INVOKE',                                   // [..., rt0, h_zcB, PHEAD'', st', rho_zc(3)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, tau_240B, rho_zcB]
    // zc_claim = rho_zc * h_zc:
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // [..., rt0, h_zcB, PHEAD'', st', zc_claim(3)]
    // 5. Run 10-round degree-5 Outer Zerocheck!
    // SC_DEG5 expects: [rounds, stream, st, cl(3)] -> [stream', st', cl'(3), r_zc_240B]
    10, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG5, 'INVOKE',                                  // [..., rt0, h_zcB, PHEAD''', st', zc_claim'(3), r_zc_240B]
  );
  // 6. Pop 600B (s_eval 192B, u_eval 192B, sn_eval 192B, v_g_zc 24B) from PHEAD''' (depth 5), observe, check canonical!
  ops.push(
    5, 'ROLL', 600, 'SPLIT',                               // [..., rt0, h_zcB, st', zc_cl(3), r_zc, out600B, PHEAD4]
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., rt0, h_zcB, zc_cl(3), r_zc, out600B, PHEAD4, st'']
    // Check all 25 EFs in out600B canonical < P:
    2, 'PICK',
    'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    // Check Zerocheck terminal: zc_cl == EVAL_EQ10(tau, r_zc) * EVAL_AIR(r_zc, s, u, sn, NF, alpha_air) + rho_zc * v_g_zc!
    // Pop rho_zcB, tau_240B, alpha_airB from altstack!
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',        // [..., rt0, h_zcB, zc_cl(3), r_zc, out600B, PHEAD4, st'', rhoB, tau, alphaB]
    // First compute EVAL_AIR(r_zc, s, u, sn, NF, alpha):
    // Stack depths right now:
    //   0=alphaB, 1=tau, 2=rhoB, 3=st'', 4=PHEAD4, 5=out600B, 6=r_zc, 7..9=zc_cl, 10=h_zcB, 11=rt0,
    //   12=SHARED, 13=PW1, 14=PW0, 15=PV1, 16=PV0, 17=PTAIL, 18=CTXB, 19=NF!
    6, 'PICK',                                             // r_zc
    6, 'PICK', 192, 'SPLIT', 192, 'SPLIT', 192, 'SPLIT', 'DROP', // s, u, sn
    23, 'PICK',                                            // NF (was 19, +4 items pushed = 23!)
    5, 'ROLL', FN.UNP_EF, 'INVOKE',                        // alpha(3) (consumes alphaB at depth 5!)
    FN.EVAL_AIR, 'INVOKE',                                 // [..., tau, rhoB, st'', PHEAD4, out600B, r_zc, air_v(3)] -> wait: alphaB was at 0, +4 pushed -> alphaB was at depth 4, wait: r_zc(1)+s(1)+u(1)+sn(1)+NF(1)=5 items! So alphaB is at depth 5! EXACT!
    // Multiply by EVAL_EQ10(tau, r_zc):
    // Depths now: 0..2=air_v, 3=tau, 4=rhoB, 5=st'', 6=PHEAD4, 7=out600B, 8=r_zc
    3, 'ROLL', 8, 'PICK', FN.EVAL_EQ10, 'INVOKE',          // consumes tau (depth 3)! Stack: [..., rhoB, st'', PHEAD4, out600B, r_zc, air_v(3), eq_v(3)] -> Wait! 3 ROLL pulls tau to top, shifting r_zc from 8 to 9? Wait: after 3 ROLL, depth of r_zc is STILL 8!
    // Check! Before 3 ROLL: [..., r_zc(8), out(7), P4(6), st(5), rho(4), tau(3), air0(2), air1(1), air2(0)].
    // After 3 ROLL: [..., r_zc(8), out(7), P4(6), st(5), rho(4), air0(3), air1(2), air2(1), tau(0)] -> r_zc is STILL at depth 8!! EXACT!
    FN.MULE, 'INVOKE',                                     // [..., rhoB(3), st''(4), ..., (eq*air)(3)]
    // Add rho_zc * v_g_zc:
    // Depths: 0..2=eq*air, 3=rhoB, 4=st'', 5=PHEAD4, 6=out600B, 7=r_zc, 8..10=zc_cl
    3, 'ROLL', FN.UNP_EF, 'INVOKE',                        // consumes rhoB! [..., st'', PHEAD4, out600B, r_zc, eq*air(3), rho(3)]
    8, 'PICK', 576, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',   // v_g_zc(3) (out600B was at 6, -1+3=8!)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',                  // [..., rt0, h_zcB, zc_cl(3), r_zc, out600B, PHEAD4, st'', expected_zc(3)]
    // Verify expected_zc == zc_cl (depths 9, 8, 7):
    // Depths: 0..2=exp, 3=st'', 4=PHEAD4, 5=out600B, 6=r_zc, 7..9=zc_cl!
    FN.PK_EF, 'INVOKE',                                    // [..., zc_cl(3), r_zc, out600B, PHEAD4, st'', expB] (depth of zc_cl: 5,6,7!)
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack now: [NF, CTXB, PTAIL, PV0, PV1, PW0, PW1, SHARED, rt0, h_zcB, r_zc, out600B, PHEAD4, st'']!
  );

  // 7. Outer Shift Sumcheck (10 rounds, deg 2)!
  ops.push(
    // Pop h_sh (24B) from PHEAD4 (depth 1), observe into st'' (depth 0):
    'SWAP', 24, 'SPLIT',                                   // [..., out600B, st'', h_shB, PHEAD5]
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [..., out600B, h_shB, PHEAD5, st''']
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [beta_shB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [beta_shB, rho_shB]
    // Compute sh_claim = sum_{j=0}^7 beta_sh^j * sn_eval[j] + rho_sh * h_sh!
    // Use Horner from j=7 down to 0 on sn_eval (out600B[384..576] = 192B)!
    0, 0, 0, 6, 'PICK', 384, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP', // [..., out600B, h_shB, PHEAD5, st, acc(3), sn_192B]
    'FROMALTSTACK', 'FROMALTSTACK',                        // [..., acc(3), sn_192B, rhoB, betaB]
    'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',             // [..., acc(3), sn_192B, betaB] | alt: [betaB, rhoB]
    FN.UNP_EF, 'INVOKE',                                   // [..., acc(3), sn_192B, beta(3)]
    'BEGIN',
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      9, 'ROLL', 9, 'ROLL', 9, 'ROLL',
      FN.MULE, 'INVOKE',
      6, 'ROLL', 'SIZE', 24, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE',
      FN.ADDE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                     // [..., acc'(3), beta(3)]
      'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',     // [..., acc'(3), sn_rem', beta(3)]
      3, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',                                      // drop sn_rem="" and beta(3) -> [..., out600B, h_shB, PHEAD5, st, sh_target(3)]
    // Add rho_sh * h_sh:
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', // rho_sh(3)
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', // [..., out600B, h_shB, PHEAD5, st, sh_claim(3)]
    // Run 10-round Shift Sumcheck (deg 2, thresh = 0)!
    // SC_DEG2 expects: [thresh, rounds, stream, st, cl(3)] -> [stream', st', cl'(3), r_prime_240B]
    0, 10, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',                                  // [..., r_zc, out600B, h_shB, PHEAD6, st', sh_cl(3), r_prime]
    // Pop 48B (sigma_shiftB, v_g_shB) from PHEAD6 (depth 5), observe, unpack:
    5, 'ROLL', 48, 'SPLIT',                                // [..., r_zc, out600B, h_shB, st', sh_cl(3), r_prime, sh48B, PHEAD7]
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., r_zc, out600B, h_shB, sh_cl(3), r_prime, sh48B, PHEAD7, st'']
    // Verify sh_cl == EVAL_NEXT(r_zc, r_prime) * sigma_shift + rho_sh * v_g_sh!
    // Depths: 0=st'', 1=PHEAD7, 2=sh48B, 3=r_prime, 4..6=sh_cl, 7=h_shB, 8=out600B, 9=r_zc
    9, 'PICK', 4, 'PICK', FN.EVAL_NEXT, 'INVOKE',          // [..., next_v(3)]
    5, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',   // sigma_shift(3) (canonical check!)
    FN.MULE, 'INVOKE',                                     // [..., (next*sigma)(3)]
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE',                   // rho_sh(3) (consumes rho_shB from alt!)
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',    // v_g_sh(3) (canonical check!)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE', // [..., sh_cl(3), r_prime, sh48B, PHEAD7, st'', exp_shB]
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [NF, CTXB, PTAIL, PV0, PV1, PW0, PW1, SHARED, rt0, h_zcB, r_zc, out600B, h_shB, r_prime, sh48B, PHEAD7, st''] | alt: [beta_shB]
  );

  // 8. Combine all outer claims into initial WHIR claim!
  ops.push(
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [beta_shB, gamma_colB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [beta_shB, gamma_colB, etaB]
    // Compute sigma_loc = sum_{c=0}^{15} gamma_col^c * col_c(r) via Horner over out600B[0..384]!
    // Stack: [..., rt0(8), h_zcB(7), r_zc(6), out600B(5), h_shB(4), r_prime(3), sh48B(2), PHEAD7(1), st(0)]
    0, 0, 0, 8, 'PICK', 384, 'SPLIT', 'DROP',              // [..., st, acc(3), cols384B]
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'ROT', 'TOALTSTACK', // wait: [etaB, gammaB] -> alt:[gammaB, etaB]!
    // Fix carefully: pop etaB then gammaB -> [etaB, gammaB]. Keep gammaB on top, push gammaB then etaB back to alt:
    'DROP',
  );
  ops.pop(); ops.pop(); ops.pop(); ops.pop(); ops.pop(); ops.pop(); ops.pop();
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK',                        // [..., cols384B, etaB, gammaB]
    'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',             // [..., cols384B, gammaB] | alt: [betaB, gammaB, etaB]
    FN.UNP_EF, 'INVOKE',
    'BEGIN',
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.MULE, 'INVOKE',
      6, 'ROLL', 'SIZE', 24, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      3, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',                                      // [..., rt0, h_zcB, r_zc, out600B, h_shB, r_prime, sh48B, PHEAD7, st, sigma_loc(3)]
    // Combine via Horner in eta:
    //   whir_cl = (((((v_g_sh * eta + h_sh) * eta + v_g_zc) * eta + h_zc) * eta + sigma_shift) * eta + sigma_loc)!
    //   LOOK HOW CLEAN HORNER IN ETA IS!! Only 5 MULEs + 5 ADDEs!
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', // [..., sigma_loc(3), eta(3)]
    // Push v_g_sh (sh48B[24..48], sh48B is at depth 8!):
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',    // [..., sigma_loc(3), eta(3), acc=v_g_sh(3)]
    // * eta + h_sh (h_shB at depth 13):
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    13, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    // * eta + v_g_zc (out600B[576..600], out600B at depth 14):
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    14, 'PICK', 576, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    // * eta + h_zc (h_zcB at depth 16):
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    16, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    // * eta + sigma_shift (sh48B[0..24], sh48B at depth 11):
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    11, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    // * eta + sigma_loc:
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',                  // [..., rt0, h_zcB, r_zc, out600B, h_shB, r_prime, sh48B, PHEAD7, st, whir_cl(3)]
    // Drop dead items: sh48B(5), h_shB(7), out600B(8), h_zcB(10)!
    5, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 7, 'ROLL', 'DROP',
    // Stack now: [NF, CTXB, PTAIL, PV0, PV1, PW0, PW1, SHARED, rt0, r_zc, r_prime, PHEAD7, st, whir_cl(3)] | alt: [betaB, gammaB, etaB]
  );

  // 9. WHIR Round 0 Folding Sumcheck (5 rounds, deg 2 + fold_pow[0])!
  ops.push(
    th(foldPow[0]), 5,
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',                                  // [..., rt0, r_zc, r_prime, PHEAD8, st', whir_cl(3), alphas0_120B]
    // Pop rt1 (32B) from PHEAD8 (depth 5), observe:
    5, 'ROLL', 32, 'SPLIT',                                // [..., r_prime, st', whir_cl(3), alphas0, rt1, PHEAD9]
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., r_prime, whir_cl(3), alphas0, rt1, PHEAD9, st'']
    // Squeeze z_ood (24B -> alt), pop y_ood (24B) from PHEAD9, observe:
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [betaB, gammaB, etaB, z_oodB]
    'SWAP', 24, 'SPLIT',                                   // [..., whir_cl(3), alphas0, rt1, st'', y_oodB, PHEAD10]
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [..., whir_cl(3), alphas0, rt1, y_oodB, PHEAD10, st''']
    // Check query_pow[0] if > 0:
    ...(queryPow[0] > 0 ? [
      'SWAP', 8, 'SPLIT', 'ROT', 'ROT', th(queryPow[0]), FN.CHK_POW, 'INVOKE', // [..., y_oodB, PHEAD11, st4]
    ] : []),
    // Verify PHEAD is now empty!
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',                // [..., whir_cl(3), alphas0, rt1, y_oodB, st4]
    // Squeeze sorted Q0 indices (23 queries, mask1 = 2^19):
    23, 1 << 19, FN.SQZ_Q_SORTED, 'INVOKE',                // [..., whir_cl(3), alphas0, rt1, y_oodB, st5, q0_blob]
    'SWAP', FN.SQZ_EF, 'INVOKE',                           // [..., whir_cl(3), alphas0, rt1, y_oodB, q0_blob, st6, gamma1(3)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [betaB, gammaB, etaB, z_oodB, gamma1B]
    // Add gamma1 * y_ood + PV0 + PV1 to whir_cl!
    // Depths: 0..2=gamma1, 3=st6, 4=q0_blob, 5=y_oodB, 6=rt1, 7=alphas0, 8..10=whir_cl,
    //         11=r_prime, 12=r_zc, 13=rt0, 14=SHARED, 15=PW1, 16=PW0, 17=PV1, 18=PV0, 19=PTAIL!
    5, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // consumes y_oodB -> gamma1*y_ood(3)
    16, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',    // + PV1 (was 17, -1=16!)
    17, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',    // + PV0 (was 18, -1=17!)
    // Add to whir_cl (depths 9,8,7):
    9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.ADDE, 'INVOKE',    // [..., rt0, r_zc, r_prime, alphas0, rt1, q0_blob, st6, whir_cl'(3)]
  );

  // 10. WHIR Round 1 Folding Sumcheck (3 rounds, deg 2 + fold_pow[1]) from PTAIL!
  //     Depth of PTAIL: 0..2=whir_cl, 3=st6, 4=q0_blob, 5=rt1, 6=alphas0, 7=r_prime, 8=r_zc, 9=rt0,
  //                     10=SHARED, 11=PW1, 12=PW0, 13=PV1, 14=PV0, 15=PTAIL!
  ops.push(
    th(foldPow[1]), 3,
    17, 'ROLL',                                            // PTAIL (was 15, +2=17!)
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',            // st6, whir_cl(3)
    FN.SC_DEG2, 'INVOKE',                                  // [..., alphas0, rt1, q0_blob, PTAIL1, st7, whir_cl'(3), alphas1_72B]
    // Pop FINAL_POLY (3072B) from PTAIL1 (depth 5), observe:
    5, 'ROLL', 3072, 'SPLIT',                              // [..., q0_blob, st7, whir_cl'(3), alphas1, fpoly, PTAIL2]
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., q0_blob, whir_cl'(3), alphas1, fpoly, PTAIL2, st8]
    // Final 7-round Sumcheck (deg 2, thresh = 0)!
    0, 7,
    3, 'ROLL', 3, 'ROLL',                                  // PTAIL2, st8
    9, 'ROLL', 9, 'ROLL', 9, 'ROLL',                       // whir_cl'(3) (was 5,6,7 -> +2+2-2=7,8,9! Let's check!)
    // Trace carefully before `0, 7`:
    //   [..., q0(7), cl0(6), cl1(5), cl2(4), a1(3), fp(2), P2(1), st8(0)]
    //   After push 0, 7: P2=3, st8=2, cl0=8, cl1=7, cl2=6!
    //   After `3 ROLL` (P2): st8=3, cl0=8, cl1=7, cl2=6!
    //   After `3 ROLL` (st8): cl0=8, cl1=7, cl2=6!
    //   So `8 ROLL 8 ROLL 8 ROLL` pulls cl0, cl1, cl2!
  );
  // Fix 9 -> 8 right now:
  ops.splice(ops.length - 6, 6, 8, 'ROLL', 8, 'ROLL', 8, 'ROLL');
  ops.push(
    FN.SC_DEG2, 'INVOKE',                                  // [..., q0_blob, alphas1, fpoly, PTAIL3, st9, whir_cl_end(3), alpha_fin_168B]
    // Check query_pow[1] if > 0 from PTAIL3 (depth 5) and st9 (depth 4):
    ...(queryPow[1] > 0 ? [
      5, 'ROLL', 8, 'SPLIT',                               // [..., fpoly, st9, cl_end(3), af, nonce8B, PTAIL4]
      'SWAP', 6, 'ROLL', 'SWAP', th(queryPow[1]), FN.CHK_POW, 'INVOKE', // [..., fpoly, cl_end(3), af, PTAIL4, st10]
    ] : [
      5, 'ROLL', 5, 'ROLL',                                // [..., fpoly, cl_end(3), af, PTAIL3, st9]
    ]),
    // Verify PTAIL is now empty!
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    // Squeeze sorted Q1 indices (16 queries, mask1 = 2^20):
    16, 1 << 20, FN.SQZ_Q_SORTED, 'INVOKE', 'NIP',         // [..., fpoly, cl_end(3), af, q1_blob]
    // Stack now (bottom -> top):
    //   NF, CTXB, PV0, PV1, PW0, PW1, SHARED, rt0, r_zc, r_prime, alphas0, rt1, q0_blob, alphas1, fpoly, cl_end(3), af, q1_blob
    //   alt (bot -> top): [betaB, gammaB, etaB, z_oodB, gamma1B]
  );

  // 11. Verify SHARED_STATE == rt0 || alphas0 || gamma1 || alphas1 || af || rt1 || len(q0) || q0 || len(q1) || q1!
  //     Current depths from top:
  //       0=q1_blob, 1=af, 2..4=cl_end, 5=fpoly, 6=alphas1, 7=q0_blob, 8=rt1, 9=alphas0,
  //       10=r_prime, 11=r_zc, 12=rt0, 13=SHARED, 14=PW1, 15=PW0, 16=PV1, 17=PV0, 18=CTXB, 19=NF
  ops.push(
    // Build r1_full = alphas1 || af (240B) and z_full = alphas0 || r1_full (360B)!
    6, 'PICK', 2, 'PICK', 'CAT',                           // r1_full (depth +1 -> shift all by 1)
    10, 'PICK', 'OVER', 'CAT',                             // z_full  (depth +2)
    // Pop gamma1B, z_oodB, etaB, gammaB, betaB from altstack (keep z_full, r1_full on stack):
    // First check SHARED_STATE!
    // Depths with r1_full, z_full on top:
    //   0=z_full, 1=r1_full, 2=q1, 3=af, 4..6=cl_end, 7=fp, 8=a1, 9=q0, 10=rt1, 11=a0, 12=rp, 13=rzc, 14=rt0, 15=SHARED
    14, 'PICK', 12, 'PICK', 'CAT',                         // rt0 || a0
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'CAT',            // || gamma1B
    2, 'PICK', 'CAT',                                      // || r1_full
    11, 'PICK', 'CAT',                                     // || rt1
    10, 'PICK', 'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 1, 'NUM2BIN', 'SWAP', 'CAT', 'CAT', // || u8(u0) || q0
    3, 'PICK', 'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 1, 'NUM2BIN', 'SWAP', 'CAT', 'CAT',  // || u8(u1) || q1
    16, 'PICK', 'EQUALVERIFY',                             // == SHARED!
  );

  // 12. Final Sumcheck Terminal Check: cl_end == (EVAL_W0 + gamma1*EVAL_EQ_POW10_EF(z_ood, r1_full) + PW0 + PW1) * EVAL_FINAL_MLE(fpoly, af)!
  //     Depths right now:
  //       0=z_full, 1=r1_full, 2=q1, 3=af, 4..6=cl_end, 7=fp, 8=a1, 9=q0, 10=rt1, 11=a0,
  //       12=rp, 13=rzc, 14=rt0, 15=SHARED, 16=PW1, 17=PW0
  //     alt (top -> bot): [gamma1B, z_oodB, etaB, gammaB, betaB]
  ops.push(
    // Compute ood_w = gamma1 * EVAL_EQ_POW10_EF(z_ood, r1_full) -> stash 24B!
    'FROMALTSTACK', 'FROMALTSTACK',                        // [..., r1_full, z_full, gamma1B, z_oodB]
    FN.UNP_EF, 'INVOKE', 5, 'PICK', FN.EVAL_EQ_POW10_EF, 'INVOKE', // [..., r1_full, z_full, gamma1B, eq_ood(3)]
    3, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // [..., z_full, r1_full, ood_w(3)]
    // Add PW0 (depth 20) + PW1 (depth 19):
    // Wait: before pushing ood_w(3), PW1 was 16, PW0 was 17. Now +3 -> PW1=19, PW0=20!
    19, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    20, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',    // [..., z_full, r1_full, (ood_w+PW0+PW1)(3)]
    // Compute EVAL_W0(z_full, r_zc, r_prime, gammaB, betaB, etaB):
    // alt (top -> bot): [etaB, gammaB, betaB]
    // Depths: 0..2=part, 3=z_full, 4=r1_full, ..., 15=rp, 16=rzc
    3, 'PICK', 17, 'PICK', 17, 'PICK',                     // z_full, r_zc, r_prime
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',        // etaB, gammaB, betaB -> reorder to [gammaB, betaB, etaB]!
    'ROT',                                                 // [gammaB, betaB, etaB] (check: [eta, gam, bet] -> ROT -> [gam, bet, eta]! EXACT!)
    FN.EVAL_W0, 'INVOKE',                                  // [..., part(3), w0(3)]
    FN.ADDE, 'INVOKE',                                     // [..., z_full, r1_full, w1(3)]
    // Compute EVAL_FINAL_MLE(fpoly, af):
    // Depths: 0..2=w1, 3=z_full, 4=r1_full, 5=q1, 6=af, 7..9=cl_end, 10=fpoly
    10, 'PICK', 7, 'PICK', FN.EVAL_FINAL_MLE, 'INVOKE',    // [..., w1(3), f_fin(3)]
    FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',                 // [..., exp_endB] (cl_end at depths 7,6,5? Check: 0=exp, 1=z, 2=r1, 3=q1, 4=af, 5..7=cl_end!)
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Clean stack and return 1!
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  );
  return asm(...ops);
}

const headScript = buildHeadBody(vec.foldPow, vec.queryPow);
console.log(`HEAD role script size: ${headScript.length} B | ALL_DEFS: ${ALL_DEFS.length} B`);

const lock = asm({raw: ALL_DEFS}, {raw: headScript});
const unlock = asm(
  NF_BYTES, CTX_BYTES, parsed.proofHead, parsed.proofTail,
  p0.pvBytes, p1.pvBytes, p0.pwBytes, p1.pwBytes, wantShared,
);
const r = evaluate('looseCons', lock, unlock);
const headUnlockEst = NF_BYTES.length + parsed.proofHead.length + parsed.proofTail.length + wantShared.length + 24;
const headBud = (41 + headUnlockEst) * 800;
console.log(`HEAD RESULT: accepted=${r.accepted} err=${r.error}`);
console.log(`  opCost=${r.opCost} / ${headBud} (${(100 * r.opCost / headBud).toFixed(1)}%) | instr=${r.instr} | arith=${r.arith} | pushed=${r.pushed} | iters=${r.iters} / ${Math.floor((41 + headUnlockEst) / 2)}`);
if (!r.accepted) process.exit(1);
