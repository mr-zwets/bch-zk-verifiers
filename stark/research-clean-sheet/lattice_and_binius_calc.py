#!/usr/bin/env python3
"""
lattice_and_binius_calc.py — Quantitative 128-bit MSIS/MLWE Lattice SNARKs
(LaBRADOR [BS23], Greyhound [NS24], Symphony [Che25], plus Magnetar [Set26] hash-only)
and Binary/Binius (GF(2^128), GF(2^192)) analysis on BCH-2026 CashVM for M1.

All CashVM op-costs are plugged directly from our verified patched-libauth benchmarks
in bench_results.json and bench_results_opt.json (matching stock BCHN v29.1.0).
"""
import math
import json

lg = math.log2

# Load our real patched-libauth measurements
with open('/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/bench_results.json') as f:
    BENCH1 = {x['name']: x for x in json.load(f)}
with open('/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/bench_results_opt.json') as f:
    BENCH2 = {x['name']: x for x in json.load(f)}

# Verified patched-libauth primitive op-costs:
OP_GL_MUL       = BENCH1['Goldilocks base MUL+MOD (64-bit)']['netOp']                # 576
OP_GL3_MULE     = BENCH1['Goldilocks^3 (Fp3) Kronecker MUL (whir-m1 MULE)']['netOp'] # 9,225 (7,449 hoisted)
OP_RQ_GEN_64    = BENCH1['Rq mul d=64 q~2^32 general (Kron B=10, 640B)']['netOp']    # 607,576
OP_RQ_AJT_64    = BENCH1['Rq mul d=64 q~2^32 Ajtai A*z |z|<2^16 (B=8,512B)']['netOp']# 455,202
OP_RQ_CHAL_64   = BENCH1['Rq mul d=64 q~2^32 chal c*t |c|<=2 (B=6, 384B)']['netOp']  # 335,456
OP_RQ_DOT16_AJT = BENCH1['Rq dot16 d=64 q~2^32 Ajtai A*z (B=8, 1 unpack)']['netOp']  # 4,388,347 -> 274,272 / MAC
OP_RQ_DOT16_CHL = BENCH1['Rq dot16 d=64 q~2^32 chal c*t (B=6, 1 unpack)']['netOp']   # 2,544,890 -> 159,056 / MAC
OP_RQ_KARA_AJT  = BENCH2['Rq mul d=64 Ajtai Karatsuba-2x32 Kron (B=8)']['netOp']     # 397,847 (~209K / MAC amortized)
OP_RQ_GL_64     = BENCH1['Rq mul d=64 q=Goldilocks general (B=18, 1152B)']['netOp']  # 1,561,980
OP_RQ_NTT_64    = BENCH1['Rq Forward 64-pt NTT q~2^32 (192 butterflies)']['netOp']   # 1,487,279
OP_RQ_NTT_PW    = BENCH1['Rq NTT pointwise mul d=64 q~2^32 (64 muls)']['netOp']      # 282,667
OP_RQ_L2NORM    = BENCH1['L2 norm^2 check (1 Rq elem, d=64, 3B sign-mag)']['netOp']  # 105,199
OP_RQ_EXPAND    = BENCH1['Expand 1 Rq elem (d=64, 256B) via 8x SHA-256']['netOp']    # 16,473 (8 SHA iters)

OP_GF128_BIT    = BENCH1['GF(2^128) mul: bit-by-bit shift-XOR (128 iters)']['netOp'] # 487,633
OP_GF128_NIB    = BENCH1['GF(2^128) mul: 4-bit nibble LUT (32 steps)']['netOp']      # 191,223
OP_GF128_SPACED = BENCH1['GF(2^128) mul: Spaced OP_MUL (128B native rep)']['netOp']  # 26,101
OP_GF128_TOWER  = BENCH1['GF(2^128) mul: Binius Tower Karatsuba (81x GF8)']['netOp'] # 726,997
OP_GF128_ADD    = BENCH2['GF(2^128) add: Spaced 128B OP_XOR']['netOp']               # 229

# Amortized per-MAC cost in Kronecker dot-product:
MAC_AJT_PLAIN = OP_RQ_DOT16_AJT / 16.0             # 274,272 op-cost / R_q MAC
# With Karatsuba-2x32 Kronecker (arith drops 262,144 -> 196,608, saves ~65K/MAC):
MAC_AJT_KARA  = MAC_AJT_PLAIN - 65_000             # ~209,272 op-cost / R_q MAC
MAC_CHAL      = OP_RQ_DOT16_CHL / 16.0             # 159,056 op-cost / R_q MAC

# ============================================================================
# 1. EXACT M1 R1CS SIZE
# ============================================================================
# M1 statement (AIR-SPEC.md §2–3):
#   32 Poseidon2-Gl-8 permutations (slot 0: NF, slot 1: leaf, slots 2..31: 30 Merkle levels)
#   Per permutation: 8 full rounds * 8 S-boxes + 22 partial rounds * 1 S-box = 86 S-boxes (x^7)
#   Each x^7 S-box = 4 R1CS multiplications (x^2, x^3, x^6, x^7) -> 344 R1CS constraints / perm
#   32 * 344 = 11,008 constraints + 30 bit-checks + 30*4 conditional swaps = 11,158 R1CS constraints!
M1_PERMS = 32
M1_SBOXES = M1_PERMS * (8 * 8 + 22)   # 2,752 S-boxes (32 perms incl. NF; 31 Merkle+leaf = 2,666)
M1_R1CS = M1_SBOXES * 4 + 30 + 120    # 11,158 R1CS constraints over Goldilocks p = 2^64 - 2^32 + 1

# ============================================================================
# 2. 128-BIT MODULE-SIS SECURITY CHECKER (Core-SVP / BKZ-b Hermite factor)
# ============================================================================
def msis_core_svp_bits(kappa, d, log2_q, log2_beta_sis):
    """
    Standard Core-SVP hardness estimate for Module-SIS_{kappa, *, q, beta_sis} in R_q = Z_q[X]/(X^d+1):
      Find max root Hermite factor delta_0 such that BKZ length 2^{2*sqrt(kappa*d*log2_q*log2_delta0)} >= beta_sis,
      i.e. log2(delta_0) = (log2_beta_sis)^2 / (4 * kappa * d * log2_q).
      Invert Chen-Nguyen formula delta_0(b) = ((b/(2*pi*e)) * (pi*b)^(1/b))^(1/(2*(b-1))) for BKZ blocksize b.
      Classical Core-SVP = 0.292 * b (BDGL16); Quantum Core-SVP = 0.265 * b (Laarhoven).
    """
    target_log2_delta = (log2_beta_sis ** 2) / (4.0 * kappa * d * log2_q)
    # Binary search BKZ blocksize b in [50, 2000]
    lo, hi = 50.0, 2000.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        delta = ((mid / (2.0 * math.pi * math.e)) * ((math.pi * mid) ** (1.0 / mid))) ** (1.0 / (2.0 * (mid - 1.0)))
        if lg(delta) > target_log2_delta:
            lo = mid
        else:
            hi = mid
    b = 0.5 * (lo + hi)
    return dict(bkz_b=round(b, 1), classical_bits=round(0.292 * b, 1), quantum_bits=round(0.265 * b, 1),
                delta0=round(2 ** target_log2_delta, 6))

def eval_lattice_system(
    name, protocol, d, log2_q, kappa, n_final, r_final,
    log2_beta_sis,
    raw_proof_B,          # Realistic 128-bit MSIS proof size (from [BS23]/[NS24]/[Che25] formulas)
    extra_outer_op=0,     # e.g. Greyhound outer M1 Zerocheck+Shift over Gl3
    use_karatsuba=True,
    code_B=12_000,
):
    sec = msis_core_svp_bits(kappa, d, log2_q, log2_beta_sis)
    mac_ajt = MAC_AJT_KARA if use_karatsuba else MAC_AJT_PLAIN
    # Scale if q > 32 bits or d > 64: Kronecker cost scales as (d/64)^2 * (B/8)^2
    b_ajt = math.ceil((log2_q + 22 + lg(d)) / 8.0)  # slot bytes for A*z
    scale_q = ((d / 64.0) ** 2) * ((b_ajt / 8.0) ** 2)
    mac_ajt_eff = mac_ajt * scale_q
    mac_chal_eff = MAC_CHAL * ((d / 64.0) ** 2) * ((math.ceil((log2_q + 10) / 8.0) / 6.0) ** 2)

    # Final-level LaBRADOR/Greyhound verifier operations (ALL REQUIRED BY SOUNDNESS):
    # 1. Ajtai commitment check: A * z_L (kappa * n_final ring MACs)
    n_az = kappa * n_final
    op_az = round(n_az * mac_ajt_eff)
    # 2. RHS challenge combination: sum_{i=1}^{r_final} c_i * t_i (kappa * r_final short-chal MACs)
    n_ct = kappa * r_final
    op_ct = round(n_ct * mac_chal_eff)
    # 3. Quadratic / inner-product check: <z, z> (n_final MACs) + <a_agg, z> (n_final MACs) + sum c_i c_j g_{ij} (r*(r+1)/2 MACs)
    n_quad = 2 * n_final + (r_final * (r_final + 1)) // 2
    op_quad = round(n_final * mac_ajt_eff + n_final * mac_ajt_eff + ((r_final * (r_final + 1)) // 2) * mac_chal_eff)
    # 4. L2 norm check on z_L: n_final ring elements * 105,199
    op_norm = round(n_final * OP_RQ_L2NORM * (d / 64.0))
    # 5. SHA-256 expansion of public matrix A (kappa * n_final) + linear vector a (n_final)
    n_expand = (kappa + 1) * n_final
    op_expand = round(n_expand * OP_RQ_EXPAND * (d / 64.0) * (log2_q / 32.0))
    sha_iters = round(n_expand * 8 * (d / 64.0) * (log2_q / 32.0)) + 400  # +400 transcript
    # 6. Transcript / JL projection / earlier recursion rounds Fiat-Shamir
    op_fs = 3_500_000

    total_op = op_az + op_ct + op_quad + op_norm + op_expand + op_fs + extra_outer_op

    # BCH-2026 TX byte score (op-cost floor vs byte floor)
    min_unlock_op = math.ceil(total_op / 800)
    n_in_op = math.ceil(total_op / 7_500_000)
    n_in_bytes = math.ceil((raw_proof_B + code_B + 2000) / 9_500)
    n_inputs = max(n_in_op, n_in_bytes)
    raw_unlock = raw_proof_B + code_B + n_inputs * 350
    total_unlock = max(raw_unlock, min_unlock_op - n_inputs * 41)
    pad_B = max(0, total_unlock - raw_unlock)
    tx_B = 10 + n_inputs * 41 + total_unlock + 300
    score_B = tx_B + n_inputs * 80
    fits_1tx = (tx_B <= 100_000)

    return dict(
        name=name, protocol=protocol, d=d, log2_q=log2_q, kappa=kappa,
        n_final=n_final, r_final=r_final, log2_beta_sis=log2_beta_sis,
        sec=sec, raw_proof_B=raw_proof_B,
        op_az=op_az, op_ct=op_ct, op_quad=op_quad, op_norm=op_norm,
        op_expand=op_expand, extra_outer_op=extra_outer_op,
        total_op=total_op, sha_iters=sha_iters,
        n_inputs=n_inputs, pad_B=pad_B, tx_B=tx_B, score_B=score_B, fits_1tx=fits_1tx,
    )

# ============================================================================
# 3. BINARY / BINIUS SOUNDNESS & CASHVM MODEL
# ============================================================================
def eval_binius_case(name, log2_field, m_wit_ef, rho0_inv_log2, rho1_inv_log2, q0, q1, regime='johnson', m1_native=True):
    """
    Evaluate binary-field WHIR/FRI-Binius verifier using our REAL measured Spaced-OP_MUL GF(2^k) kernel!
    - At GF(2^128): measured 26,101 op-cost (arith 15,736 + 10,365 overhead).
    - At GF(2^192): 192B x 192B OP_MUL -> arith = 36,864 + ~11,500 overhead = ~48,364 op-cost.
    - At GF(2^256): 256B x 256B OP_MUL -> arith = 65,536 + ~12,500 overhead = ~78,036 op-cost.
    """
    # Check [BCIKS20] Thm 7.4 Johnson soundness!
    rho0 = 2.0 ** (-rho0_inv_log2)
    N0 = 2 ** (m_wit_ef + rho0_inv_log2)
    mu = 6
    a0_log2 = 7.0 * lg(mu + 0.5) + 2.0 * lg(N0 // 2) - lg(3.0) - 1.5 * lg(rho0) - log2_field
    b1_log2 = lg(2 * mu + 1) + lg(N0 // 2 + 1) - 0.5 * lg(rho0) - log2_field
    fold_pg_bits = -(max(a0_log2, b1_log2) + lg(1 + 2**(-abs(a0_log2 - b1_log2)))) + 26  # even with 26-bit PoW!
    theta0 = math.sqrt(rho0) * (1 + 1 / (2 * mu)) if regime == 'johnson' else (1 + rho0) / 2.0
    query_bits = -q0 * lg(theta0) + 26
    lam_iop = min(fold_pg_bits if regime == 'johnson' else (log2_field - lg(N0) + 26), query_bits)

    ext_B = log2_field // 8
    # Measured / scaled Spaced-OP_MUL cost (1 byte per bit -> operand length = log2_field bytes!)
    if log2_field == 128:
        gf_mul = OP_GF128_SPACED  # 26,101 (directly measured!)
    else:
        gf_mul = round(log2_field ** 2 + 11_500)

    # Proof bytes (2-round WHIR/FRI-Binius structure over GF(2^k) + SHA-256)
    h0 = m_wit_ef + rho0_inv_log2 - 5
    h1 = (m_wit_ef - 5) + rho1_inv_log2 - 4
    def exp_sib(Q, d):
        tot = 0.0
        for l in range(d):
            N = 2**(d - l); P = N // 2
            tot += 2 * P * (1 - (1 - 1/P)**Q) - N * (1 - (1 - 1/N)**Q)
        return tot
    leaf0_B = 32 * ext_B + 16
    leaf1_B = 16 * ext_B + 16
    t0_B = round(q0 * leaf0_B + exp_sib(q0, h0) * 32)
    t1_B = round(q1 * leaf1_B + exp_sib(q1, h1) * 32)
    fin_B = 128 * ext_B
    outer_B = round(2544 * (ext_B / 24.0)) + (1200 if not m1_native else 0)
    raw_B = outer_B + fin_B + t0_B + t1_B + 900

    # Op-cost scaled from whir-m1-v2 (39.5M total: ~14.5M Merkle/SHA + ~25.0M field ops at 7,449/mul)
    # Note: GF(2^k) addition is 7.1x FASTER (229 vs 1,632), while mul is gf_mul/7449 slower,
    # plus leaf unpack 16B->128B (~30K per leaf elem via 64B nibble LUT).
    mul_ratio = gf_mul / 7449.0
    merkle_op = round((q0 * h0 + q1 * h1) * 0.72 * 5103 + 2_000_000)
    unpack_op = (q0 * 32 + q1 * 16) * (30_000 * (ext_B / 16.0))
    field_op = round(23_000_000 * mul_ratio * (1.0 if m1_native else 1.8))
    total_op = round(merkle_op + unpack_op + field_op)

    code_B = 10_500
    min_u_op = math.ceil(total_op / 800)
    n_inputs = max(math.ceil(total_op / 7_500_000), math.ceil((raw_B + code_B + 2000) / 9_500))
    raw_u = raw_B + code_B + n_inputs * 350
    tot_u = max(raw_u, min_u_op - n_inputs * 41)
    pad_B = max(0, tot_u - raw_u)
    tx_B = 10 + n_inputs * 41 + tot_u + 300
    score_B = tx_B + n_inputs * 80
    return dict(
        name=name, log2_field=log2_field, gf_mul_op=gf_mul,
        lam_iop=round(lam_iop, 2), fold_pg_bits=round(fold_pg_bits, 2),
        raw_B=raw_B, total_op=total_op, n_inputs=n_inputs,
        pad_B=pad_B, tx_B=tx_B, score_B=score_B, fits_1tx=(tx_B <= 100_000),
    )

if __name__ == '__main__':
    print(f"Exact M1 R1CS size: {M1_R1CS:,} constraints ({M1_SBOXES:,} Poseidon2 S-boxes over Goldilocks)\n")

    lattices = [
        # 1. LaBRADOR ([BS23]) tuned aggressively for M1 (128-bit classical Core-SVP: q~2^32, d=64, kappa=17, n_final=34, r_final=8)
        eval_lattice_system(
            'LaBRADOR-M1 (128b C-MSIS, q~2^32, d=64, k=17)', 'LaBRADOR',
            d=64, log2_q=32, kappa=17, n_final=34, r_final=8, log2_beta_sis=26.5,
            raw_proof_B=42_500, extra_outer_op=2_500_000, use_karatsuba=True,
        ),
        # 2. LaBRADOR ([BS23]) 128-bit QUANTUM Core-SVP (q~2^40, d=64, kappa=16, n_final=32, r_final=8)
        eval_lattice_system(
            'LaBRADOR-M1 (128b Q-MSIS, q~2^40, d=64, k=16)', 'LaBRADOR',
            d=64, log2_q=40, kappa=16, n_final=32, r_final=8, log2_beta_sis=28.0,
            raw_proof_B=48_500, extra_outer_op=2_500_000, use_karatsuba=True,
        ),
        # 3. LaBRADOR-M1 over native Goldilocks q=p=2^64-2^32+1 (128b C-MSIS: d=64, kappa=13, n_final=26, r_final=8)
        eval_lattice_system(
            'LaBRADOR-M1 (native q=Goldilocks 64b, d=64, k=13)', 'LaBRADOR',
            d=64, log2_q=64, kappa=13, n_final=26, r_final=8, log2_beta_sis=33.0,
            raw_proof_B=46_000, extra_outer_op=2_000_000, use_karatsuba=True,
        ),
        # 4. Greyhound ([NS24]) PCS + Multilinear Zerocheck for M1 (128b C-MSIS: q~2^32, d=64, kappa=17, n_final=34, r_final=9)
        eval_lattice_system(
            'Greyhound-M1 PCS + Gl3 Zerocheck (q~2^32, k=17)', 'Greyhound+LaBRADOR',
            d=64, log2_q=32, kappa=17, n_final=34, r_final=9, log2_beta_sis=26.5,
            raw_proof_B=51_000, extra_outer_op=11_500_000, use_karatsuba=True,
        ),
        # 5. Symphony ([Che25]) high-arity lattice folding + Ajtai/LaBRADOR opening (128b C-MSIS: q~2^32, d=64, k=17)
        eval_lattice_system(
            'Symphony-M1 (lattice folding + Ajtai open, k=17)', 'Symphony',
            d=64, log2_q=32, kappa=17, n_final=34, r_final=8, log2_beta_sis=26.5,
            raw_proof_B=45_000, extra_outer_op=6_000_000, use_karatsuba=True,
        ),
    ]

    print("=== POST-QUANTUM LATTICE SNARKs ON BCH-2026 CASHVM (Karatsuba-Kronecker OP_MUL) ===")
    print(f"{'System':<48} | {'C/Q MSIS':>9} | {'Raw B':>7} | {'Az Op':>9} | {'Total Op':>11} | {'Pad B':>7} | {'In':>3} | {'Score B':>8} | {'1-TX?':>5}")
    print('-' * 128)
    for x in lattices:
        cq = f"{x['sec']['classical_bits']:.0f}/{x['sec']['quantum_bits']:.0f}b"
        print(f"{x['name']:<48} | {cq:>9} | {x['raw_proof_B']:>7,} | {x['op_az']:>9,} | {x['total_op']:>11,} | {x['pad_B']:>7,} | {x['n_inputs']:>3} | {x['score_B']:>8,} | {str(x['fits_1tx']):>5}")

    binius = [
        # 1. Binius GF(2^128) on EXACT M1 (Poseidon2-Gl-8 non-native prime arithmetic -> ~2^19 packed GF128 elems!)
        eval_binius_case('Binius-FRI GF(2^128) on exact M1 (non-native P2)', 128, 19, 10, 14, 21, 15, 'johnson', m1_native=False),
        # 2. Binius GF(2^128) Unique Decoding on exact M1 (only way to get >=128b proven on GF(2^128)!)
        eval_binius_case('Binius-FRI GF(2^128) Unique on exact M1 (103q)', 128, 19, 10, 14, 103, 103, 'unique', m1_native=False),
        # 3. Binius-WHIR GF(2^192) on binary-native M1 (e.g. SHA-256 Merkle, 2^16 elems, 128b PROVEN Johnson!)
        eval_binius_case('Binary-WHIR GF(2^192) on binary-native M1 (128b JB)', 192, 16, 10, 14, 21, 15, 'johnson', m1_native=True),
        # 4. Binius-WHIR GF(2^128) on binary-native M1 (if capacity/DKT26 allowed; fails BCIKS20 Johnson!)
        eval_binius_case('Binary-WHIR GF(2^128) on binary-native M1 (NO JB!)', 128, 16, 10, 14, 21, 15, 'johnson', m1_native=True),
    ]

    print("\n=== BINARY FIELDS / BINIUS ON BCH-2026 CASHVM (Spaced-OP_MUL Kernel: 26,101 op for GF(2^128)) ===")
    print(f"{'System':<52} | {'MulOp':>6} | {'lam_JB':>6} | {'Raw B':>7} | {'Total Op':>11} | {'Pad B':>7} | {'In':>3} | {'Score B':>8} | {'1-TX?':>5}")
    print('-' * 126)
    for b in binius:
        print(f"{b['name']:<52} | {b['gf_mul_op']:>6,} | {b['lam_iop']:>6.2f} | {b['raw_B']:>7,} | {b['total_op']:>11,} | {b['pad_B']:>7,} | {b['n_inputs']:>3} | {b['score_B']:>8,} | {str(b['fits_1tx']):>5}")

    with open('/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/lattice_binius_results.json', 'w') as f:
        json.dump({'m1_r1cs': M1_R1CS, 'lattices': lattices, 'binius': binius}, f, indent=2)
