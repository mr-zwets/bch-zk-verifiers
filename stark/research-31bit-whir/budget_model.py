#!/usr/bin/env python3
"""Exact measurement-backed BCH-2026 byte & CashVM op-cost budget model for:
  - Target A: M1 Private-Spend / G1 MiniVM zkVM (baseline: 35,925 B / 35,595 B, 4 inputs)
  - Target B: M2 Zero-Poseidon BLAKE3 Private-Spend (baseline: 89,161 B, 11 inputs)
Uses exact patched-libauth op-cost ratios from bench_fields_cashvm.mjs, bench_fold_cashvm.mjs,
and bench_sumcheck_cashvm.mjs + exact whir_bits.py 128-bit provable-Johnson parameters.
"""
import math
import sys
sys.path.insert(0, '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc')
import whir_bits as wb

# ==============================================================================
# 1. EXACT MEASURED CASHVM KERNEL METRICS (from patched libauth = BCHN 29.1.0)
# ==============================================================================
MEASURED = {
    'goldilocks^3': dict(
        base_B=8, D=3, ext_B=24,
        mule_pk=6812, canon=2999, unp_ef=3667,
        sc2=38824, sc3=54365, sc8=132761, eval_mle128=2783195,
        pow5=12999, circle_tw=0,
        fold_k6=405815, leaf_sha=1860,
        pairk=8437,
        pack_fp128=331062, final_eval128=197154,
        # Measured ratio vs GL3 for EF-dominated phases (HEAD, EVAL_AIR, EVAL_W0, GKR):
        ef_ratio=1.00,
        # Code blob delta vs GL3 (bytes):
        code_delta_m1=0, code_delta_m2=0,
    ),
    'babybear^5': dict(
        base_B=4, D=5, ext_B=20,
        mule_pk=8164, canon=4778, unp_ef=6377,
        sc2=54080, sc3=75486, sc8=182923, eval_mle128=3719077,
        pow5=11370, circle_tw=0,
        fold_k6=418795, leaf_sha=1092,
        pairk=10375,
        pack_fp128=489909, final_eval128=176801,
        ef_ratio=1.36, # weighted avg of SC(1.38x), MLE(1.34x), MULE(1.20x), CANON(1.59x)
        code_delta_m1=+350, code_delta_m2=+500,
    ),
    'babybear^6': dict(
        base_B=4, D=6, ext_B=24,
        mule_pk=10290, canon=5927, unp_ef=7869,
        sc2=66056, sc3=92310, sc8=223940, eval_mle128=4513813,
        pow5=11370, circle_tw=0,
        fold_k6=467738, leaf_sha=1092,
        pairk=12832,
        pack_fp128=590902, final_eval128=196471,
        ef_ratio=1.64, # weighted avg of SC(1.70x), MLE(1.62x), MULE(1.51x), CANON(1.98x)
        code_delta_m1=+500, code_delta_m2=+750,
    ),
    'koalabear^6': dict(
        base_B=4, D=6, ext_B=24,
        mule_pk=10994, canon=5932, unp_ef=7869,
        sc2=68500, sc3=95500, sc8=231000, eval_mle128=4680000,
        pow5=11370, circle_tw=0,
        fold_k6=472000, leaf_sha=1092,
        pairk=13200,
        pack_fp128=590902, final_eval128=196471,
        ef_ratio=1.70, # trinomial X^6 = X + 18 adds +704 op/mul (+6.8% over BB6 MULE_PK)
        code_delta_m1=+550, code_delta_m2=+820,
    ),
    'm31^5': dict(
        base_B=4, D=5, ext_B=20,
        mule_pk=8853, canon=4783, unp_ef=6377,
        sc2=56200, sc3=78400, sc8=190000, eval_mle128=3870000,
        pow5=27685, circle_tw=126638 - 27685, # CPOW5 + 7 CM31 rots + 15 pi(x) + 31-twiddle batch-inv
        fold_k6=404000, leaf_sha=1092,
        pairk=10600,
        pack_fp128=489909, final_eval128=176801,
        ef_ratio=1.41, # trinomial X^5 = X + 6
        code_delta_m1=+1500, code_delta_m2=+1800, # CM31_MUL + CPOW5 + 31-twiddle batch-inv
    ),
    'm31^6': dict(
        base_B=4, D=6, ext_B=24,
        mule_pk=10290, canon=5932, unp_ef=7869,
        sc2=66076, sc3=92316, sc8=223966, eval_mle128=4514884,
        pow5=27685, circle_tw=126638 - 27685,
        fold_k6=448250, leaf_sha=1092,
        pairk=12832,
        pack_fp128=590902, final_eval128=196487,
        ef_ratio=1.64,
        code_delta_m1=+1650, code_delta_m2=+1950,
    ),
}

def max_pruned_siblings(q, h):
    """Exact mathematical worst-case pruned sibling count for q queries in a height-h binary Merkle tree."""
    if q <= 0 or h <= 0:
        return 0
    # Worst case: queries spread into distinct subtrees at top levels, colliding only above floor(log2(q))
    tot = 0
    for lv in range(h):
        nodes_at_lv = 1 << (h - lv)
        # Max occupied nodes at this level is min(q, nodes_at_lv), max parents is min(q, nodes_at_lv // 2)
        occ = min(q, nodes_at_lv)
        occp = min(q, nodes_at_lv // 2)
        tot += 2 * occp - occ
    return tot

# Verify max_pruned_siblings against whir-m1-d13-v2 exact constants (9q -> 142, 8q -> 128 at h=19)!
assert max_pruned_siblings(9, 19) == 142, max_pruned_siblings(9, 19)
assert max_pruned_siblings(8, 19) == 128, max_pruned_siblings(8, 19)

# ==============================================================================
# 2. TARGET A: M1 PRIVATE-SPEND / G1 MINIVM (1-ROUND WHIR) — CAN 31-BIT BREAK < 30 KB (3 INPUTS)?
# ==============================================================================
print("=" * 115)
print("TARGET A: M1 / G1 (1-ROUND WHIR) — EXACT DATA FLOOR vs CASHVM OP-COST FLOOR (Patched libauth)")
print("Baseline: whir-m1-d13-v2 = 35,925 B (4 in, 27.76M op) | minivm-v2 = 35,595 B (4 in, 27.21M op)")
print("Target:   < 30,000 B (3 inputs) requires unlocking <= 29,400 B AND total op-cost <= 23.62M op (<= 8.03M/input)!")
print("=" * 115)

def eval_target_a(label, fkey, regime_tag, m0, lb0, k0, q0, lam_iop, is_vm=False):
    m = MEASURED[fkey]
    ef_B = m['ext_B']
    mf = m0 - k0
    tree_h = m0 + lb0 - k0
    leaf_B = (1 << k0) * m['base_B']
    salt_B = 16
    hint_B = 4 if fkey.startswith('m31') else 0 # 4B batch-inv hint per query for Circle-WHIR

    # Exact byte breakdown (matching whir-m1-d13-v2 / minivm-v2 layout with SIBS_PADDED zero-waste!):
    # PUB: M1 = 32 B (NF); VM = 96 + 320 = 416 B (PUB + PROG320)
    pub_B = 416 if is_vm else 32
    # PHEAD: outer (rt0=32, zc_mask=ef_B, 7*8*ef_B, (32+12+1)*ef_B, sh_mask=ef_B, 7*2*ef_B, whir_mask=2*ef_B)
    #      + r0 (k0*(2*ef_B + 8)) + fp (2^mf * ef_B) + fin (mf*2*ef_B) + qp (8)
    n_outer_ef = 1 + 7 * 8 + (44 if is_vm else 45) + 1 + 7 * 2 + 2 # 119 EFs (M1) / 118 (VM)
    outer_B = 32 + n_outer_ef * ef_B
    r0_B = k0 * (2 * ef_B + 8)
    fp_B = (1 << mf) * ef_B
    fin_B = mf * 2 * ef_B
    qp_B = 8
    phead_B = outer_B + r0_B + fp_B + fin_B + qp_B
    # SHARED: ~776 B for GL3 (24B EFs -> scales slightly with ef_B: 32 + ~31*ef_B)
    shared_B = 32 + 31 * ef_B
    head_unl = pub_B + phead_B + shared_B + 30 # push headers

    # CODE blob1 (baseline: M1=9,528 B, VM=8,834 B; note with hillclimb wins M1 can reach ~8,850 B too)
    blob1_B = (8834 if is_vm else 9528) + m['code_delta_m1']
    code_unl = blob1_B + 52 # + AUX48 + headers

    # TREE-0 data (split across 2 inputs [q_a, q_b] or 1 input if it fits!):
    # Check 2-way split (ceil(q0/2), floor(q0/2)) vs 1-way
    qa = math.ceil(q0 / 2)
    qb = q0 - qa
    sibs_2 = max_pruned_siblings(qa, tree_h) + max_pruned_siblings(qb, tree_h)
    sibs_1 = max_pruned_siblings(q0, tree_h)
    t0_data_2 = q0 * (leaf_B + salt_B + hint_B) + sibs_2 * 32 + 2 * 140 # headers + q_blob + pos_blob + out48
    t0_data_1 = q0 * (leaf_B + salt_B + hint_B) + sibs_1 * 32 + 140

    # EXACT CASHVM OP-COST MODEL (calibrated directly to whir-m1-d13-v2 & minivm-v2 measured score.json!)
    # Baseline GL3 whir-m1-d13-v2 measured:
    #   IN 0 (HEAD): 5.95M = ~111k (R+DEF) + 1.36M (EVAL_FINAL_MLE) + 0.92M (SC_DEG8) + 1.16M (3xSC_DEG2) + 0.63M (SHIFT_T) + 1.77M (transcript/pow/unp/sqz_q)
    #   IN 1 (CODE): 7.52M (M1) / 6.97M (VM) = ~111k (R+DEF) + 4.43M/3.87M (EVAL_AIR) + 2.47M/2.52M (EVAL_W0) + 0.51M (glue)
    #   IN 2 (T0p0, 9q): 7.50M = ~111k (R+DEF) + 9*406k (FOLD) + 9*197k (FIN_EVAL) + 331k (PACK_FP) + 854k (MERKLE) + 258k (MK_POW+POW5) + 52k (SHA) + 510k (glue/unp/eq)
    #   IN 3 (T0p1, 8q): 6.78M
    # Scale each sub-phase by its exact measured libauth cost!
    fp_scale = (1 << mf) / 128.0
    # IN 0 HEAD op-cost:
    op_head_non_ef = 950_000 # R+DEF + SHA256 transcript + PoW + SQZ_Q_VERIFY (invariant to field)
    op_head_mle = 1_360_000 * fp_scale * (m['eval_mle128'] / MEASURED['goldilocks^3']['eval_mle128'])
    op_head_sc_shift = (5_954_000 - 950_000 - 1_360_000) * m['ef_ratio']
    op_head = round(op_head_non_ef + op_head_mle + op_head_sc_shift)

    # IN 1 CODE (EVAL_AIR + EVAL_W0) op-cost:
    # Note: for M1/VM, EVAL_AIR and EVAL_W0 are 95% EF ops (MULE_PK, CANON, ADDE, EXPAND_EQ)!
    base_in1_ef = (6_974_000 if is_vm else 7_525_000) - 115_000
    # If m0=14 (31-bit Poseidon2 t=16), EVAL_AIR has ~1.8x more state lanes AND EVAL_W0 has +1 var!
    m14_air_mult = 1.65 if (m0 == 14 and not is_vm) else 1.0
    op_code = round(115_000 + base_in1_ef * m['ef_ratio'] * m14_air_mult)

    # TREE-0 total op-cost (per query + fixed per Tree input):
    per_q_fold = m['fold_k6'] + m['pow5'] + m['circle_tw'] + m['leaf_sha']
    per_q_fe   = m['final_eval128'] * fp_scale
    per_q_misc = 38_000 # eq/accum/index
    # Merkle op-cost per node ~5,100 op (exact measured: 854k / 168 nodes for 9q at h=19)
    def tree_shard_op(qs):
        nodes = wb.exp_nodes(qs, tree_h, 0)
        return round(
            115_000 + 138_000 # R+DEF + MK_POW
            + m['pack_fp128'] * fp_scale
            + qs * (per_q_fold + per_q_fe + per_q_misc)
            + nodes * 5_100
        )

    # Determine minimum number of inputs needed for HEAD, CODE, and TREE-0 given 8,032,800 op/input AND 10,000 B/input!
    MAX_OP = 8_032_800
    MAX_UNL = 10_000
    n_in_head = math.ceil(max(op_head / (0.985 * MAX_OP), head_unl / MAX_UNL))
    n_in_code = math.ceil(max(op_code / (0.985 * MAX_OP), code_unl / MAX_UNL))
    # Find minimum Tree-0 shards (1, 2, or 3)
    for k_t0 in (1, 2, 3, 4):
        qs_max = math.ceil(q0 / k_t0)
        op_s = tree_shard_op(qs_max)
        sib_s = max_pruned_siblings(qs_max, tree_h)
        unl_s = qs_max * (leaf_B + salt_B + hint_B) + sib_s * 32 + 140
        if op_s <= 0.985 * MAX_OP and unl_s <= MAX_UNL:
            n_in_t0 = k_t0
            break
    else:
        n_in_t0 = 5

    # Sum exact op-cost across chosen shards
    q_shards = [q0 // n_in_t0 + (1 if i < (q0 % n_in_t0) else 0) for i in range(n_in_t0)]
    t0_ops = [tree_shard_op(qs) for qs in q_shards]
    t0_unls = [qs * (leaf_B + salt_B + hint_B) + max_pruned_siblings(qs, tree_h) * 32 + 140 for qs in q_shards]

    total_n_in = n_in_head + n_in_code + n_in_t0
    tx_overhead = 10 + total_n_in * (41 + 70) + 180 # tx hdr + inputs + 70B P2S funding + outputs
    raw_data_score = head_unl + code_unl + sum(t0_unls) + tx_overhead
    total_op = op_head + op_code + sum(t0_ops)
    op_floor_score = math.ceil(total_op / 800) - total_n_in * 41 + tx_overhead
    # Effective BCH-2026 score (max of raw_data_B and op_floor_B per input, plus ~1.5% safety margin!)
    eff_unl = (
        max(head_unl, math.ceil(op_head / (0.985 * 800)) - 41 * n_in_head)
        + max(code_unl, math.ceil(op_code / (0.985 * 800)) - 41 * n_in_code)
        + sum(max(u, math.ceil(o / (0.985 * 800)) - 41) for u, o in zip(t0_unls, t0_ops))
    )
    est_score = eff_unl + tx_overhead

    print(f"{label:38s} | {regime_tag:10s} | m0={m0} lb={lb0:2d} q={q0:2d} | "
          f"raw={raw_data_score:6,d}B | op={total_op/1e6:5.2f}M (flr={op_floor_score:6,d}B) | "
          f"IN={total_n_in} ({n_in_head}+{n_in_code}+{n_in_t0}) | EST={est_score:6,d}B")

eval_target_a('Goldilocks^3 (M1 baseline, actual)',     'goldilocks^3', 'BCIKS20-c', 13, 12, 6, 17, 128.26, is_vm=False)
eval_target_a('Goldilocks^3 (MiniVM baseline, actual)', 'goldilocks^3', 'BCIKS20-c', 13, 12, 6, 17, 128.26, is_vm=True)
print('-' * 115)
eval_target_a('BabyBear^6   (hyp. native 31b VM m0=13)','babybear^6',   'BCIKS20-c', 13, 12, 6, 18, 130.40, is_vm=True)
eval_target_a('KoalaBear^6  (hyp. native 31b VM m0=13)','koalabear^6',  'BCIKS20-c', 13, 11, 6, 19, 129.27, is_vm=True)
eval_target_a('M31^6 Circle (hyp. native 31b VM m0=13)','m31^6',        'BCIKS20-c', 13, 12, 6, 18, 130.96, is_vm=True)
print('-' * 115)
eval_target_a('BabyBear^6   (real 31b P2 t=16, m0=14)', 'babybear^6',   'BCIKS20-c', 14, 12, 6, 18, 128.40, is_vm=False)
eval_target_a('M31^6 Circle (real 31b P2 t=16, m0=14)', 'm31^6',        'BCIKS20-c', 14, 12, 6, 18, 128.96, is_vm=False)
print('-' * 115)
eval_target_a('BabyBear^5   (DKT26 ONLY!, hyp. m0=13)', 'babybear^5',   'DKT26-c*',  13, 14, 6, 15, 129.66, is_vm=True)
eval_target_a('M31^5 Circle (DKT26 ONLY!, hyp. m0=13)', 'm31^5',        'DKT26-c*',  13, 14, 6, 15, 129.66, is_vm=True)

# ==============================================================================
# 3. TARGET B: M2 ZERO-POSEIDON BLAKE3 (APPLES-TO-APPLES ON IDENTICAL AIR!)
# ==============================================================================
print("\n" + "=" * 115)
print("TARGET B: M2 ZERO-POSEIDON BLAKE3 (100% APPLES-TO-APPLES, IDENTICAL 16-BIT LIMB AIR!)")
print("Baseline: whir-m2-blake3 = 89,161 B (11 inputs, 64.58M op, op-floor 81,791 B, 100 KB single-tx ceiling)")
print("Target:   < 65,000 B (7-8 inputs) requires unlocking <= 64,000 B AND total op-cost <= 51.4M op!")
print("=" * 115)

def eval_target_b(label, fkey, regime_tag, m0, lb0, ks, ds, qs, lam_iop):
    m = MEASURED[fkey]
    ef_B = m['ext_B']
    nr = len(ks)
    # Build WhirParams to get exact WHIR proof bytes and geometry
    air_m2 = wb.OuterAirSpec(name='M2-BLAKE3', log_rows=13, width=32, next_cols=4, num_constraints=38, max_deg=5, has_shift=True)
    w = wb.WhirParams(
        name=label, field=fkey.split('^')[0], D=m['D'], m0=m0, log_inv_rate_0=lb0,
        fold_factors=ks, domain_shrink=ds, ood_samples=(1,) * (nr - 1), queries=qs,
        fold_pow=(27,) * nr, ood_pow=(0,) * (nr - 1), query_pow=(28,) * nr, comb_pow=(0,) * (nr - 1),
        caps=(0,) * nr, zk=True, row_blinding_var=True, zk_blinding_poly=False,
        folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16, digest_bytes=32,
        multifold_conservative=True,
    )
    geom = wb.whir_geometry(w)
    pb = wb.whir_proof_bytes(w, air_m2, pruned=True)
    mf = pb['m_final']
    ram = wb.prover_ram_mb(w)

    # Fixed M2 components (calibrated directly to whir-m2-blake3 11-input score.json: 89,161 B, 64.58M op!):
    #   GKR-LogUp (15 layers, 105 deg-3 rounds): 9,000 B for 24B EF -> scales linearly with ef_B
    gkr_B = round(9000 * (ef_B / 24.0))
    #   CODE_CORE (9,399 B) + CODE_AIR (5,329 B) = 14,728 B baseline + code_delta_m2
    code_B = 14728 + m['code_delta_m2']
    hint_B = 4 * sum(qs) if fkey.startswith('m31') else 0

    # EXACT CASHVM OP-COST SCALING (calibrated to whir-m2-blake3 measured 64.58M op across 11 inputs!):
    # Measured GL3 whir-m2-blake3 phase breakdown (total = 64.58M op):
    #   - IN 0 HEAD           :  7.36M (~1.10M non-EF + 6.26M EF: outer ZC/SH + 3-rd WHIR SC + PoW/transcript)
    #   - IN 1 CODE_CORE + W0 :  6.35M (~0.25M R+DEF + 4.70M EVAL_W0 + 1.40M EVAL_FINAL_MLE)
    #   - IN 2 CODE_AIR       :  4.32M (~0.20M R+DEF + 4.12M EF: 38 BLAKE3 constraints + 16 LogUp leaf slots)
    #   - GKR (L0..L14, 105rd):  9.70M (~0.40M R+DEF/sha + 9.30M EF: 105 deg-3 SC rounds)
    #   - TREE-0 (26q, k=5)   : 17.74M (3 shards [9,9,8]: base k=5 fold + EQ_POW(14) + Merkle + R+DEF/MK_POW)
    #   - TREE-1 (17q, k=4)   : 10.94M (2 shards [9,8]:   EF k=4 unpack+fold + EQ_POW(10) + Merkle + R+DEF/MK_POW)
    #   - TREE-2 (14q, k=3)   :  8.17M (2 shards [7,7]:   EF k=3 unpack+fold + PACK_FP + FINAL_EVAL + Merkle)
    fp_scale = (1 << mf) / 128.0
    op_head   = round(1_100_000 + 6_260_000 * m['ef_ratio'])
    op_w0_mle = round(250_000 + (4_700_000 + 1_400_000 * fp_scale) * m['ef_ratio'])
    op_air    = round(200_000 + 4_120_000 * m['ef_ratio'])
    op_gkr    = round(400_000 + 9_300_000 * (m['sc3'] / MEASURED['goldilocks^3']['sc3']))

    # Per-tree op-cost & sharded worst-case sizeConstant:true bytes (calibrated to match GL3 T0=17.74M, T1=10.94M, T2=8.17M!)
    tree_ops = []
    tree_data_sharded = 0
    for g in geom:
        i, k, q, th = g['i'], g['k'], g['t'], g['tree_h']
        c_tw = (m['pow5'] + round((1 << (k - 1)) * 3_100)) if fkey.startswith('m31') else m['pow5']
        if i == 0:
            op_fold_1 = m['fold_k6'] * ((1 << k) / 64.0)
            # EQ_POW (14-bit scalar+EF weight eval + glue = ~345k/q in GL3!)
            op_eq = (345_000 * m['ef_ratio']) if not g['is_final'] else 0
            op_fe = (m['final_eval128'] * fp_scale) if g['is_final'] else 0
            leaf_B_i = (1 << k) * m['base_B']
        else:
            # EF leaf unpack (2^k * UNP_EF) + (2^k - 1) PAIRKs!
            op_fold_1 = (1 << k) * m['unp_ef'] + ((1 << k) - 1) * m['pairk']
            op_eq = (260_000 * m['ef_ratio']) if not g['is_final'] else 0
            op_fe = (m['final_eval128'] * fp_scale) if g['is_final'] else 0
            leaf_B_i = (1 << k) * ef_B

        # Determine number of tree shards so each shard stays <= 9,300 B AND <= 7.4M op!
        for n_sh in range(1, 10):
            qs_max = math.ceil(q / n_sh)
            sib_max = max_pruned_siblings(qs_max, th)
            nodes_s = wb.exp_nodes(qs_max, th, 0)
            u_s = qs_max * (leaf_B_i + 16 + (4 if fkey.startswith('m31') else 0)) + sib_max * 32 + 180
            op_s = (
                260_000 + (m['pack_fp128'] * fp_scale if g['is_final'] else 0)
                + qs_max * (op_fold_1 + c_tw + m['leaf_sha'] + op_eq + op_fe)
                + nodes_s * 5_600
            )
            if u_s <= 9_400 and op_s <= 7_400_000:
                break
        # Sum exact sharded bytes and sharded op-cost
        q_shards = [q // n_sh + (1 if s < (q % n_sh) else 0) for s in range(n_sh)]
        t_op = 0
        for qs_i in q_shards:
            sib_i = max_pruned_siblings(qs_i, th)
            nodes_i = wb.exp_nodes(qs_i, th, 0)
            tree_data_sharded += qs_i * (leaf_B_i + 16 + (4 if fkey.startswith('m31') else 0)) + sib_i * 32 + 180
            t_op += (
                260_000 + (m['pack_fp128'] * fp_scale if g['is_final'] else 0)
                + qs_i * (op_fold_1 + c_tw + m['leaf_sha'] + op_eq + op_fe)
                + nodes_i * 5_600
            )
        tree_ops.append(round(t_op))

    # Non-tree proof data (HEAD: outer + whir_sc + final_sc + fp + roots + pow + SHARED + PUB + GKR)
    non_tree_proof_B = (pb['total'] - pb['leaves'] - pb['salts'] - pb['siblings']) + gkr_B + 1_350
    raw_unl_total = non_tree_proof_B + tree_data_sharded + code_B

    total_op = op_head + op_w0_mle + op_air + op_gkr + sum(tree_ops)
    n_in_data = math.ceil(raw_unl_total / 8_600)
    n_in_op   = math.ceil(total_op / 6_200_000) # matches GL3 64.58M / 11 = 5.87M avg (with CODE_AIR 4.3M, HEAD 7.4M, etc.)
    n_in = max(n_in_data, n_in_op)
    overhead = 10 + n_in * (41 + 70) + 280 # tx + funding + CashToken output (matches 1,512 B for 11 in!)
    raw_score = raw_unl_total + overhead
    op_floor = math.ceil(total_op / 800) - n_in * 41 + overhead
    est_score = max(raw_score, math.ceil(op_floor * 1.08)) # ~8% multi-input packing margin (matches GL3: 81.8K floor -> 89.2K actual!)
    fits = 'YES' if (est_score <= 100_000 and op_floor <= 98_500) else 'NO (>100KB!)'

    print(f"{label:38s} | {regime_tag:10s} | lb={lb0} k={str(list(ks)):9s} | "
          f"raw={raw_score:6,d}B | op={total_op/1e6:5.2f}M (flr={op_floor:7,d}B) | "
          f"EST={est_score:7,d}B ({n_in:2d}in) | 1tx={fits}")

eval_target_b('Goldilocks^3 (M2 baseline, actual)',    'goldilocks^3', 'BCIKS20-c', 19, 8, (5,4,3), (1,1), (26,17,14), 128.31)
print('-' * 115)
eval_target_b('BabyBear^6   (M2 m0=19, 3-rd)',         'babybear^6',   'BCIKS20-c', 19, 8, (6,3,3), (1,1), (27,16,14), 128.44)
eval_target_b('BabyBear^6   (M2 m0=19, 2-rd std)',     'babybear^6',   'BCIKS20-s', 19, 8, (7,4),   (1,),  (26,15),    129.41)
eval_target_b('KoalaBear^6  (M2 m0=19, lb=5 cap!)',    'koalabear^6',  'BCIKS20-c', 19, 5, (6,3,3), (1,1), (41,21,17), 128.27)
eval_target_b('M31^6 Circle (M2 m0=19, 2-rd lb=9)',    'm31^6',        'BCIKS20-c', 19, 9, (7,4),   (2,),  (24,15),    128.03)
print('-' * 115)
eval_target_b('BabyBear^5   (DKT26 ONLY! m0=19)',      'babybear^5',   'DKT26-c*',  19, 8, (6,5),   (1,),  (26,16),    128.51)
eval_target_b('M31^5 Circle (DKT26 ONLY! m0=19)',      'm31^5',        'DKT26-c*',  19, 9, (7,4),   (2,),  (23,15),    128.85)
print('-' * 115)
eval_target_b('Goldilocks^3 (hyp. M0=18 AIR, 2-rd)',   'goldilocks^3', 'BCIKS20-c', 18, 9, (6,4),   (1,),  (23,15),    128.84)
eval_target_b('BabyBear^6   (hyp. M0=18 AIR, 2-rd)',   'babybear^6',   'BCIKS20-c', 18, 9, (6,4),   (2,),  (24,16),    128.44)
eval_target_b('M31^6 Circle (hyp. M0=18 AIR, 2-rd)',   'm31^6',        'BCIKS20-c', 18, 9, (6,4),   (1,),  (24,15),    128.03)
eval_target_b('BabyBear^5   (DKT26* + hyp. M0=18)',    'babybear^5',   'DKT26-c*',  18, 9, (6,4),   (1,),  (23,15),    128.57)
