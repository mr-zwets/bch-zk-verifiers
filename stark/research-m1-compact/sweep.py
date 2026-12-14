#!/usr/bin/env python3
"""Systematic parameter sweep for Track 2A: Compressed M1 Arithmetization (M0 = 16 -> 15 / 14 / 13).

Imports `zk-verifier-bench/stark/calc/whir_bits.py` directly (read-only) so every soundness
bound, proof byte count, hiding budget check, and CashVM op-cost estimate matches the
exact benchmark calculator.
"""
import importlib.util
import math
import os
import sys
from itertools import product

CALC_PATH = os.path.abspath(
    os.path.join(os.path.dirname(__file__), "../../../zk-verifier-bench/stark/calc/whir_bits.py")
)
spec = importlib.util.spec_from_file_location("whir_bits", CALC_PATH)
wb = importlib.util.module_from_spec(spec)
sys.modules["whir_bits"] = wb
spec.loader.exec_module(wb)


def calibrate_bch2026_score(rep, air_op_delta=0, code_bytes_override=None, constant_pad=True):
    """Realistic BCH-2026 score model calibrated directly to measured `whir-m1-v2` (`52,311 B` score).

    In `whir-m1-v2` (public/00 -> 52,185 B; worst public/03 -> 52,311 B):
      - Raw pruned proof = 36,452 B
      - CODE blob = 9,911 B (In 1 unlocking = 9,987 B, op = 7.78M / 8.02M)
      - HEAD extra (NF + SHARED + push hdrs) = ~1,270 B above HEAD proof slice
      - Per-tree-shard overhead (PVPW/push hdrs) = ~100 B/shard
      - Constant-size zero-pad (`sizeConstant: true`, 0 B malleable):
        worst-case siblings per shard exceeds expected by ~15-20% (+256B margin),
        adding ~2,800-3,500 B dead weight across 4 shards (or ~2,000 B across 2 shards).
      - TX framing + funding = 10 + n_in*(41 + 80) + ~200 B outputs.
    """
    b = rep["byteBreakdown"]
    w_in = rep["inputs"]
    pb = b["total"]
    m_final = b["m_final"]
    per_tree = b["per_tree"]

    # Estimate CODE blob size (whir-m1-v2 = 9,911 B)
    code_B = code_bytes_override if code_bytes_override is not None else 9911

    # Estimate HEAD proof bytes
    head_proof = (
        b["outer_zerocheck"] + b["outer_shift_sc"] + b["outer_evals"] + b["outer_zk_mask"]
        + b["roots"] + b["zk_blind_eval"] + b["whir_zk_mask"] + b["whir_sumchecks"]
        + b["final_sumcheck"] + b["ood_values"] + b["pow_witnesses"] + b["final_poly"] + b["counts"]
    )
    # SHARED state size: ~1,160 B + ~4*(Q0+Q1) + (Q0+Q1)
    q_tot = sum(w_in["queries"])
    shared_B = 900 + 24 * (w_in["m0"] + 16) + 5 * q_tot
    head_unlock = head_proof + 32 + shared_B + 40

    # Tree shards: pack each tree into minimum number of inputs (<= 9,800 B unlock AND <= 7.8M op)
    tree_inputs = []
    oc = rep["bch2026"]
    # Recompute op-cost using whir_bits
    total_const_pad = 0
    for pt in per_tree:
        t_idx = pt["tree"]
        q = pt["queries"]
        h = pt["tree_h"]
        cap = pt["cap"]
        leaf_tot = pt["leaf_B"] + pt["salt_B"]
        eff_h = max(h - cap, 0)

        # Try 1, 2, 3 shards
        for k_sh in (1, 2, 3, 4):
            q_max = math.ceil(q / k_sh)
            # Exact mathematical worst-case siblings for q_max queries in tree of height eff_h:
            # At level l from top (0..eff_h-1): max unique siblings <= min(q_max, 2^l) ... actually
            # exact upper bound for pruned tree with q_max leaves: sum_{l=0}^{eff_h-1} min(q_max, 2^l) - (q_max - 1) ?
            # Exact max siblings in a tree of height H with q leaves:
            # Split occurs at top ceil(log2(q)) levels: max sibs = q * (H - floor(log2(q))) + (2^(floor(log2(q))+1) - q) - 1?
            # Let's compute exact worst-case sibling count for q leaves in binary tree of height eff_h!
            if eff_h == 0 or q_max == 0:
                max_sibs = 0
            else:
                # Top d0 levels full (2^d0 <= q_max), below that each of q_max paths is disjoint:
                d0 = min(eff_h, int(math.floor(math.log2(q_max))))
                # In level d0 (2^d0 nodes), q_max leaves split across them:
                # Specifically, (q_max - 2^d0) nodes have 2 children (0 siblings at level d0),
                # and (2^(d0+1) - q_max) nodes have 1 child (1 sibling each at level d0) -> wait:
                # Total internal nodes with 1 child = max_sibs!
                # At depth d (0..eff_h-1), number of occupied nodes at depth d+1 is <= min(2^(d+1), q_max).
                # Number of siblings at depth d = 2 * occ(d) - occ(d+1).
                # Maximized when occ(d) = min(2^d, q_max) for all d!
                max_sibs = 0
                for d in range(eff_h):
                    occ_p = min(1 << d, q_max)
                    occ_c = min(1 << (d + 1), q_max)
                    max_sibs += 2 * occ_p - occ_c
            sibs_target_B = (max_sibs * 32 + 256) if constant_pad else round(pt["exp_siblings"] * 32 / k_sh)
            unlock_s = q_max * leaf_tot + sibs_target_B + (48 if t_idx == 0 else 0) + 32
            # Op-cost check calibrated to whir-m1-v2 (T0: ~635k/q + 220k; T1: ~740k/q + 250k)
            leaf_elems = 1 << w_in["foldFactors"][t_idx]
            if t_idx == 0:
                op_per_q = 120_000 + leaf_elems * 9_800 + eff_h * 9_500
            else:
                fp_len = 1 << m_final
                op_per_q = 120_000 + leaf_elems * 19_000 + eff_h * 9_500 + (fp_len / 128.0) * 155_000
            op_s = 250_000 + q_max * op_per_q
            min_unlock_for_op = math.ceil(op_s / (800 * 0.98)) - 41
            if max(unlock_s, min_unlock_for_op) <= 9950:
                # Build all k_sh shards
                q_base = q // k_sh
                q_rem = q % k_sh
                for s_i in range(k_sh):
                    qs = q_base + (1 if s_i < q_rem else 0)
                    if eff_h == 0 or qs == 0:
                        ms = 0
                    else:
                        ms = sum(2 * min(1 << d, qs) - min(1 << (d + 1), qs) for d in range(eff_h))
                    exp_s = wb.exp_siblings(qs, h, cap)
                    sib_t = (ms * 32 + 256) if constant_pad else round(exp_s * 32)
                    pad_s = max(0, sib_t - round(exp_s * 32))
                    total_const_pad += pad_s
                    u_s = qs * leaf_tot + sib_t + (48 if t_idx == 0 else 0) + 32
                    op_si = 250_000 + qs * op_per_q
                    if op_si > (41 + u_s) * 800 * 0.985:
                        extra_pad = math.ceil(op_si / (800 * 0.985)) - 41 - u_s
                        u_s += extra_pad
                        total_const_pad += extra_pad
                    tree_inputs.append((f"T{t_idx}p{s_i}", u_s, round(op_si)))
                break
        else:
            return None  # doesn't fit in <= 4 shards

    code_unlock = code_B + 76
    n_in = 2 + len(tree_inputs)
    unlock_sum = head_unlock + code_unlock + sum(u for _, u, _ in tree_inputs)
    # TX overhead: 10 B hdr + 41*n_in input framing + ~200 B outputs (worst profile public/03 ~220 B)
    tx_B = 10 + n_in * 41 + unlock_sum + 220
    # Funding outputs: n_in * 79 B + 46 B token (public/03 = 520 B for 6 inputs -> 79*6 + 46 = 520)
    fund_B = n_in * 79 + 46
    score_B = tx_B + fund_B
    return dict(
        n_in=n_in,
        head_unlock=head_unlock,
        code_unlock=code_unlock,
        tx_B=tx_B,
        fund_B=fund_B,
        score_B=score_B,
        const_pad_B=total_const_pad,
        tree_inputs=tree_inputs,
    )


def build_air_configs():
    """Candidate M1 AIR architectures across M0 = 16, 15, 14, 13."""
    return [
        # Baseline: exact whir-m1-v2
        (
            "V2-M0=16 (baseline: 1024+1024 x 16, d4)",
            16,
            wb.OuterAirSpec(
                name="M1-v2-M0=16", log_rows=11, width=16, next_cols=8,
                num_constraints=51, max_deg=4, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
        # M0 = 15: 256+256 x 32 (8 rows/perm, deg 4? wait: 8 rows x 32 cols = 256 cells/perm >= 184!)
        (
            "D15-d4 (256+256 x 32, 8r/perm, d4)",
            15,
            wb.OuterAirSpec(
                name="M1-D15-d4", log_rows=9, width=32, next_cols=8,
                num_constraints=75, max_deg=4, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
        # M0 = 14 (deg 4!): 15+1 phases x 32 perms = 512 rows x 16 cols (NO extra B2 doubling!)
        (
            "D14-d4 (480+32 x 16, 15+1 ph, d4)",
            14,
            wb.OuterAirSpec(
                name="M1-D14-d4", log_rows=9, width=16, next_cols=8,
                num_constraints=68, max_deg=4, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
        # M0 = 14 (deg 4, 6+2 phases x 32 perms = 256 rows x 32 cols)
        (
            "D14-d4-w32 (192+64 x 32, 6+2 ph, d4)",
            14,
            wb.OuterAirSpec(
                name="M1-D14-d4-w32", log_rows=8, width=32, next_cols=8,
                num_constraints=85, max_deg=4, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
        # M0 = 14 (deg 7, 1-row/perm: 32+32 x 128, 91 active cols)
        (
            "D14-d7-1r (32+32 x 128, 1r/perm, d7)",
            14,
            wb.OuterAirSpec(
                name="M1-D14-d7-1r", log_rows=6, width=91, next_cols=8,
                num_constraints=105, max_deg=7, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
        # M0 = 14 (deg 7, symmetric 2-row/perm: 64+64 x 64, 60 active cols)
        (
            "D14-d7-2r (64+64 x 64, 2r-sym, d7)",
            14,
            wb.OuterAirSpec(
                name="M1-D14-d7-2r", log_rows=7, width=60, next_cols=8,
                num_constraints=80, max_deg=7, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
        # M0 = 13 (deg 7, 3+1 phases x 32 perms = 128 rows x 32 cols, NO extra B2 doubling!)
        (
            "D13-d7-3ph (96+32 x 32, 3+1 ph, d7)",
            13,
            wb.OuterAirSpec(
                name="M1-D13-d7-3ph", log_rows=7, width=32, next_cols=12,
                num_constraints=95, max_deg=7, has_shift=True, zk_mask_sumcheck=True,
            ),
        ),
    ]


def find_min_queries(m0, lb0, fold_factors, domain_shrink, air, fold_pow, query_pow, caps, conservative=False):
    """Find minimum query tuple (t_0, ...) achieving >= 128.0 bits Johnson soundness."""
    n_rnd = len(fold_factors)
    # First check fold_pg and non-query terms with large t
    big_t = tuple([40] * n_rnd)
    w_test = wb.WhirParams(
        name="test", field="goldilocks", D=3, m0=m0, log_inv_rate_0=lb0,
        fold_factors=fold_factors, domain_shrink=domain_shrink,
        ood_samples=tuple([1] * (n_rnd - 1)), queries=big_t,
        fold_pow=fold_pow, ood_pow=tuple([0] * (n_rnd - 1)),
        query_pow=query_pow, comb_pow=tuple([0] * (n_rnd - 1)),
        caps=caps, zk=True, row_blinding_var=True, zk_blinding_poly=False,
        folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16,
        digest_bytes=32, multifold_conservative=conservative,
    )
    try:
        rep0 = wb.calculate(w_test, air, floor=128)
    except wb.Refused:
        return None
    if not rep0["meetsFloor"]:
        return None

    # Find exact minimal t_i for each round using optimized mus
    mus = rep0["mus"]
    geom = wb.whir_geometry(w_test)
    t_list = []
    for i, (g, mu) in enumerate(zip(geom, mus)):
        theta = math.sqrt(g["rho"]) * (1.0 + 1.0 / (2.0 * mu))
        if theta >= 1.0:
            return None
        need = 128.05 - query_pow[i]
        t_i = max(1, math.ceil(-need / math.log2(theta)))
        t_list.append(t_i)

    # Verify and fine-tune (sometimes shifting mu changes t_i by +/-1)
    best_rep = None
    best_bytes = 10**9
    offsets = [-2, -1, 0, 1, 2]
    for delta in product(offsets, repeat=n_rnd):
        cand_t = tuple(max(1, t + d) for t, d in zip(t_list, delta))
        w = wb.WhirParams(
            name=f"M0={m0}-lb{lb0}-k{''.join(map(str,fold_factors))}-q{'x'.join(map(str,cand_t))}",
            field="goldilocks", D=3, m0=m0, log_inv_rate_0=lb0,
            fold_factors=fold_factors, domain_shrink=domain_shrink,
            ood_samples=tuple([1] * (n_rnd - 1)), queries=cand_t,
            fold_pow=fold_pow, ood_pow=tuple([0] * (n_rnd - 1)),
            query_pow=query_pow, comb_pow=tuple([0] * (n_rnd - 1)),
            caps=caps, zk=True, row_blinding_var=True, zk_blinding_poly=False,
            folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16,
            digest_bytes=32, multifold_conservative=conservative,
        )
        try:
            rep = wb.calculate(w, air, floor=128)
        except wb.Refused:
            continue
        if rep["meetsFloor"] and not rep["failures"]:
            if rep["proofBytesPruned"] < best_bytes:
                best_bytes = rep["proofBytesPruned"]
                best_rep = rep
    return best_rep


def main():
    # First check calibration on exact whir-m1-v2!
    v2_air = wb.OuterAirSpec(
        name="M1-v2", log_rows=11, width=16, next_cols=8,
        num_constraints=51, max_deg=4, has_shift=True, zk_mask_sumcheck=True,
    )
    v2_w = wb.WhirParams(
        name="whir-m1-v2-actual", field="goldilocks", D=3, m0=16, log_inv_rate_0=10,
        fold_factors=(5, 4), domain_shrink=(1,), ood_samples=(1,), queries=(21, 15),
        fold_pow=(22, 23), ood_pow=(0,), query_pow=(26, 26), comb_pow=(0,),
        caps=(0, 0), zk=True, row_blinding_var=True, zk_blinding_poly=False,
        folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16,
        digest_bytes=32, multifold_conservative=False,
    )
    v2_rep = wb.calculate(v2_w, v2_air, floor=128)
    v2_cal = calibrate_bch2026_score(v2_rep, constant_pad=True)
    v2_cal_nopad = calibrate_bch2026_score(v2_rep, constant_pad=False)
    print("=== CALIBRATION CHECK: exact whir-m1-v2 ===")
    print(f"whir_bits proofBytesPruned = {v2_rep['proofBytesPruned']:,} B (actual measured: 36,452 B)")
    print(f"whir_bits lambdaIop        = {v2_rep['lambdaIop']:.2f} (binding: {v2_rep['bindingRound']})")
    print(f"Calibrated BCH-2026 score (const-pad) = {v2_cal['score_B']:,} B, {v2_cal['n_in']} in, pad={v2_cal['const_pad_B']:,} B (actual measured: 52,311 B, 6 in)")
    print(f"Calibrated BCH-2026 score (no-pad)    = {v2_cal_nopad['score_B']:,} B, {v2_cal_nopad['n_in']} in (actual v2 non-const: 50,211 B)")
    print()

    configs = build_air_configs()

    for pow_label, fp_cap, qp_cap, cons in [
        ("FAST-WASM PoW (fold<=24, query<=26, std)", 24, 26, False),
        ("MAX-RULE PoW (fold<=28, query<=28, std)", 28, 28, False),
        ("MAX-RULE PoW CONSERVATIVE (fold<=28, query<=28, multifoldCons=True)", 28, 28, True),
    ]:
        print("=" * 115)
        print(f"SWEEP REGIME: {pow_label}")
        print("=" * 115)
        print(f"{'Architecture':<38} | {'Cfg':<22} | {'RawB':>7} | {'Outer':>5} | {'FP':>4} | {'T0+T1':>7} | {'In':>2} | {'Score(C)':>8} | {'Score(V)':>8} | {'lam':>6} | {'RAM':>6}")
        print("-" * 115)

        for label, m0, air in configs:
            results = []
            # Try 1-round, 2-round, and 3-round WHIR!
            for lb0 in (9, 10, 11, 12):
                # 1-round WHIR: (k0,)
                for k0 in range(3, 8):
                    m_fin = m0 - k0
                    if m_fin < 5 or m_fin > 9:
                        continue
                    for cap0 in (0,):
                        rep = find_min_queries(
                            m0, lb0, (k0,), (), air, (fp_cap,), (qp_cap,), (cap0,), conservative=cons
                        )
                        if rep:
                            cal_c = calibrate_bch2026_score(rep, constant_pad=True)
                            cal_v = calibrate_bch2026_score(rep, constant_pad=False)
                            if cal_c:
                                results.append((cal_c["score_B"], rep, cal_c, cal_v))

                # 2-round WHIR: (k0, k1)
                for k0 in range(3, 7):
                    for k1 in range(2, 6):
                        m_fin = m0 - k0 - k1
                        if m_fin < 4 or m_fin > 8:
                            continue
                        for sd in (1, 2):
                            # Check rate didn't decrease
                            if (lb0 + k0 - sd) < lb0:
                                continue
                            rep = find_min_queries(
                                m0, lb0, (k0, k1), (sd,), air,
                                (fp_cap, fp_cap), (qp_cap, qp_cap), (0, 0), conservative=cons
                            )
                            if rep:
                                cal_c = calibrate_bch2026_score(rep, constant_pad=True)
                                cal_v = calibrate_bch2026_score(rep, constant_pad=False)
                                if cal_c:
                                    results.append((cal_c["score_B"], rep, cal_c, cal_v))

                # 3-round WHIR: (k0, k1, k2)
                for k0 in range(3, 6):
                    for k1 in range(2, 5):
                        for k2 in range(2, 4):
                            m_fin = m0 - k0 - k1 - k2
                            if m_fin < 4 or m_fin > 7:
                                continue
                            rep = find_min_queries(
                                m0, lb0, (k0, k1, k2), (1, 1), air,
                                (fp_cap, fp_cap, fp_cap), (qp_cap, qp_cap, qp_cap), (0, 0, 0),
                                conservative=cons
                            )
                            if rep:
                                cal_c = calibrate_bch2026_score(rep, constant_pad=True)
                                cal_v = calibrate_bch2026_score(rep, constant_pad=False)
                                if cal_c:
                                    results.append((cal_c["score_B"], rep, cal_c, cal_v))

            results.sort(key=lambda x: x[0])
            for _, rep, cal_c, cal_v in results[:3]:
                b = rep["byteBreakdown"]
                wi = rep["inputs"]
                outer_b = b["outer_zerocheck"] + b["outer_shift_sc"] + b["outer_evals"] + b["outer_zk_mask"]
                trees_b = sum(pt["tree_total_B"] for pt in b["per_tree"])
                cfg_s = f"lb{wi['logInvRate0']} k{''.join(map(str,wi['foldFactors']))} s{''.join(map(str,wi['domainShrink'])) or '-'} q{'x'.join(map(str,wi['queries']))}"
                print(
                    f"{label:<38} | {cfg_s:<22} | {rep['proofBytesPruned']:>7,} | {outer_b:>5,} | {b['final_poly']:>4,} | "
                    f"{trees_b:>7,} | {cal_c['n_in']:>2} | {cal_c['score_B']:>8,} | {cal_v['score_B']:>8,} | "
                    f"{rep['lambdaIop']:>6.2f} | {rep['bch2026']['prover_ram_MB']:>5.0f}M"
                )
        print()


if __name__ == "__main__":
    main()
