#!/usr/bin/env python3
"""Fast, precise BCH-2026 CashVM feasibility & score analyzer for top M0=13 and M0=14 designs."""
import importlib.util
import math
import os
import sys

CALC_PATH = os.path.abspath(
    os.path.join(os.path.dirname(__file__), "../../../zk-verifier-bench/stark/calc/whir_bits.py")
)
spec = importlib.util.spec_from_file_location("whir_bits", CALC_PATH)
wb = importlib.util.module_from_spec(spec)
sys.modules["whir_bits"] = wb
spec.loader.exec_module(wb)


def max_pruned_sibs(q, eff_h):
    if eff_h <= 0 or q <= 0:
        return 0
    return sum(2 * min(1 << d, q) - min(1 << (d + 1), q) for d in range(eff_h))


def eval_candidate(label, m0, lb0, fold_factors, domain_shrink, air, fold_pow, query_pow,
                   caps, air_ef_muls, code_B, cons=False):
    n_rnd = len(fold_factors)
    # Find min queries meeting 128 bits
    big_t = tuple([36] * n_rnd)
    w0 = wb.WhirParams(
        name=label, field="goldilocks", D=3, m0=m0, log_inv_rate_0=lb0,
        fold_factors=fold_factors, domain_shrink=domain_shrink,
        ood_samples=tuple([1] * (n_rnd - 1)), queries=big_t,
        fold_pow=fold_pow, ood_pow=tuple([0] * (n_rnd - 1)),
        query_pow=query_pow, comb_pow=tuple([0] * (n_rnd - 1)),
        caps=caps, zk=True, row_blinding_var=True, zk_blinding_poly=False,
        folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16,
        digest_bytes=32, multifold_conservative=cons,
    )
    try:
        r0 = wb.calculate(w0, air, floor=128)
    except wb.Refused as e:
        return None
    if not r0["meetsFloor"]:
        return None

    geom = wb.whir_geometry(w0)
    mus = r0["mus"]
    t_base = []
    for g, mu in zip(geom, mus):
        theta = math.sqrt(g["rho"]) * (1.0 + 1.0 / (2.0 * mu))
        t_base.append(max(1, math.ceil(-(128.05 - g["query_pow"]) / math.log2(theta))))

    # Check exact neighbors around t_base
    best = None
    from itertools import product
    for delta in product((-1, 0, 1), repeat=n_rnd):
        cand_t = tuple(max(1, t + d) for t, d in zip(t_base, delta))
        w = wb.WhirParams(
            name=label, field="goldilocks", D=3, m0=m0, log_inv_rate_0=lb0,
            fold_factors=fold_factors, domain_shrink=domain_shrink,
            ood_samples=tuple([1] * (n_rnd - 1)), queries=cand_t,
            fold_pow=fold_pow, ood_pow=tuple([0] * (n_rnd - 1)),
            query_pow=query_pow, comb_pow=tuple([0] * (n_rnd - 1)),
            caps=caps, zk=True, row_blinding_var=True, zk_blinding_poly=False,
            folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16,
            digest_bytes=32, multifold_conservative=cons,
        )
        try:
            rep = wb.calculate(w, air, floor=128)
        except wb.Refused:
            continue
        if rep["meetsFloor"] and not rep["failures"]:
            if best is None or rep["proofBytesPruned"] < best[0]["proofBytesPruned"]:
                best = (rep, w)
    if best is None:
        return None

    rep, w = best
    b = rep["byteBreakdown"]
    geom = wb.whir_geometry(w)
    m_final = b["m_final"]
    fp_len = 1 << m_final

    # Check B1 block-spread Libra packing:
    # Total Libra EFs = (1 + log_rows*(max_deg+1)) + (1 + log_rows*2)
    n_libra_zc = 1 + air.log_rows * (air.max_deg + 1)
    n_libra_sh = 1 + air.log_rows * 2
    n_libra_ef = n_libra_zc + n_libra_sh
    r0_blocks = 1 << (m0 - fold_factors[0])
    r0_block_rand = 1 << (fold_factors[0] - 1)  # base randomizers per R0 block on X_0=1
    # Placing 3 base elements (1 EF) per block needs n_libra_ef <= r0_blocks and r0_block_rand >= 6
    # Placing 1 base element per block needs 3*n_libra_ef <= r0_blocks and r0_block_rand >= 4
    if 3 * n_libra_ef <= r0_blocks:
        free_per_block = r0_block_rand - 1
    elif n_libra_ef <= r0_blocks:
        free_per_block = r0_block_rand - 3
    else:
        free_per_block = r0_block_rand - 3 * math.ceil(n_libra_ef / r0_blocks)
    # Disjoint fresh randomizers per a_final coefficient:
    blocks_per_final = 1 << (m0 - fold_factors[0] - m_final) if (m0 - fold_factors[0] >= m_final) else 0
    free_per_afinal = free_per_block * max(1, blocks_per_final)

    # Exact CashVM input modeling (calibrated directly to whir-m1-v2 score.json!)
    # Baseline whir-m1-v2 measured:
    #   In 0 (HEAD): unlock 7,944 B, op 6,178,484 (96.7%)
    #   In 1 (CODE): unlock 9,987 B, op 7,787,360 (97.1%) -> blob 9,911 B
    #   In 2 (T0p0, 11q, k0=5, h=21): unlock 9,450 B, op 7,287,049 (96.0%)
    #   In 3 (T0p1, 10q, k0=5, h=21): unlock 8,666 B, op 6,751,131 (96.9%)
    #   In 4 (T1p0, 8q, k1=4, h=21, fp=128): unlock 8,073 B, op 6,210,603 (95.7%)
    #   In 5 (T1p1, 7q, k1=4, h=21, fp=128): unlock 7,289 B, op 5,517,278 (94.1%)
    #
    # Note: BCHN OP_DEFINE cost is ~110 * code_B per input! (9911 * 110 ~ 1.09M per input)
    op_define = round(110 * code_B)

    # --- IN 0 (HEAD) ---
    head_proof = (
        b["outer_zerocheck"] + b["outer_shift_sc"] + b["outer_evals"] + b["outer_zk_mask"]
        + b["roots"] + b["zk_blind_eval"] + b["whir_zk_mask"] + b["whir_sumchecks"]
        + b["final_sumcheck"] + b["ood_values"] + b["pow_witnesses"] + b["final_poly"] + b["counts"]
    )
    # SHARED: roots(32*n_rnd) + alphas(24*sum(k)) + alpha_fin(24*m_final) + r_zc(24*lr) + r_sh(24*lr) +
    #         chals(24*(4 + 2*(n_rnd-1))) + q_tail(5*sum(q) + 2*n_rnd)
    q_tot = sum(w.queries)
    shared_B = (
        32 * n_rnd + 24 * (sum(fold_factors) + m_final + 2 * air.log_rows + 4 + 2 * (n_rnd - 1))
        + 5 * q_tot + 2 * n_rnd
    )
    # Wait: if final_poly is > 3072 B (e.g. 6144 B) and HEAD > 9950 B, can a_final sit in a separate input?
    # Let's check BOTH: HEAD holding a_final (if <= 9950 B), OR moving a_final to a separate input?
    head_raw_unlock = 32 + head_proof + shared_B + 45

    # HEAD op-cost (calibrated to v2 = 6.18M - 1.09M op_define = 5.09M net):
    # Components:
    #   - CTX + NF + transcript + SHARED + SQZ_Q: ~1.1M
    #   - Zerocheck: log_rows * (max_deg+1) * (ext_mul + ext_add + unp) ~ log_rows * (max_deg+1) * 14,500
    #   - Shift SC: log_rows * 2 * 14,500 + EVAL_NEXT (~280k)
    #   - Outer evals unp + horner: (width + next_cols) * 18,000
    #   - WHIR sumchecks + final_sc: (sum(k) + m_final) * 2 * 16,000
    #   - PoW checks: n_pows * 12,000
    #   - OOD + terminal eq: (n_rnd - 1) * 450,000 + 150,000
    # Check v2: 1.09M + 1.1M + 11*5*14.5k(798k) + 11*29k+280k(599k) + 24*18k(432k) + 16*32k(512k) + 11*12k(132k) + 600k = 5.26M (close to 6.18M; scale by 1.18 to match 6.18M!)
    head_work = (
        1_250_000
        + air.log_rows * (air.max_deg + 1) * 18_500
        + air.log_rows * 36_000 + 280_000
        + (air.width + air.next_cols) * 20_000
        + (sum(fold_factors) + m_final) * 42_000
        + (n_rnd - 1) * 500_000
        + 250_000
    )
    head_op = op_define + head_work
    head_pad = max(0, math.ceil(head_op / (800 * 0.97)) - 41 - head_raw_unlock)
    head_unlock = head_raw_unlock + head_pad

    # --- IN 1 (CODE + AUX72: EVAL_FINAL_MLE + EVAL_AIR + EVAL_W0) ---
    # Calibrated to v2 (7.78M total: 1.09M op_define + 1.9M EVAL_FINAL_MLE(128) + 2.6M EVAL_AIR(v2: ~180 EF muls) + 2.2M EVAL_W0(M0=16, 79 Libra))
    # Let's scale each piece cleanly:
    op_final_mle = round(1_900_000 * (fp_len / 128.0))
    op_air = round(2_600_000 * (air_ef_muls / 180.0))
    op_w0 = round(2_200_000 * ((n_libra_ef + 2 * air.log_rows) / (79 + 22)))
    code_op = op_define + op_final_mle + op_air + op_w0
    code_raw_unlock = code_B + 76
    code_pad = max(0, math.ceil(code_op / (800 * 0.97)) - 41 - code_raw_unlock)
    code_unlock = code_raw_unlock + code_pad

    # --- TREE SHARDS ---
    tree_inputs = []
    total_const_pad = head_pad + code_pad
    for i, (g, pt) in enumerate(zip(geom, b["per_tree"])):
        q = g["t"]
        h = g["tree_h"]
        cap = g["cap"]
        eff_h = max(h - cap, 0)
        leaf_tot = pt["leaf_B"] + pt["salt_B"]
        k = g["k"]
        is_final = g["is_final"]

        # Exact calibrated per-query op-cost!
        # In v2:
        #   Tree 0 (base fold k=5 -> 32 elems, h=21, NOT final -> has EQ_POW11):
        #     Total In 2 (11q): 7.20M - 1.09M (op_define) - 250k (fixed) = 5.86M -> 533k/q!
        #     Breakdown of 533k/q:
        #       Merkle (17.5 nodes/q * 5,100 + leaf sha): ~95k/q (~4.5k * eff_h)
        #       Domain POW6 (2x): ~30k/q
        #       FOLD_T0_BASE (k=5, 32 elems): ~230k/q (~7,200 * 2^k)
        #       EQ_POW11: ~178k/q (~16k * m_next)
        #   Tree 1 (EF fold k=4 -> 16 elems, h=21, FINAL -> FINAL_EVAL(128)):
        #     Total In 4 (8q): 6.17M - 1.09M (op_define) - 350k (PACK_FP 128 + fixed) = 4.73M -> 591k/q!
        #     Breakdown of 591k/q:
        #       Merkle: ~95k/q (~4.5k * eff_h)
        #       Domain POW6 (1x): ~15k/q
        #       FOLD_T1_HOISTED (k=4, 16 EF elems): ~320k/q (~20,000 * 2^k)
        #       FINAL_EVAL(128): ~160k/q (~1,250 * fp_len)
        if i == 0:
            fold_q = 7_500 * (1 << k)
        else:
            fold_q = 20_500 * (1 << k)
        merkle_q = 4_800 * eff_h + 15_000
        if is_final:
            tail_q = 1_250 * fp_len
            fixed_tree = 250_000 + round(1_200 * fp_len)  # PACK_FP
        else:
            tail_q = 16_500 * g["m_next"] + 15_000
            fixed_tree = 250_000
        op_per_q = fold_q + merkle_q + tail_q

        placed = False
        for k_sh in (1, 2, 3, 4):
            q_base = q // k_sh
            q_rem = q % k_sh
            shards = []
            ok = True
            for s_idx in range(k_sh):
                qs = q_base + (1 if s_idx < q_rem else 0)
                ms = max_pruned_sibs(qs, eff_h)
                exp_s = wb.exp_siblings(qs, h, cap)
                sib_t = ms * 32 + 256
                u_raw = qs * leaf_tot + sib_t + (0 if is_final else 48) + 32
                op_s = op_define + fixed_tree + qs * op_per_q
                pad_op = max(0, math.ceil(op_s / (800 * 0.97)) - 41 - u_raw)
                u_s = u_raw + pad_op
                if u_s > 9950 or op_s > (41 + u_s) * 800 * 0.975:
                    ok = False
                    break
                pad_tot = max(0, sib_t - round(exp_s * 32)) + pad_op
                shards.append((f"T{i}p{s_idx}({qs}q)", u_s, op_s, pad_tot))
            if ok:
                for sh in shards:
                    tree_inputs.append(sh)
                    total_const_pad += sh[3]
                placed = True
                break
        if not placed:
            return None

    fits_head = (head_unlock <= 9950)
    fits_code = (code_unlock <= 9950)
    n_in = 2 + len(tree_inputs)
    unlock_sum = head_unlock + code_unlock + sum(x[1] for x in tree_inputs)
    tx_B = 10 + n_in * 41 + unlock_sum + 220
    fund_B = n_in * 79 + 46
    score_B = tx_B + fund_B
    return dict(
        label=label, m0=m0, lb0=lb0, k=fold_factors, sd=domain_shrink, q=w.queries, caps=caps,
        m_final=m_final, raw_B=rep["proofBytesPruned"], outer_B=(b["outer_zerocheck"]+b["outer_shift_sc"]+b["outer_evals"]+b["outer_zk_mask"]),
        fp_B=b["final_poly"], lam=rep["lambdaIop"], binding=rep["bindingRound"],
        ram_MB=rep["bch2026"]["prover_ram_MB"],
        n_in=n_in, score_B=score_B, tx_B=tx_B, pad_B=total_const_pad,
        head_u=head_unlock, head_op=head_op, fits_head=fits_head,
        code_u=code_unlock, code_op=code_op, fits_code=fits_code,
        op_air=op_air, op_fmle=op_final_mle, op_w0=op_w0,
        tree_inputs=tree_inputs, free_per_afinal=free_per_afinal,
    )


def main():
    air_v2 = wb.OuterAirSpec("v2", 11, 16, 8, 51, 4, True, 12, True)
    air_d14_d4 = wb.OuterAirSpec("D14-d4", 9, 16, 8, 68, 4, True, 12, True)
    air_d13_d7 = wb.OuterAirSpec("D13-d7", 7, 32, 12, 95, 7, True, 12, True)

    # First check calibration on whir-m1-v2
    c_v2 = eval_candidate(
        "whir-m1-v2 (ACTUAL)", 16, 10, (5, 4), (1,), air_v2,
        (22, 23), (26, 26), (0, 0), air_ef_muls=180, code_B=9911, cons=False
    )
    print("=== CALIBRATION: whir-m1-v2 ===")
    print(f"raw={c_v2['raw_B']:,} B | score={c_v2['score_B']:,} B (actual 52,311 B) | n_in={c_v2['n_in']}")
    print(f"  HEAD: {c_v2['head_u']} B ({100*c_v2['head_op']/((41+c_v2['head_u'])*800):.1f}%) [actual 7944 B, 96.7%]")
    print(f"  CODE: {c_v2['code_u']} B ({100*c_v2['code_op']/((41+c_v2['code_u'])*800):.1f}%) [actual 9987 B, 97.1%]")
    print(f"  TREES: {[(n, u, f'{100*op/((41+u)*800):.1f}%') for n, u, op, _ in c_v2['tree_inputs']]}")
    print()

    candidates = []
    # --- D13-d7-3ph (M0=13): 32 S-boxes in EVAL_AIR (~155 EF muls total -> slightly LESS than v2's 180!) ---
    # 1-round WHIR removes Tree 1 -> CODE blob shrinks ~9,911 -> ~8,100 B (2-round keeps ~9,500 B)
    for cons in (False, True):
        tag = "CONS" if cons else "STD"
        for pow_name, fp, qp in [("fast(24/26)", 24, 26), ("max(28/28)", 28, 28)]:
            if cons and pow_name.startswith("fast"):
                continue
            print(f"================ {tag} | {pow_name} ================")
            rows = []
            # D13-d7-3ph 1-round: k0 in (5, 6, 7)
            for lb0 in (10, 11, 12):
                for k0 in (5, 6, 7):
                    if 13 - k0 < 5:
                        continue
                    c = eval_candidate(
                        f"D13-d7 1r lb{lb0} k{k0}", 13, lb0, (k0,), (), air_d13_d7,
                        (fp,), (qp,), (0,), air_ef_muls=165, code_B=8100, cons=cons
                    )
                    if c:
                        rows.append(c)
                # D13-d7-3ph 2-round: (4,3), (5,2), (5,3), (4,4), (4,2)
                for (k0, k1) in ((4, 3), (5, 2), (5, 3), (4, 4), (4, 2)):
                    for sd in (1, 2):
                        if (lb0 + k0 - sd) < lb0:
                            continue
                        c = eval_candidate(
                            f"D13-d7 2r lb{lb0} k{k0}{k1}s{sd}", 13, lb0, (k0, k1), (sd,), air_d13_d7,
                            (fp, fp), (qp, qp), (0, 0), air_ef_muls=165, code_B=9500, cons=cons
                        )
                        if c:
                            rows.append(c)
                # D14-d4 (15+1 ph, 16 cols, deg 4): ~195 EF muls in EVAL_AIR
                for k0 in (5, 6, 7):
                    c = eval_candidate(
                        f"D14-d4 1r lb{lb0} k{k0}", 14, lb0, (k0,), (), air_d14_d4,
                        (fp,), (qp,), (0,), air_ef_muls=195, code_B=8300, cons=cons
                    )
                    if c:
                        rows.append(c)
                for (k0, k1) in ((5, 2), (5, 3), (4, 4), (4, 3)):
                    for sd in (1, 2):
                        if (lb0 + k0 - sd) < lb0:
                            continue
                        c = eval_candidate(
                            f"D14-d4 2r lb{lb0} k{k0}{k1}s{sd}", 14, lb0, (k0, k1), (sd,), air_d14_d4,
                            (fp, fp), (qp, qp), (0, 0), air_ef_muls=195, code_B=9900, cons=cons
                        )
                        if c:
                            rows.append(c)

            rows.sort(key=lambda r: (not (r["fits_head"] and r["fits_code"]), r["score_B"]))
            print(f"{'Candidate':<26} | {'q':<7} | {'RawB':>6} | {'FP':>5} | {'In':>2} | {'HEAD_u':>6} | {'CODE_u':>6} | {'Score':>7} | {'lam':>6} | {'RAM':>5} | {'OK':>4} | {'B1_dof':>6}")
            print("-" * 118)
            for r in rows[:18]:
                ok = "YES" if (r["fits_head"] and r["fits_code"]) else ("H>10k" if not r["fits_head"] else "C>10k")
                qs = "x".join(map(str, r["q"]))
                print(
                    f"{r['label']:<26} | {qs:<7} | {r['raw_B']:>6,} | {r['fp_B']:>5,} | {r['n_in']:>2} | "
                    f"{r['head_u']:>6,} | {r['code_u']:>6,} | {r['score_B']:>7,} | {r['lam']:>6.2f} | "
                    f"{r['ram_MB']:>4.0f}M | {ok:>5} | {r['free_per_afinal']:>6}"
                )
            print()


if __name__ == "__main__":
    main()
