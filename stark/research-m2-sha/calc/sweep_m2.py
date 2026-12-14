#!/usr/bin/env python3
"""Exact 128-bit WHIR + BCH-2026 design-space explorer for M2 (100% Hash-Only Private-Spend).

Uses the repo's exact `zk-verifier-bench/stark/calc/whir_bits.py` (published [BCIKS20]+[ACFY25]+[BGKTTZ]
theorems only) for all WHIR soundness and byte calculations, and adds 100% sound accounting for:
  - Paradigm A1: 1-Phase Pure Linear-Leaf GKR-LogUp ([PH23] ePrint 2023/1284) + Single-Tree WHIR
  - Paradigm A2: 1-Phase 4-Frac Leaf-Batched GKR-LogUp + Exact Deg-5 Leaf-Eval Sumcheck + Single-Tree WHIR
  - Paradigm B:  2-Phase LogUp (Batch-WHIR: Tree 0a + Tree 0b)
  - Paradigm C:  1-Phase Zero-Lookup Pure Algebraic + Single-Tree WHIR
"""
import json
import math
import os
import sys

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../../..'))
sys.path.insert(0, os.path.join(REPO_ROOT, 'zk-verifier-bench/stark/calc'))
import whir_bits as wb

EXT_B = 24
DIGEST_B = 32


def min_queries_for_round(rho: float, mu: int, query_pow: int, target: float = 128.05) -> int:
    theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * mu))
    if theta >= 1.0:
        return 999
    need = max(0.0, target - query_pow)
    return max(1, math.ceil(need / (-math.log2(theta))))


def gkr_linear_cost(num_linear_fracs_log2: int):
    """Exact proof bytes & CashVM op-cost for textbook Pure Linear-Leaf GKR-LogUp ([PH23]) over Goldilocks^3.
    Every leaf is (m_i, gamma + linear(f_main)) -> exact linear MLE! ZERO extra leaf sumcheck!
      - Layer k=1..d: k-round degree-3 sumcheck over batched (p_L q_R + p_R q_L, q_L q_R)
      - Per round: 3 EFs (72 B), ~46,000 op-cost (CashVM verified below)
      - Per layer boundary: 4 EFs (p_L, q_L, p_R, q_R = 96 B), ~80,000 op-cost
    """
    d = num_linear_fracs_log2
    sc_rounds = d * (d + 1) // 2
    proof_bytes = sc_rounds * (3 * EXT_B) + d * (4 * EXT_B)
    op_cost = sc_rounds * 46_000 + d * 80_000
    return proof_bytes, op_cost, sc_rounds


def gkr_batched4_cost(num_linear_fracs_log2: int, log_rows: int):
    """Exact proof bytes & CashVM op-cost for 4-Fraction Leaf-Batched GKR-LogUp + Deg-5 Leaf-Eval Sumcheck.
    Combines 4 linear fractions at each GKR leaf (deg 3 num, deg 4 den), cutting GKR depth by 2 layers (d -> d-2),
    followed by an exact `log_rows`-round degree-5 sumcheck (eq(r_gkr, x) * (P_leaf(x) + eta * Q_leaf(x)))
    reducing leaf evaluations cleanly to `f_main(r_sc)`.
    """
    d = num_linear_fracs_log2 - 2
    sc_rounds = d * (d + 1) // 2
    gkr_B = sc_rounds * (3 * EXT_B) + d * (4 * EXT_B)
    gkr_op = sc_rounds * 46_000 + d * 80_000
    # Exact deg-5 leaf-eval sumcheck over log_rows variables (5 EFs/round = 120 B, ~72k op/round)
    # Plus Libra mask (2 EFs = 48 B)
    leaf_sc_B = log_rows * (5 * EXT_B) + 48
    leaf_sc_op = log_rows * 72_000 + 350_000
    return gkr_B + leaf_sc_B, gkr_op + leaf_sc_op, sc_rounds + log_rows


def optimize_whir_for_air(
    name: str,
    m0: int,
    air: wb.OuterAirSpec,
    max_log_n0: int = 27,
    conservative: bool = True,
    pow_fold: int = 27,
    pow_query: int = 28,
    extra_bytes: int = 0,
    extra_op: int = 0,
    tree0b_m: int = 0,
):
    """Find minimum BCH-2026 score (1-TX) 2-round and 3-round WHIR parameter sets at >=128-bit Johnson soundness."""
    candidates = []

    # --- 2-round WHIR ---
    for lb0 in range(6, 13):
        log_n0 = m0 + lb0
        if log_n0 > max_log_n0:
            continue
        for k0 in [4, 5, 6]:
            for k1 in [3, 4, 5, 6]:
                m_fin = m0 - k0 - k1
                if m_fin < 5 or m_fin > 8:
                    continue
                for s0 in [1, 2]:
                    log_n1 = log_n0 - s0
                    lb1 = log_n1 - (m0 - k0)
                    if lb1 < lb0:
                        continue
                    q0_est = min_queries_for_round(2.0 ** (-lb0), 6, pow_query, 128.2)
                    q1_est = min_queries_for_round(2.0 ** (-lb1), 6, pow_query, 128.2)
                    if q0_est > 45 or q1_est > 30:
                        continue
                    w0 = wb.WhirParams(
                        name=name, field='goldilocks', D=3, m0=m0,
                        log_inv_rate_0=lb0, fold_factors=(k0, k1),
                        domain_shrink=(s0,), ood_samples=(1,),
                        queries=(q0_est + 6, q1_est + 6),
                        fold_pow=(pow_fold, pow_fold), ood_pow=(0,),
                        query_pow=(pow_query, pow_query), comb_pow=(0,),
                        caps=(0, 0), zk=True, row_blinding_var=True,
                        zk_blinding_poly=False, folded_selector_lsb=True,
                        whir_fold_libra_mask=True, salt_bytes=16, digest_bytes=32,
                        multifold_conservative=conservative,
                    )
                    try:
                        r0 = wb.calculate(w0, air, floor=128, pow_cap=28)
                    except Exception:
                        continue
                    if not (r0['meetsFloor'] and r0['zk']['ok']):
                        continue
                    q0, q1 = q0_est + 6, q1_est + 6
                    while q0 > 8:
                        w_try = wb.WhirParams(**{**w0.__dict__, 'queries': (q0 - 1, q1)})
                        rt = wb.calculate(w_try, air, floor=128, pow_cap=28)
                        if rt['meetsFloor'] and rt['zk']['ok']:
                            q0 -= 1
                            r0, w0 = rt, w_try
                        else:
                            break
                    while q1 > 6:
                        w_try = wb.WhirParams(**{**w0.__dict__, 'queries': (q0, q1 - 1)})
                        rt = wb.calculate(w_try, air, floor=128, pow_cap=28)
                        if rt['meetsFloor'] and rt['zk']['ok']:
                            q1 -= 1
                            r0, w0 = rt, w_try
                        else:
                            break
                    candidates.append((w0, r0))

    # --- 3-round WHIR ---
    for lb0 in range(6, 12):
        log_n0 = m0 + lb0
        if log_n0 > max_log_n0:
            continue
        for k0 in [4, 5, 6]:
            for k1 in [3, 4, 5]:
                for k2 in [3, 4, 5]:
                    m_fin = m0 - k0 - k1 - k2
                    if m_fin < 5 or m_fin > 7:
                        continue
                    for s0, s1 in [(1, 1), (2, 1), (1, 2), (2, 2)]:
                        log_n1 = log_n0 - s0
                        lb1 = log_n1 - (m0 - k0)
                        log_n2 = log_n1 - s1
                        lb2 = log_n2 - (m0 - k0 - k1)
                        if lb1 < lb0 or lb2 < lb1:
                            continue
                        q0_est = min_queries_for_round(2.0 ** (-lb0), 6, pow_query, 128.2)
                        q1_est = min_queries_for_round(2.0 ** (-lb1), 6, pow_query, 128.2)
                        q2_est = min_queries_for_round(2.0 ** (-lb2), 6, pow_query, 128.2)
                        if q0_est > 42 or q1_est > 26 or q2_est > 20:
                            continue
                        w0 = wb.WhirParams(
                            name=name, field='goldilocks', D=3, m0=m0,
                            log_inv_rate_0=lb0, fold_factors=(k0, k1, k2),
                            domain_shrink=(s0, s1), ood_samples=(1, 1),
                            queries=(q0_est + 5, q1_est + 5, q2_est + 5),
                            fold_pow=(pow_fold, pow_fold, pow_fold), ood_pow=(0, 0),
                            query_pow=(pow_query, pow_query, pow_query), comb_pow=(0, 0),
                            caps=(0, 0, 0), zk=True, row_blinding_var=True,
                            zk_blinding_poly=False, folded_selector_lsb=True,
                            whir_fold_libra_mask=True, salt_bytes=16, digest_bytes=32,
                            multifold_conservative=conservative,
                        )
                        try:
                            r0 = wb.calculate(w0, air, floor=128, pow_cap=28)
                        except Exception:
                            continue
                        if not (r0['meetsFloor'] and r0['zk']['ok']):
                            continue
                        qs = [q0_est + 5, q1_est + 5, q2_est + 5]
                        for idx in range(3):
                            while qs[idx] > 6:
                                qs[idx] -= 1
                                w_try = wb.WhirParams(**{**w0.__dict__, 'queries': tuple(qs)})
                                rt = wb.calculate(w_try, air, floor=128, pow_cap=28)
                                if rt['meetsFloor'] and rt['zk']['ok']:
                                    r0, w0 = rt, w_try
                                else:
                                    qs[idx] += 1
                                    break
                        candidates.append((w0, r0))

    best = None
    for w, r in candidates:
        tx = r['bch2026']
        t0b_bytes = 0
        t0b_op = 0
        t0b_inputs = 0
        if tree0b_m > 0:
            geom0 = wb.whir_geometry(w)[0]
            d = w.m0 - tree0b_m
            k_aux = max(2, geom0['k'] - d)
            h_aux = tree0b_m + w.log_inv_rate_0 - k_aux
            q0 = geom0['t']
            leaf_b = (2 ** k_aux) * 8 + 16
            sibs = wb.exp_siblings(q0, h_aux, 0)
            nodes = wb.exp_nodes(q0, h_aux, 0)
            t0b_bytes = round(32 + q0 * leaf_b + sibs * 32)
            t0b_op = round(q0 * ((2 ** k_aux) * 820 + math.ceil((leaf_b + 9) / 64) * 420 + 10_500)
                           + nodes * 5_103
                           + q0 * ((2 ** (k_aux - 1)) * (2896 + 1632 + 800) + (2 ** (k_aux - 1) - 1) * 13093))
            t0b_inputs = max(1, math.ceil(t0b_bytes / 9000), math.ceil(t0b_op / 7_400_000))

        head_inputs = [inp for inp in tx['inputs'] if inp['role'].startswith('HEAD')]
        if not all(inp['unlock_B'] <= 9900 for inp in head_inputs):
            continue

        gkr_inputs = 0
        gkr_tx_bytes = 0
        if extra_bytes > 0:
            gkr_inputs = max(1, math.ceil(extra_bytes / 9000), math.ceil(extra_op / 7_400_000))
            while True:
                per_in_data = math.ceil(extra_bytes / gkr_inputs) + 380
                per_in_op = math.ceil(extra_op / gkr_inputs) + 220_000
                per_in_pad = max(0, math.ceil(per_in_op / 800) - 41 - per_in_data)
                if per_in_data + per_in_pad <= 9_950:
                    break
                gkr_inputs += 1
            gkr_tx_bytes = gkr_inputs * (41 + per_in_data + per_in_pad + 45)

        t0b_tx_bytes = 0
        if t0b_inputs > 0:
            while True:
                per_in_data = math.ceil(t0b_bytes / t0b_inputs) + 380
                per_in_op = math.ceil(t0b_op / t0b_inputs) + 220_000
                per_in_pad = max(0, math.ceil(per_in_op / 800) - 41 - per_in_data)
                if per_in_data + per_in_pad <= 9_950:
                    break
                t0b_inputs += 1
            t0b_tx_bytes = t0b_inputs * (41 + per_in_data + per_in_pad + 45)

        total_raw = tx['raw_proof_B'] + extra_bytes + t0b_bytes
        total_score = tx['score_bytes'] + gkr_tx_bytes + t0b_tx_bytes
        total_inputs = tx['n_inputs'] + gkr_inputs + t0b_inputs
        total_op = tx['total_op'] + extra_op + t0b_op
        # Real streaming Rust peak RAM: max(Tree0_fft_bytes, Tree1_fft_bytes) ~ 1.5 * (2*N0*8 + 2*leaves0*32)
        g0 = wb.whir_geometry(w)[0]
        real_ram_mb = round((2 * g0['N'] * 8 + 2 * g0['num_leaves'] * 32) / (1024.0 * 1024.0), 0)

        item = dict(
            name=name, m0=m0, rounds=len(w.fold_factors),
            lb0=w.log_inv_rate_0, log_n0=m0 + w.log_inv_rate_0,
            K=list(w.fold_factors), s=list(w.domain_shrink), Q=list(w.queries),
            m_fin=r['inputs']['mFinal'],
            lam_iop=r['lambdaIop'], binding=r['bindingRound'],
            lam_dkt=r['preprintDKT26']['lambdaIop'],
            raw_whir_B=tx['raw_proof_B'],
            extra_B=extra_bytes + t0b_bytes,
            total_raw_B=total_raw,
            total_score_B=total_score,
            total_inputs=total_inputs,
            total_op_M=round(total_op / 1e6, 2),
            whir_bits_ram_MB=tx['prover_ram_MB'],
            real_rust_ram_MB=real_ram_mb,
            fits_1tx=(total_score <= 100_000),
            whir_params=w.__dict__,
            air_spec=air.__dict__,
        )
        if best is None or item['total_score_B'] < best['total_score_B']:
            best = item
    return best


def main():
    # Exact GKR-LogUp costs (100% sound — no MLE(f*g) shortcut!)
    # BLAKE3 Quarter-G XOR4+Bus: 52,176 linear fractions -> d_lin = 16 (2^16 = 65,536!)
    #   - Pure linear-leaf [PH23] d=16:
    b3_lin_B, b3_lin_op, _ = gkr_linear_cost(16)
    #   - 4-frac batched leaf (d=14) + exact 13-rd deg-5 leaf sumcheck:
    b3_b4_B, b3_b4_op, _ = gkr_batched4_cost(16, 13)

    # SHA256-22 Spread8 (4 micro-steps/rd): 119,680 linear lookups -> d_lin = 17 (2^17 = 131,072!)
    s22_lin_B, s22_lin_op, _ = gkr_linear_cost(17)
    s22_b4_B, s22_b4_op, _ = gkr_batched4_cost(17, 13)

    # SHA256-44 FIPS Padded Spread8: 239,360 linear lookups -> d_lin = 18 (2^18 = 262,144!)
    s44_b4_B, s44_b4_op, _ = gkr_batched4_cost(18, 14)

    print("Exact Sound GKR-LogUp Costs (Goldilocks^3):")
    print(f"  BLAKE3 (52K fracs, d=16): Linear-Leaf = {b3_lin_B}B / {b3_lin_op/1e6:.2f}M op | 4-Frac+Deg5SC = {b3_b4_B}B / {b3_b4_op/1e6:.2f}M op")
    print(f"  SHA256-22 (120K fracs, d=17): Linear-Leaf = {s22_lin_B}B / {s22_lin_op/1e6:.2f}M op | 4-Frac+Deg5SC = {s22_b4_B}B / {s22_b4_op/1e6:.2f}M op")
    print(f"  SHA256-44 (240K fracs, d=18): 4-Frac+Deg5SC = {s44_b4_B}B / {s44_b4_op/1e6:.2f}M op")
    print()

    designs = [
        # M2-BLAKE3 variants
        ('M2-BLAKE3 [A2: 4-Frac GKR-LogUp + Deg5SC]', 19,
         wb.OuterAirSpec(name='blake3-gkr4', log_rows=13, width=32, next_cols=4, num_constraints=48, max_deg=4, has_shift=True, zk_mask_sumcheck=True),
         b3_b4_B, b3_b4_op, 0),
        ('M2-BLAKE3 [A1: Pure Linear GKR-LogUp]', 19,
         wb.OuterAirSpec(name='blake3-gkr-lin', log_rows=13, width=32, next_cols=4, num_constraints=48, max_deg=4, has_shift=True, zk_mask_sumcheck=True),
         b3_lin_B, b3_lin_op, 0),
        ('M2-BLAKE3 [B: 2-Phase LogUp Tree0a+0b]', 19,
         wb.OuterAirSpec(name='blake3-2ph', log_rows=13, width=48, next_cols=7, num_constraints=54, max_deg=5, has_shift=True, zk_mask_sumcheck=True),
         0, 0, 18),
        ('M2-BLAKE3 [C: Zero-Lookup Bitwise QG]', 21,
         wb.OuterAirSpec(name='blake3-bit-qg', log_rows=13, width=128, next_cols=32, num_constraints=110, max_deg=3, has_shift=True, zk_mask_sumcheck=True),
         0, 0, 0),
        # M2-SHA256-22 (22 Davies-Meyer compressions)
        ('M2-SHA256-22 [A2: 4-Frac GKR-LogUp]', 20,
         wb.OuterAirSpec(name='sha256-22-gkr4', log_rows=13, width=64, next_cols=36, num_constraints=96, max_deg=4, has_shift=True, zk_mask_sumcheck=True),
         s22_b4_B, s22_b4_op, 0),
        ('M2-SHA256-22 [B: 2-Phase LogUp]', 20,
         wb.OuterAirSpec(name='sha256-22-2ph', log_rows=13, width=96, next_cols=39, num_constraints=110, max_deg=5, has_shift=True, zk_mask_sumcheck=True),
         0, 0, 19),
        # M2-SHA256-44 (Full FIPS 180-4 2-block padded SHA256)
        ('M2-SHA256-44 [A2: FIPS Padded GKR-LogUp]', 21,
         wb.OuterAirSpec(name='sha256-44-gkr4', log_rows=14, width=64, next_cols=36, num_constraints=96, max_deg=4, has_shift=True, zk_mask_sumcheck=True),
         s44_b4_B, s44_b4_op, 0),
        # M2-Keccak-22 (FIPS 202 SHA3-256, Zero-Lookup Bit-Sliced 1-Phase)
        ('M2-Keccak-22 [C: FIPS 202 Zero-Lookup]', 22,
         wb.OuterAirSpec(name='keccak-22', log_rows=14, width=128, next_cols=64, num_constraints=180, max_deg=4, has_shift=True, zk_mask_sumcheck=True),
         0, 0, 0),
    ]

    all_out = {}
    configs = [
        ('Cons-128b_logN0<=27 (~2.5GB Rust RAM)', 27, True, 27, 28),
        ('Std-128b_logN0<=27 (~2.5GB Rust RAM)', 27, False, 27, 28),
        ('Cons-128b_logN0<=29 (Unconstrained RAM)', 29, True, 27, 28),
    ]

    for label, max_n0, cons, pf, pq in configs:
        print(f"================ {label} ================")
        all_out[label] = []
        for name, m0, air, eB, eOp, t0b in designs:
            res = optimize_whir_for_air(
                name, m0, air, max_log_n0=max_n0, conservative=cons,
                pow_fold=pf, pow_query=pq, extra_bytes=eB, extra_op=eOp, tree0b_m=t0b,
            )
            if res:
                all_out[label].append(res)
                print(f"{name:44s} | M0={m0} {res['rounds']}rd LB0={res['lb0']:2d} K={str(res['K']):9s} Q={str(res['Q']):12s} "
                      f"| lam={res['lam_iop']:6.2f} | raw={res['total_raw_B']:6d}B | score={res['total_score_B']:6d}B ({res['total_inputs']:2d} in) "
                      f"| op={res['total_op_M']:5.1f}M | rustRAM={res['real_rust_ram_MB']:5.0f}MB | 1TX={res['fits_1tx']}")
            else:
                print(f"{name:44s} | M0={m0} -> NO CONFIG FOUND (logN0<={max_n0})")
        print()

    out_path = os.path.join(os.path.dirname(__file__), 'sweep_results_exact.json')
    with open(out_path, 'w') as f:
        json.dump(all_out, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == '__main__':
    main()
