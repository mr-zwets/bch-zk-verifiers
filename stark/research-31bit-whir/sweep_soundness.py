#!/usr/bin/env python3
"""Exact 128-bit provable Johnson soundness & byte sweeps for 31-bit WHIR, Circle-WHIR, and Circle FRI.
Uses zk-verifier-bench/stark/calc/whir_bits.py and stark_bits.py directly (no approximations).
"""
import math
import sys
sys.path.insert(0, '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc')
import whir_bits as wb
import stark_bits as sb

lg = math.log2

TWO_ADICITY = {
    'goldilocks': 32,
    'koalabear':  24,
    'babybear':   27,
    'm31':        31,  # Circle group |C(F_p)| = p + 1 = 2^31
}

def min_queries_for_round(rho, mu, target_bits, query_pow=28, regime='johnson'):
    if regime == 'unique':
        theta = (1.0 + rho) / 2.0
    else:
        theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * mu))
    if theta >= 1.0:
        return 9999
    need = max(0.0, target_bits - query_pow)
    return math.ceil(need / (-lg(theta)))

def check_field_ceiling(field, D, m0, lb0, k_tuple, ds_tuple, air, multifold_cons=True, regime='johnson', target=128.0):
    """Find minimum queries per round achieving >= target bits in given regime (pow_cap=28), or None if impossible."""
    log_n0 = m0 + lb0
    if log_n0 > TWO_ADICITY[field]:
        return None
    nr = len(k_tuple)
    # Build dummy params with large queries to check non-query terms and find best mus
    w_probe = wb.WhirParams(
        name='probe', field=field, D=D, m0=m0, log_inv_rate_0=lb0,
        fold_factors=k_tuple, domain_shrink=ds_tuple,
        ood_samples=(1,) * (nr - 1),
        queries=(50,) * nr,
        fold_pow=(28,) * nr,
        ood_pow=(28,) * (nr - 1),
        query_pow=(28,) * nr,
        comb_pow=(28,) * (nr - 1),
        caps=(0,) * nr,
        zk=True, row_blinding_var=True, zk_blinding_poly=False,
        folded_selector_lsb=True, whir_fold_libra_mask=True,
        salt_bytes=16, digest_bytes=32,
        multifold_conservative=multifold_cons,
    )
    try:
        geom = wb.whir_geometry(w_probe)
    except wb.Refused:
        return None

    # Search over mus (for each round, choose largest mu where all non-query terms >= target)
    # Since non-query terms are decreasing in mu and query count is decreasing in mu,
    # maximize mu per round subject to non-query terms >= target!
    p, _, _ = wb.FIELDS[field]
    lq = D * lg(p)
    best_cfg = None
    best_bytes = 10**9

    # Enumerate candidate mu tuples
    if nr == 1:
        mu_ranges = [range(3, 35)]
    elif nr == 2:
        mu_ranges = [range(3, 25), range(3, 25)]
    else:
        mu_ranges = [range(3, 18), range(3, 18), range(3, 18)]

    # Fast check: try max feasible mu per round first (since larger mu => smaller queries!)
    # Actually, ood_i and combine_i depend on L_{i+1} (mu_{i+1}), while fold_i depends on mu_i.
    # Let's check each round independently for upper bound on mu_i!
    valid_mus_per_r = []
    for i, g in enumerate(geom):
        valids = []
        for mu in mu_ranges[i]:
            if g['rho'] - 2.0 * mu / g['N'] <= 0:
                continue
            # Check fold_pg at this round with max fold_pow=28
            rho, N, k = g['rho'], g['N'], g['k']
            if regime == 'unique':
                fg = -(lg(N // 2) - lq) + 28
            elif regime == 'dkt26':
                c1 = wb.dkt_line_log2(mu, rho, N // 2) - lq
                mult = lg(max(2**k - 1, 1)) if multifold_cons else 0.0
                fg = -(c1 + mult) + 28
            else:
                a0 = wb.A0(mu, rho, N // 2, lq)
                b1 = wb.B1(mu, rho, N // 2, lq)
                coef = lg(max(2**k - 1, 1)) if multifold_cons else 0.0
                fg = -wb.ladd(coef + a0, coef + b1) + 28
            if fg >= target:
                valids.append(mu)
        if not valids:
            return None
        valid_mus_per_r.append(valids)

    # Take largest feasible mu in each round (and also test 1-2 smaller if ood/combine binds)
    from itertools import product
    cands = [v[-3:] for v in valid_mus_per_r]
    for mus in product(*cands):
        # Compute min queries for each round
        qs = tuple(min_queries_for_round(g['rho'], mu, target, 28, regime) for g, mu in zip(geom, mus))
        if any(q > 200 for q in qs):
            continue
        # Test with ood_pow=0, comb_pow=0 first, else bump to 28
        for aux_pow in (0, 28):
            w = wb.WhirParams(
                name=f'{field}^{D}-m{m0}-lb{lb0}-k{"".join(map(str,k_tuple))}',
                field=field, D=D, m0=m0, log_inv_rate_0=lb0,
                fold_factors=k_tuple, domain_shrink=ds_tuple,
                ood_samples=(1,) * (nr - 1),
                queries=qs,
                fold_pow=(28,) * nr,
                ood_pow=(aux_pow,) * (nr - 1),
                query_pow=(28,) * nr,
                comb_pow=(aux_pow,) * (nr - 1),
                caps=(0,) * nr,
                zk=True, row_blinding_var=True, zk_blinding_poly=False,
                folded_selector_lsb=True, whir_fold_libra_mask=True,
                salt_bytes=16, digest_bytes=32,
                multifold_conservative=multifold_cons,
            )
            terms = wb.evaluate_round_soundness(w, air, list(mus), regime=regime)
            lam = min(terms.values())
            if lam >= target:
                pb = wb.whir_proof_bytes(w, air, pruned=True)
                if pb['total'] < best_bytes:
                    best_bytes = pb['total']
                    best_cfg = (w, mus, lam, terms, pb)
                break
    return best_cfg

def max_attainable_bits(field, D, m0, lb0, k_tuple, ds_tuple, air, multifold_cons=True, regime='johnson'):
    """Compute maximum attainable lambda_IOP (even with huge queries, pow=28) to show hard field ceiling."""
    if m0 + lb0 > TWO_ADICITY[field]:
        return (-1.0, 'domain > 2-adicity')
    nr = len(k_tuple)
    w = wb.WhirParams(
        name='ceil', field=field, D=D, m0=m0, log_inv_rate_0=lb0,
        fold_factors=k_tuple, domain_shrink=ds_tuple,
        ood_samples=(1,) * (nr - 1),
        queries=(100,) * nr,
        fold_pow=(28,) * nr,
        ood_pow=(28,) * (nr - 1),
        query_pow=(28,) * nr,
        comb_pow=(28,) * (nr - 1),
        caps=(0,) * nr,
        zk=True, row_blinding_var=True, zk_blinding_poly=False,
        folded_selector_lsb=True, whir_fold_libra_mask=True,
        salt_bytes=16, digest_bytes=32,
        multifold_conservative=multifold_cons,
    )
    opt = wb.optimize_soundness(w, air, regime=regime)
    return (opt['lam_iop'], opt['binding'])

# ==============================================================================
# PART 1: HARD FIELD CEILING CHECK (BCIKS20 vs DKT26 vs Unique)
# ==============================================================================
air_m1 = wb.OuterAirSpec(name='M1-d13', log_rows=7, width=32, next_cols=12, num_constraints=51, max_deg=7, has_shift=True)
air_m2 = wb.OuterAirSpec(name='M2-BLAKE3', log_rows=13, width=32, next_cols=4, num_constraints=38, max_deg=5, has_shift=True)

print("=" * 110)
print("PART 1: MAX ATTAINABLE lambda_IOP (pow_cap=28, queries=100) — BCIKS20 Johnson vs DKT26 vs Unique")
print("=" * 110)
print(f"{'Config':34s} | {'Field^D':14s} | {'log2|F|':7s} | {'BCIKS20-cons':18s} | {'BCIKS20-std':18s} | {'DKT26-cons':16s} | {'Unique':10s}")
print("-" * 110)

test_fields = [
    ('goldilocks', 3),
    ('babybear', 5),
    ('babybear', 6),
    ('koalabear', 5),
    ('koalabear', 6),
    ('m31', 4),
    ('m31', 5),
    ('m31', 6),
]

for label, m0, lb0, ks, ds, air in [
    ('M1/G1 1-rd (m0=13,lb=12,k=6)', 13, 12, (6,), (), air_m1),
    ('M1/G1 1-rd (m0=13,lb=11,k=6)', 13, 11, (6,), (), air_m1),
    ('M1/G1 2-rd (m0=13,lb=8,k=5,3)', 13, 8, (5, 3), (1,), air_m1),
    ('M2 BLAKE3  (m0=19,lb=8,k=543)', 19, 8, (5, 4, 3), (1, 1), air_m2),
]:
    for field, D in test_fields:
        p, _, _ = wb.FIELDS[field]
        lq = D * lg(p)
        c_cons = max_attainable_bits(field, D, m0, lb0, ks, ds, air, True, 'johnson')
        c_std  = max_attainable_bits(field, D, m0, lb0, ks, ds, air, False, 'johnson')
        c_dkt  = max_attainable_bits(field, D, m0, lb0, ks, ds, air, True, 'dkt26')
        c_uniq = max_attainable_bits(field, D, m0, lb0, ks, ds, air, True, 'unique')
        fmt = lambda x: 'N>2-adic' if x[0] < 0 else f"{x[0]:6.2f} ({x[1][:9]})"
        print(f"{label:34s} | {field+'^'+str(D):14s} | {lq:7.2f} | {fmt(c_cons):18s} | {fmt(c_std):18s} | {fmt(c_dkt):16s} | {c_uniq[0]:6.2f}" if c_uniq[0]>=0 else
              f"{label:34s} | {field+'^'+str(D):14s} | {lq:7.2f} | {'N>2-adic':18s} | {'N>2-adic':18s} | {'N>2-adic':16s} | {'N>2-adic':10s}")
    print("-" * 110)

# ==============================================================================
# PART 2: EXHAUSTIVE SWEEP FOR TARGET A (M1 / G1: m0=13 and m0=14)
# ==============================================================================
print("\n" + "=" * 110)
print("PART 2: TARGET A (M1/G1) 128-BIT PROVABLE JOHNSON SWEEP (BCIKS20-cons & BCIKS20-std, pow_cap=28)")
print("=" * 110)

for regime_name, reg, cons in [
    ('BCIKS20 Conservative (leaderboard standard)', 'johnson', True),
    ('BCIKS20 Standard', 'johnson', False),
    ('DKT26 Preprint (sensitivity only)', 'dkt26', True),
]:
    print(f"\n--- Regime: {regime_name} ---")
    for m0 in (13, 14):
        print(f"  [m0 = {m0}]")
        for field, D in [('goldilocks', 3), ('babybear', 5), ('babybear', 6), ('koalabear', 5), ('koalabear', 6), ('m31', 5), ('m31', 6)]:
            best_1r = None
            best_2r = None
            # 1-round sweep: lb0 in 6..14, k0 in 4..8 (m_final = m0 - k0 in 5..9)
            for lb0 in range(6, 15):
                for k0 in range(4, 9):
                    if m0 - k0 < 4 or m0 - k0 > 9:
                        continue
                    res = check_field_ceiling(field, D, m0, lb0, (k0,), (), air_m1, cons, reg, 128.0)
                    if res and (best_1r is None or res[4]['total'] < best_1r[4]['total']):
                        best_1r = res
            # 2-round sweep: lb0 in 4..11, k0 in 4..7, k1 in 2..5, ds in 1..2
            for lb0 in range(4, 12):
                for k0 in range(4, 8):
                    for k1 in range(2, 6):
                        if m0 - k0 - k1 < 4 or m0 - k0 - k1 > 8:
                            continue
                        for ds0 in (1, 2):
                            res = check_field_ceiling(field, D, m0, lb0, (k0, k1), (ds0,), air_m1, cons, reg, 128.0)
                            if res and (best_2r is None or res[4]['total'] < best_2r[4]['total']):
                                best_2r = res
            for tag, res in [('1-rd', best_1r), ('2-rd', best_2r)]:
                if res is None:
                    print(f"    {field+'^'+str(D):13s} {tag}: IMPOSSIBLE (>=128b unattainable with pow<=28)")
                else:
                    w, mus, lam, terms, pb = res
                    pt_str = " + ".join(f"T{x['tree']}(q={x['queries']},L={x['leaves_B']}+S={x['siblings_B']}+salt={x['salts_B']})" for x in pb['per_tree'])
                    ram = wb.prover_ram_mb(w)
                    print(f"    {field+'^'+str(D):13s} {tag}: lb0={w.log_inv_rate_0:2d} k={list(w.fold_factors)} ds={list(w.domain_shrink)} q={list(w.queries)} mf={pb['m_final']} "
                          f"| lam={lam:6.2f} | proof={pb['total']:6,d} B (fp={pb['final_poly']:,d}, {pt_str}) | RAM={ram:6.1f}MB")

# ==============================================================================
# PART 3: EXHAUSTIVE SWEEP FOR TARGET B (M2 BLAKE3: m0=19 and m0=18)
# ==============================================================================
print("\n" + "=" * 110)
print("PART 3: TARGET B (M2 BLAKE3, zero-Poseidon) 128-BIT PROVABLE JOHNSON SWEEP (pow_cap=28)")
print("=" * 110)

for regime_name, reg, cons in [
    ('BCIKS20 Conservative (leaderboard standard)', 'johnson', True),
    ('BCIKS20 Standard', 'johnson', False),
    ('DKT26 Preprint (sensitivity only)', 'dkt26', True),
]:
    print(f"\n--- Regime: {regime_name} ---")
    for m0 in (19, 18):
        print(f"  [m0 = {m0}]")
        for field, D in [('goldilocks', 3), ('babybear', 5), ('babybear', 6), ('koalabear', 5), ('koalabear', 6), ('m31', 5), ('m31', 6)]:
            best_any = None
            best_ram16 = None  # RAM <= 12 GB (comparable to current M2 9.98 GB)
            # 2-round & 3-round sweeps
            schedules = []
            for k0 in range(5, 8):
                for k1 in range(4, 7):
                    if 5 <= m0 - k0 - k1 <= 8:
                        for ds0 in (1, 2):
                            schedules.append(((k0, k1), (ds0,)))
            for k0 in range(4, 7):
                for k1 in range(3, 6):
                    for k2 in range(2, 5):
                        if 5 <= m0 - k0 - k1 - k2 <= 8:
                            for ds0 in (1, 2):
                                for ds1 in (1, 2):
                                    schedules.append(((k0, k1, k2), (ds0, ds1)))
            for lb0 in range(5, 11):
                for ks, ds in schedules:
                    res = check_field_ceiling(field, D, m0, lb0, ks, ds, air_m2, cons, reg, 128.0)
                    if res:
                        ram = wb.prover_ram_mb(res[0])
                        if best_any is None or res[4]['total'] < best_any[4]['total']:
                            best_any = res
                        if ram <= 12000 and (best_ram16 is None or res[4]['total'] < best_ram16[4]['total']):
                            best_ram16 = res
            for tag, res in [('RAM<=12GB', best_ram16), ('Best-any ', best_any)]:
                if res is None:
                    print(f"    {field+'^'+str(D):13s} {tag}: IMPOSSIBLE")
                else:
                    w, mus, lam, terms, pb = res
                    ram = wb.prover_ram_mb(w)
                    # Note: pb['total'] includes outer_zc+shift+evals+whir, NOT GKR-LogUp (~9KB for GL3, ~7.5KB for D=5)
                    pt_str = " + ".join(f"T{x['tree']}(q={x['queries']},L={x['leaves_B']},S={x['siblings_B']})" for x in pb['per_tree'])
                    whir_only = pb['total'] - (pb['outer_zerocheck'] + pb['outer_shift_sc'] + pb['outer_evals'] + pb['outer_zk_mask'])
                    print(f"    {field+'^'+str(D):13s} {tag}: lb0={w.log_inv_rate_0:2d} k={list(w.fold_factors)} ds={list(w.domain_shrink)} q={list(w.queries)} mf={pb['m_final']} "
                          f"| lam={lam:6.2f} | WHIR={whir_only:6,d} B (tot={pb['total']:6,d}) | {pt_str} | RAM={ram:7.1f}MB")

# ==============================================================================
# PART 4: CIRCLE FRI (STWO-STYLE) vs PLONKY3 FRI AT 128-BIT PROVABLE JOHNSON
# ==============================================================================
print("\n" + "=" * 110)
print("PART 4: 31-BIT CIRCLE FRI (STWO-STYLE) vs GOLDILOCKS3 FRI AT 128-BIT PROVABLE JOHNSON (stark_bits.py)")
print("=" * 110)

def fri_soundness_generic(p, D, tables, s, regime='johnson'):
    lq = D * lg(p)
    rho = 2.0 ** (-s.log_blowup)
    g = sb.fri_geometry(tables, s)
    N = 2 ** g['heights'][0]
    th = sb.t_by_height(tables, s)
    top = max(th)

    best = None
    for m in range(3, 35):
        if rho - 2.0 * m / N <= 0:
            continue
        if regime == 'dkt26':
            Lmax = (m + 0.5) / math.sqrt(rho)
        else:
            Lmax = sb.list_size_adk(m, rho, N)

        r = {}
        # ALI
        r['ali'] = lq - lg(sum(Lmax * t.num_constraints for t in tables))
        # DEEP
        tot_deep = 0.0
        for t in tables:
            k = 2 ** (t.log_n + (1 if s.zk else 0))
            c = sb.num_chunks(t, s.zk)
            num = sb.deep_numerator(t.max_deg, k, c, k, 2, c)
            tot_deep += Lmax * Lmax * num
        r['deep'] = lq - lg(tot_deep) + s.ood_pow

        # Batch
        if regime == 'dkt26':
            c1 = sb.dkt_line_log2(m, rho, N) - lq
            tot_b = sum((t - 1) * (2 ** c1) for t in th.values())
            r['batch'] = -lg(tot_b) + s.batch_pow
        else:
            a0 = sb.A0(m, rho, N, lq)
            b1 = sb.B1(m, rho, N, lq)
            tot_b = sum((t - 1) * (2 ** a0 + 2 ** b1) for t in th.values())
            r['batch'] = -lg(tot_b) + s.batch_pow

        # Folds
        for i, fr in enumerate(g['rounds']):
            a = 2 ** fr['log_arity']
            coef = a if fr['rollin'] else (a - 1)
            if regime == 'dkt26':
                c1_r = sb.dkt_line_log2(m, rho, 2 ** fr['h_out']) - lq
                r[f'fold{i+1}'] = -(lg(coef) + c1_r) + s.commit_pow
            else:
                a0 = sb.A0(m, rho, N, lq)
                b1 = sb.B1(m, rho, N, lq)
                r[f'fold{i+1}'] = -sb.ladd(lg(coef) + a0 + 2 * (fr['h_out'] - g['heights'][0]), lg(a) + b1) + s.commit_pow

        # Query
        theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * m))
        r['query'] = -s.Q * lg(theta) + s.query_pow if theta < 1.0 else 0.0

        lam_iop = min(r.values())
        if best is None or lam_iop > best['lam_iop']:
            best = dict(m=m, lam_iop=lam_iop, binding=min(r, key=r.get), rounds=r)
    return best

def fri_proof_bytes_generic(base_B, tables, s):
    ext_B = base_B * s.D
    g = sb.fri_geometry(tables, s)
    # 1. Roots (with cap)
    # Commitment rounds: random, main, quotient (+ FRI rounds)
    crounds = sb.commitment_rounds(tables, s)
    n_commit_trees = sum(1 for _, in_p, _ in crounds if in_p)
    n_fri_trees = len(g['rounds'])
    roots_B = (n_commit_trees + n_fri_trees) * (2 ** s.cap) * s.digest
    # 2. Final poly
    fp_B = (2 ** s.log_final_poly_len) * ext_B
    # 3. OOD values
    ood_B = 0
    for _, _, mats in crounds:
        for mat in mats:
            ood_B += mat.points * mat.opened_per_point * ext_B
    # 4. Query leaves + salts + Merkle siblings (unpruned vs pruned)
    leaf_per_q = 0
    salt_per_q = 0
    sibs_unpruned = 0
    sibs_pruned = 0.0
    for _, in_p, mats in crounds:
        if not in_p:
            continue
        h = max(mat.log_h for mat in mats)
        cols = sum(mat.width for mat in mats)
        leaf_per_q += cols * base_B
        if s.zk:
            salt_per_q += s.salt * base_B  # or 16B salt
        sibs_unpruned += s.Q * max(h - s.cap, 0) * s.digest
        sibs_pruned += wb.exp_siblings(s.Q, h, s.cap) * s.digest
    # FRI round openings (arity a = 2^log_arity extension elements per query + salt)
    for fr in g['rounds']:
        a = 2 ** fr['log_arity']
        leaf_per_q += a * ext_B
        if s.zk:
            salt_per_q += 16
        sibs_unpruned += s.Q * max(fr['tree_h'] - s.cap, 0) * s.digest
        sibs_pruned += wb.exp_siblings(s.Q, fr['tree_h'], s.cap) * s.digest
    # Ensure 16B salt minimum for ZK on commit rounds
    if s.zk:
        salt_per_q = (n_commit_trees + n_fri_trees) * 16
    leaves_B = s.Q * leaf_per_q
    salts_B = s.Q * salt_per_q
    pow_B = 8 * (1 + (1 if s.batch_pow else 0) + (1 if s.commit_pow else 0) + (1 if s.ood_pow else 0))
    tot_unpruned = round(roots_B + fp_B + ood_B + leaves_B + salts_B + sibs_unpruned + pow_B)
    tot_pruned = round(roots_B + fp_B + ood_B + leaves_B + salts_B + sibs_pruned + pow_B)
    return dict(total_unpruned=tot_unpruned, total_pruned=tot_pruned, roots=roots_B, fp=fp_B, ood=ood_B,
                leaves=leaves_B, salts=salts_B, sibs_unpruned=round(sibs_unpruned), sibs_pruned=round(sibs_pruned),
                n_trees=n_commit_trees + n_fri_trees)

# M1 single-table FRI equivalent (log_n=10, width=16, deg=4 -> num_chunks=8 with zk, matching Plonky3 M1)
m1_fri_table_gl = [sb.Table('M1-P2', log_n=10, width=16, main_next=True, num_constraints=51, max_deg=4)]
# For 31-bit Poseidon2 (t=16 width=32 to keep 128-bit hash capacity = 8..9 elements)
m1_fri_table_31 = [sb.Table('M1-P2-31b', log_n=10, width=32, main_next=True, num_constraints=70, max_deg=4)]

for label, field, D, tables in [
    ('Plonky3 Goldilocks^3 (M1 t=8)', 'goldilocks', 3, m1_fri_table_gl),
    ('Circle FRI M31^4 QM31 (M1 t=16)', 'm31', 4, m1_fri_table_31),
    ('Circle FRI M31^5      (M1 t=16)', 'm31', 5, m1_fri_table_31),
    ('Circle FRI M31^6      (M1 t=16)', 'm31', 6, m1_fri_table_31),
    ('Circle FRI M31^6      (same w=16)', 'm31', 6, m1_fri_table_gl),
    ('2-adic FRI BabyBear^6 (same w=16)', 'babybear', 6, m1_fri_table_gl),
]:
    p, base_B, _ = wb.FIELDS[field]
    for reg in ('johnson', 'dkt26'):
        best = None
        max_lam = -1.0
        max_bind = ''
        for lb in range(2, 13):
            for lf in range(5, 9):
                for ar in (1, 2, 3, 4):
                    for cap in (0, 4, 5):
                        s_probe = sb.FriSet('p', D=D, log_blowup=lb, max_log_arity=ar, log_final_poly_len=lf,
                                            Q=100, query_pow=28, commit_pow=28, batch_pow=28, ood_pow=28,
                                            zk=True, rc=D, salt=4 if base_B==4 else 2, cap=cap, digest=32)
                        res = fri_soundness_generic(p, D, tables, s_probe, regime=reg)
                        if res and res['lam_iop'] > max_lam:
                            max_lam = res['lam_iop']
                            max_bind = res['binding']
                        if res and res['lam_iop'] >= 128.0:
                            # Find minimal Q
                            rho = 2.0 ** (-lb)
                            theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * res['m']))
                            if theta >= 1.0:
                                continue
                            q_min = math.ceil(max(0.0, 128.0 - 28.0) / (-lg(theta)))
                            s_opt = sb.FriSet('opt', D=D, log_blowup=lb, max_log_arity=ar, log_final_poly_len=lf,
                                              Q=q_min, query_pow=28, commit_pow=28, batch_pow=28, ood_pow=28,
                                              zk=True, rc=D, salt=4 if base_B==4 else 2, cap=cap, digest=32)
                            res2 = fri_soundness_generic(p, D, tables, s_opt, regime=reg)
                            if res2['lam_iop'] >= 128.0:
                                pb = fri_proof_bytes_generic(base_B, tables, s_opt)
                                if best is None or pb['total_pruned'] < best[2]['total_pruned']:
                                    best = (s_opt, res2, pb)
        if best is None:
            print(f"  {label:35s} [{reg:7s}]: IMPOSSIBLE (max lam_IOP = {max_lam:6.2f}, binding={max_bind})")
        else:
            s_opt, res2, pb = best
            print(f"  {label:35s} [{reg:7s}]: lb={s_opt.log_blowup:2d} lf={s_opt.log_final_poly_len} ar={s_opt.max_log_arity} cap={s_opt.cap} Q={s_opt.Q:2d} "
                  f"| lam={res2['lam_iop']:6.2f} | pruned={pb['total_pruned']:6,d} B (unpruned={pb['total_unpruned']:6,d} B; "
                  f"L={pb['leaves']:,d} S={pb['sibs_pruned']:,d} fp={pb['fp']:,d} ood={pb['ood']:,d} trees={pb['n_trees']})")
