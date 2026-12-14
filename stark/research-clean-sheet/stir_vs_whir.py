#!/usr/bin/env python3
"""
stir_vs_whir.py — Exact Head-to-Head Comparison of STIR ([ACFY24], CRYPTO 2024 / ePrint 2024/390)
vs WHIR ([ACFY25], Eurocrypt 2025 / ePrint 2024/1586) on BCH-2026 CashVM for M1 (2^14 & 2^16),
under identical 128-bit PROVEN Johnson soundness ([BCIKS20] Thm 7.4) + Goldilocks^3 + SHA-256.
"""
import math
import json

lg = math.log2
P_GL = 2**64 - 2**32 + 1
LQ = 3 * lg(P_GL)  # 192.0 bits

# Exact patched-libauth CashVM op-costs (matching whir-m1-v2 & bench_results.json)
EXT_MUL = 7449     # whir-m1 hoisted MULE
EXT_ADD = 1632
EXT_X_BASE = 2896
BASE_MUL = 576
FOLD_PAIR = 13093
FINAL_128 = 154900
MERKLE_NODE = 5103
# Fp3 inversion via Itoh-Tsujii / Fermat in Goldilocks^3: 1 base inv (64 sq + ~10 mul ~ 45K) + ~12 EF muls (~90K) = ~135K
FP3_INV = 135_000

def exp_siblings(Q, d, cap=0):
    if d <= cap or Q <= 0:
        return 0.0
    tot = 0.0
    for l in range(d - cap):
        N = 2 ** (d - l)
        P = N // 2
        occ = N * (1.0 - (1.0 - 1.0 / N) ** Q)
        occp = P * (1.0 - (1.0 - 1.0 / P) ** Q)
        tot += 2.0 * occp - occ
    return tot

def exp_nodes(Q, d, cap=0):
    if d <= cap or Q <= 0:
        return 0.0
    tot = 0.0
    for l in range(d - cap):
        P = 2 ** (d - l - 1)
        tot += P * (1.0 - (1.0 - 1.0 / P) ** Q)
    return tot

def list_size_jb(mu, rho, N):
    denom = rho - 2.0 * mu / N
    return float('inf') if denom <= 0 else mu / denom

def A0(mu, rho, N, lq):
    return 7.0 * lg(mu + 0.5) + 2.0 * lg(N) - lg(3.0) - 1.5 * lg(rho) - lq

def B1(mu, rho, N, lq):
    return lg(2 * mu + 1) + lg(N + 1) - 0.5 * lg(rho) - lq

def ladd(*xs):
    mx = max(xs)
    return mx + lg(sum(2.0 ** (x - mx) for x in xs))

def eval_stir(
    name,
    m0,                 # log2 degree (16 for ZK-stacked M1, 14 for raw M1)
    lb0,                # initial log2(1/rho0)
    fold_ks,            # tuple of folding factors (k0, k1, ...)
    queries,            # tuple of queries (t0, t1, ...)
    fold_pow,           # tuple of fold PoW bits
    query_pow,          # tuple of query PoW bits
    mode='ml_outer',    # 'ml_outer' (Outer ZC+Shift + STIR PCS) or 'uni_air' (Univariate Plonky3-style AIR + STIR)
    zk=True,
    multifold_conservative=False,
):
    """
    Exact [ACFY24] STIR Johnson-regime soundness + wire bytes + CashVM op-cost (including
    exact Fill_i(u) + prod(u - z_j)^{-1} + DegCor quotienting on every queried leaf of Tree i+1!).
    """
    num_rounds = len(fold_ks)
    dom_shrink = (1,) * (num_rounds - 1)
    s_ood = (1,) * (num_rounds - 1)
    digest_B = 32
    salt_B = 16 if zk else 0
    base_B = 8
    ext_B = 24

    # Geometry
    geom = []
    m = m0
    ell = lb0
    for i in range(num_rounds):
        k = fold_ks[i]
        log_N = m + ell
        tree_h = log_N - k
        is_final = (i == num_rounds - 1)
        m_next = m - k
        log_N_next = 0 if is_final else (log_N - dom_shrink[i])
        ell_next = 0 if is_final else (log_N_next - m_next)
        geom.append(dict(
            i=i, is_final=is_final, m=m, ell=ell, rho=2.0**(-ell),
            log_N=log_N, N=2**log_N, k=k, leaf_elems=2**k,
            tree_h=tree_h, t=queries[i], s_ood=0 if is_final else s_ood[i],
            m_next=m_next, ell_next=ell_next,
            fpow=fold_pow[i], qpow=query_pow[i],
        ))
        m, ell = m_next, ell_next

    # Optimize Johnson slack mu_i per round (exact [ACFY24] Thm 4.1 + [BCIKS20] Thm 7.4)
    def eval_terms(mus):
        terms = {}
        L = [list_size_jb(mu, g['rho'], g['N']) for g, mu in zip(geom, mus)]
        for i, (g, mu) in enumerate(zip(geom, mus)):
            rho, N, k = g['rho'], g['N'], g['k']
            # Folding proximity gap ([BCIKS20] Thm 7.4 for 2^k-folding curve or k binary folds)
            a0 = A0(mu, rho, N // 2, LQ)
            b1 = B1(mu, rho, N // 2, LQ)
            coef = lg(max(2**k - 1, 1)) if multifold_conservative else 0.0
            terms[f'r{i}_fold_pg'] = -ladd(coef + a0, coef + b1) + g['fpow']

            # Query soundness
            theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * mu))
            terms[f'r{i}_query'] = -g['t'] * lg(theta) + g['qpow']

            if not g['is_final']:
                L_next = L[i + 1]
                # OOD sampling on g_{i+1} (degree 2^{m_next})
                ood_err = lg(0.5 * L_next * (L_next - 1.0)) + g['m_next'] - LQ
                terms[f'r{i}_ood'] = -ood_err
                # Quotienting / DegCor combination error ([ACFY24] Lemma 4.5: (|S_i| + 1) * L_next / |F|)
                s_size = g['s_ood'] + g['t']
                terms[f'r{i}_degcor'] = LQ - lg(L_next * (s_size + 1))
                # Degree-shift proximity gap on quotiented oracle f_{i+1} (with comb_pow = fpow grinding)
                terms[f'r{i}_quot_pg'] = -ladd(A0(mus[i+1], geom[i+1]['rho'], geom[i+1]['N'], LQ),
                                               B1(mus[i+1], geom[i+1]['rho'], geom[i+1]['N'], LQ)) + g['fpow']
        return terms

    mus = [8] * num_rounds
    for _ in range(4):
        for idx in range(num_rounds):
            best_m, best_v = mus[idx], -1e9
            for mu in range(3, 25):
                if geom[idx]['rho'] - 2.0 * mu / geom[idx]['N'] <= 0:
                    continue
                cand = list(mus); cand[idx] = mu
                v = min(eval_terms(cand).values())
                if v > best_v:
                    best_v, best_m = v, mu
            mus[idx] = best_m
    terms = eval_terms(mus)
    lam_iop = min(terms.values())
    binding = min(terms, key=terms.get)

    # Wire byte breakdown
    m_final = geom[-1]['m_next']
    final_len = 2 ** m_final
    final_poly_B = final_len * ext_B
    roots_B = num_rounds * digest_B
    ood_B = sum(g['s_ood'] * ext_B for g in geom)

    # STIR has NO folding sumcheck polynomials, BUT:
    # - In ml_outer mode: needs outer M1 Zerocheck + Shift (2,544 B) + 1 univariate-to-multilinear sumcheck (or direct MLE eval)
    #   Wait: STIR is univariate! To open an MLE on a univariate RS commitment without WHIR's folding sumcheck,
    #   you pay outer M1 (2,544 B) PLUS a univariate-sumcheck / Ans polynomial.
    # - In uni_air mode: Plonky3-style univariate AIR (no outer Zerocheck/Shift, instead DEEP-ALI 94 opened values = 2,256 B
    #   + Tree 0 commits to 17 main + 3 random + 8*3 quotient = 44 base lanes per row instead of 1 stacked lane!).
    if mode == 'ml_outer':
        outer_B = 2544
        # Prover sends Fill_i(X) coefficients in monomial basis (size |S_i| = t_i + s_ood EFs) to avoid O(t_i^2)
        # Lagrange interpolation on CashVM (verifier checks Fill_i(z_j) == y_j at the |S_i| points: cheaper than interpolating!).
        # Actually checking Fill_i(z_j) == y_j costs |S_i|^2 EF muls = 484 EF muls (~3.6M), vs Lagrange barycentric weights!
        # Let's include Fill_i(X) = (t_i + s_ood) * 24 B (optional; even 0 B if interpolated on-chain, op-cost is similar).
        fill_B = sum((g['t'] + g['s_ood']) * ext_B for g in geom[:-1])
        t0_elem_B = base_B
    else:
        # Univariate M1 AIR (from AIR-SPEC.md §3.5: 17 main + 3 rand + 8*3 quotient = 44 base elems/row,
        # folded by DEEP-ALI into 1 FRI/STIR base oracle of length 2^{11+lb0} — wait: to fold 44 cols BEFORE STIR R0,
        # you STILL have to open all 44 cols at the t_0 query positions of the main+quotient trees!
        # That's 44 * 8 = 352 B per row (or 2^k0 * 352 B if folded by k0? No, main/quotient open 1 row per query = 352 B + salt,
        # PLUS STIR Tree 0!). Even with optimal 1-tree stacked main+quotient, 1 row = 44*8 = 352 B/query -> wait: if k0=4,
        # 16 rows * 44 base = 5,632 B/leaf (insane!). So in uni_air, Tree 0 opens single rows (k0=0) at t_0 points:
        # 21 * (352 + 16) + sibs, OR folds at R0 after committing DEEP quotient!)
        outer_B = 94 * ext_B  # 94 DEEP-ALI opened values (AIR-SPEC.md §3.5)
        fill_B = sum((g['t'] + g['s_ood']) * ext_B for g in geom[:-1])
        t0_elem_B = base_B  # DEEP quotient oracle is EF (24B) in R0! Wait: main+quotient trees are separate!

    n_pows = sum((1 if g['fpow'] > 0 else 0) + (1 if g['qpow'] > 0 else 0) for g in geom)
    pow_B = 8 * n_pows

    leaves_B = 0
    salts_B = 0
    sibs_B = 0.0
    per_tree = []
    # Extra main+quotient tree for uni_air mode (opened at t_0 points of height 11 + lb0)
    extra_uni_B = 0
    extra_uni_op = 0
    if mode == 'uni_air':
        # Main (20 base = 160B) + Quotient (24 base = 192B) + 2*16B salt = 384 B/query at h = 11 + lb0 (21)
        # Wait: in uni_air, trace domain is 2^11 (ZK), so LDE height is 11 + lb0 = 21, and DEEP quotient is EF (24B/elem)!
        t0 = geom[0]['t']
        sibs_mq = exp_siblings(t0, 11 + lb0)
        extra_uni_B = round(t0 * (20 * 8 + 24 * 8 + 32) + 2 * sibs_mq * digest_B)
        extra_uni_op = round(2 * exp_nodes(t0, 11 + lb0) * MERKLE_NODE + t0 * (44 * 820 + 44 * EXT_X_BASE))

    for idx, g in enumerate(geom):
        elem_B = (ext_B if (mode == 'uni_air') else base_B) if idx == 0 else ext_B
        leaf_B = g['leaf_elems'] * elem_B
        sibs = exp_siblings(g['t'], g['tree_h'])
        t_l = g['t'] * leaf_B
        t_s = g['t'] * salt_B
        t_sib = sibs * digest_B
        leaves_B += t_l
        salts_B += t_s
        sibs_B += t_sib
        per_tree.append(dict(tree=idx, h=g['tree_h'], q=g['t'], leaf_B=leaf_B, sibs=round(sibs, 1),
                             total_B=round(t_l + t_s + t_sib)))

    raw_proof_B = round(outer_B + fill_B + roots_B + ood_B + pow_B + final_poly_B + leaves_B + salts_B + sibs_B + extra_uni_B + 2 * num_rounds)

    # CashVM Op-Cost Breakdown (EXACT STIR quotienting cost!)
    # 1. Fixed outer M1 (HEAD + CODE)
    op_fixed = 13_200_000 if mode == 'ml_outer' else 7_500_000  # uni_air has cheaper outer (no 11-rd ZC/SH, just 1 AIR eval + DEEP-ALI)

    # 2. Per-tree Merkle + Fold + STIR Quotienting!
    #    CRUCIAL STIR BOTTLENECK:
    #    For every round i >= 1 (Tree 1, Tree 2, ...):
    #    Before folding the 2^{k_i} points inside each of the t_i queried leaves of Tree i,
    #    the verifier MUST compute the STIR quotient:
    #      f_i(u) = DegCor( (g_i(u) - Fill_{i-1}(u)) / prod_{z in S_{i-1}}(u - z) )
    #    at ALL n_pts = t_i * 2^{k_i} queried points u!
    #    Per point u:
    #      - Evaluate Fill_{i-1}(u) of degree (s_prev - 1): (s_prev - 1) EF muls + (s_prev - 1) EF adds
    #      - Compute denom = prod_{z in S_{i-1}}(u - z): s_prev EF muls + s_prev EF adds
    #      - Batch inversion (Montgomery trick across all n_pts): 3 EF muls/pt + 1 FP3_INV total
    #      - DegCor factor (geometric series (1 - (r*u)^{s_prev})/(1 - r*u) or explicit): ~4 EF muls/pt
    #    PLUS verify Fill_{i-1}(z_j) == y_j at the s_prev = t_{i-1} + 1 points (prover-supplied Fill):
    #      s_prev * (s_prev - 1) EF muls!
    tree_ops = []
    total_quot_op = 0
    for idx, g in enumerate(geom):
        elem_B = (ext_B if mode == 'uni_air' else base_B) if idx == 0 else ext_B
        leaf_B = g['leaf_elems'] * elem_B + salt_B
        leaf_sha_blocks = math.ceil((leaf_B + 9) / 64)
        nodes = exp_nodes(g['t'], g['tree_h'])
        op_merkle = nodes * MERKLE_NODE + g['t'] * leaf_sha_blocks * 420
        n_base = g['leaf_elems'] * (1 if (idx == 0 and mode == 'ml_outer') else 3)
        op_parse = g['t'] * n_base * 820
        op_dom = g['t'] * 10_500
        if idx == 0 and mode == 'ml_outer':
            op_fold = g['t'] * ((2**(g['k']-1)) * (EXT_X_BASE + EXT_ADD + 800) + (2**(g['k']-1) - 1) * FOLD_PAIR)
        else:
            op_fold = g['t'] * (2**g['k'] - 1) * FOLD_PAIR

        op_quot = 0
        if idx > 0:
            s_prev = geom[idx - 1]['t'] + geom[idx - 1]['s_ood']
            n_pts = g['t'] * g['leaf_elems']
            # Verify Fill_{idx-1} at s_prev points
            op_fill_chk = s_prev * (s_prev - 1) * (EXT_MUL + EXT_ADD)
            # Quotient at all n_pts leaf coordinates (using Montgomery batch inversion!)
            ef_muls_per_pt = (s_prev - 1) + s_prev + 3 + 4
            ef_adds_per_pt = (s_prev - 1) + s_prev + 2
            op_quot_pts = n_pts * (ef_muls_per_pt * EXT_MUL + ef_adds_per_pt * EXT_ADD) + FP3_INV
            op_quot = op_fill_chk + op_quot_pts
            total_quot_op += op_quot

        op_final = 0
        if g['is_final']:
            op_final = g['t'] * FINAL_128 * (final_len / 128.0)

        tot_t = round(op_merkle + op_parse + op_dom + op_fold + op_quot + op_final)
        tree_ops.append(dict(tree=idx, op_merkle=round(op_merkle), op_fold=round(op_fold),
                             op_quot=round(op_quot), op_final=round(op_final), total_op=tot_t))

    total_op = round(op_fixed + extra_uni_op + sum(x['total_op'] for x in tree_ops))

    # BCH-2026 TX Score Estimator (both byte-bound AND op-cost-bound!)
    code_B = 11_200  # STIR needs extra Fill/quotient/batch-inv code (~+1.3 KB over WHIR)
    # Minimum total unlocking bytes forced by op-cost alone: ceil(total_op / 800)
    min_unlock_by_op = math.ceil(total_op / 800)
    # Raw unlocking bytes needed by proof + code + per-input loader
    est_inputs_by_op = math.ceil(total_op / 7_500_000)
    est_inputs_by_bytes = math.ceil((raw_proof_B + code_B + 2500) / 9_500)
    n_inputs = max(est_inputs_by_op, est_inputs_by_bytes)
    raw_unlock_total = raw_proof_B + code_B + n_inputs * 350
    total_unlock_B = max(raw_unlock_total, min_unlock_by_op - n_inputs * 41)
    pad_B = max(0, total_unlock_B - raw_unlock_total)
    tx_B = 10 + n_inputs * 41 + total_unlock_B + 300
    score_B = tx_B + n_inputs * 80
    fits_1tx = (tx_B <= 100_000)

    return dict(
        name=name, mode=mode, m0=m0, fold_ks=fold_ks, queries=queries,
        lam_iop=round(lam_iop, 2), binding=binding, mus=mus,
        raw_proof_B=raw_proof_B, fill_B=fill_B, final_poly_B=final_poly_B,
        total_op=total_op, total_quot_op=round(total_quot_op),
        n_inputs=n_inputs, pad_B=pad_B, tx_B=tx_B, score_B=score_B, fits_1tx=fits_1tx,
        tree_ops=tree_ops,
    )

if __name__ == '__main__':
    configs = [
        # 1. STIR (ml_outer, M0=16) matching whir-m1-v2 exact geometry K=(5,4), Q=(21,15), LB0=10
        eval_stir('STIR-ML (M0=16, K=(5,4), Q=(21,15), LB0=10)', 16, 10, (5, 4), (21, 15), (22, 23), (26, 26), mode='ml_outer', zk=True),
        # 2. STIR (ml_outer, M0=16) shrinking Tree-1 leaf size to k1=2 (4 elems/leaf -> 4x fewer quotient pts!) with 3 rounds K=(5,2,2)
        eval_stir('STIR-ML 3-rd (M0=16, K=(5,2,2), Q=(21,15,13))', 16, 10, (5, 2, 2), (21, 15, 13), (22, 23, 23), (26, 26, 26), mode='ml_outer', zk=True),
        # 3. STIR (ml_outer, M0=16) shrinking k1=2 with larger final poly (512 EFs, 2 rounds K=(5,2))
        eval_stir('STIR-ML 2-rd (M0=16, K=(5,2), fin=512)', 16, 10, (5, 2), (21, 15), (22, 23), (26, 26), mode='ml_outer', zk=True),
        # 4. STIR (ml_outer, M0=14 unblinded) K=(4,3), Q=(21,15), LB0=10
        eval_stir('STIR-ML (M0=14 raw, K=(4,3), Q=(21,15), LB0=10)', 14, 10, (4, 3), (21, 15), (22, 23), (26, 26), mode='ml_outer', zk=False),
        # 5. STIR (Univariate Plonky3-style AIR for M1: trace 2^11, DEEP quotient + STIR K=(3,3))
        eval_stir('STIR-UniAIR (M1 2^11 trace, K=(3,3), Q=(22,17))', 11, 10, (3, 3), (22, 17), (22, 23), (26, 26), mode='uni_air', zk=True),
    ]

    print(f"{'Configuration':<48} | {'lam':>6} | {'Raw B':>7} | {'Quot Op':>10} | {'Total Op':>11} | {'Pad B':>7} | {'In':>3} | {'Score B':>8} | {'1-TX?':>5}")
    print('-' * 125)
    for c in configs:
        print(f"{c['name']:<48} | {c['lam_iop']:>6.2f} | {c['raw_proof_B']:>7,} | {c['total_quot_op']:>10,} | {c['total_op']:>11,} | {c['pad_B']:>7,} | {c['n_inputs']:>3} | {c['score_B']:>8,} | {str(c['fits_1tx']):>5}")
    print(f"\nBaseline whir-m1-v2 (measured):                  | 128.94 |  36,452 |          0 |  39,492,239 |   1,537 |   6 |   52,311 |  True")
    with open('/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/stir_results.json', 'w') as f:
        json.dump(configs, f, indent=2)
