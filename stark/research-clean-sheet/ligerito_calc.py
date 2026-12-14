#!/usr/bin/env python3
"""
ligerito_calc.py — Exact 128-bit Soundness, Proof Byte Breakdown, and BCH-2026 CashVM
Cost Estimator for Ligerito ([NA25], ePrint 2025/1187) on M1 (2^14 raw / 2^16 ZK-stacked),
compared directly to baseline whir-m1-v2 (52,311 B total score, 36,452 B raw proof).

Every CashVM op-cost constant comes directly from patched-libauth benchmarks
(matching stock BCHN v29.1.0) in bench_results.json / whir_bits.py.
"""
import math
import json

lg = math.log2
P_GL = 2**64 - 2**32 + 1
LQ_GL3 = 3 * lg(P_GL)   # 192.0 bits
LQ_GF128 = 128.0        # GF(2^128)

# Measured patched-libauth CashVM op-costs (from bench_results.json & whir-m1-v2)
COSTS = {
    'gl3': {
        'base_B': 8, 'ext_B': 24, 'lq': LQ_GL3,
        'ext_mul': 9225,        # bench_results.json (whir-m1 MULE: 7,449 w/ OP_DEFINE hoisting, 9,225 standalone)
        'ext_mul_hoist': 7449,  # whir-m1 measured
        'ext_x_base': 2896,     # whir-m1 measured
        'ext_add': 1632,        # whir-m1 measured
        'base_mul': 576,        # bench_results.json
        'final_eval_128': 154900, # whir-m1 measured Kronecker-16 Horner
        'merkle_node': 5103,    # whir-m1 measured pruned Merkle 2-to-1
        'leaf_parse_per_base': 820,
    },
    'gf128': {
        'base_B': 16, 'ext_B': 16, 'lq': LQ_GF128,
        'ext_mul': 26101,       # bench_results.json: Spaced OP_MUL native 128B rep!
        'ext_mul_hoist': 26101,
        'ext_x_base': 26101,    # for GF(2^128) base; or ~2000 for GF(2^8)/GF(2^32) subfield
        'ext_add': 229,         # bench_results_opt.json: Spaced 128B OP_XOR!
        'base_mul': 26101,
        'final_eval_128': 128 * (26101 + 229) + 128 * 1500, # 128 Horner steps in spaced rep
        'merkle_node': 5103,
        'leaf_parse_per_base': 30000, # unpack 16B->128B (nibble LUT)
    }
}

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

def eval_ligerito_config(
    name, field, m_total,
    # Each round: (r_bits, log_inv_rate, queries, fold_pow, query_pow)
    # where m_i = 2^{r_bits} rows, n_i = 2^{remaining - r_bits} cols,
    # encoded columns N_col_i = n_i * 2^{log_inv_rate} = 2^{remaining - r_bits + log_inv_rate}.
    rounds_spec,
    regime='johnson',      # 'unique', 'johnson', 'capacity'
    use_ood=False,         # False = vanilla Ligerito (list union bound L_{i+1}), True = OOD-Ligerito (1 OOD/round)
    zk=True,
    outer_m1=True,
):
    fc = COSTS[field]
    lq = fc['lq']
    base_B = fc['base_B']
    ext_B = fc['ext_B']
    digest_B = 32
    salt_B = 16 if zk else 0

    # Build round geometry
    rem = m_total
    geom = []
    for idx, (r_bits, ell, q, fpow, qpow) in enumerate(rounds_spec):
        n_bits = rem - r_bits
        assert n_bits > 0
        log_ncol = n_bits + ell
        geom.append(dict(
            i=idx, r_bits=r_bits, rows=2**r_bits,
            n_bits=n_bits, cols=2**n_bits,
            ell=ell, rho=2.0**(-ell),
            log_ncol=log_ncol, N_col=2**log_ncol,
            tree_h=log_ncol, q=q, fpow=fpow, qpow=qpow,
        ))
        rem = n_bits
    m_final = rem
    final_len = 2 ** m_final

    # Soundness evaluation (optimizing Johnson slack mu_i per round)
    def eval_terms(mus):
        terms = {}
        L = []
        for g, mu in zip(geom, mus):
            if regime == 'unique':
                L.append(1.0)
            elif regime == 'capacity':
                # Conjectured list size up to capacity (non-proven, sensitivity only)
                L.append(1.0 / g['rho'])
            else:
                L.append(list_size_jb(mu, g['rho'], g['N_col']))

        for i, (g, mu) in enumerate(zip(geom, mus)):
            rho, N_col = g['rho'], g['N_col']
            # Proximity gap for folding `rows` rows of RS[N_col, cols] via tensor (r_bits binary folds)
            # or parameterized curve (rows-1 degree). Tensor = r_bits sequential binary folds (exact BCIKS20 Thm 7.4).
            if regime == 'unique':
                pg_err = lg(N_col) - lq
                terms[f'r{i}_fold_pg'] = -pg_err + g['fpow']
                theta = (1.0 + rho) / 2.0
            elif regime == 'capacity':
                pg_err = lg(N_col) - lq
                terms[f'r{i}_fold_pg'] = -pg_err + g['fpow']
                theta = rho + 0.01  # conjectured capacity delta = 1 - rho - eps
            else:
                # [BCIKS20] Thm 7.4 for each binary fold step (identical to whir_bits.py)
                a0 = A0(mu, rho, N_col, lq)
                b1 = B1(mu, rho, N_col, lq)
                terms[f'r{i}_fold_pg'] = -ladd(a0, b1) + g['fpow']
                theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * mu))

            # Query soundness:
            # In vanilla Ligerito (no OOD), next oracle M_{i+1} has list size L_{i+1} (or 1 at final clear poly).
            # Union bound over L_{i+1} candidates in M_{i+1}'s Johnson list costs log2(L_{i+1}) bits!
            L_next = 1.0 if (i == len(geom) - 1 or use_ood) else L[i + 1]
            terms[f'r{i}_query'] = -g['q'] * lg(theta) - lg(L_next) + g['qpow']

            # OOD disambiguation if enabled (not needed at final round since final poly is sent in clear)
            if use_ood and i < len(geom) - 1:
                L_n = L[i + 1]
                if L_n > 1.0:
                    ood_err = lg(0.5 * L_n * (L_n - 1.0)) + g['n_bits'] - lq
                    terms[f'r{i}_ood'] = -ood_err
                else:
                    terms[f'r{i}_ood'] = lq

            # Glue sumcheck (r_bits rounds, degree 2) + gamma batching of (1 + q_prev) claims
            terms[f'r{i}_sc'] = lq - lg(L[i] * 2.0)
            if i > 0:
                terms[f'r{i}_glue_batch'] = lq - lg(L[i] * (geom[i - 1]['q'] + 1))

        # Final polynomial check (L = 1)
        terms['final_sc'] = lq - lg(2.0)
        return terms

    best_lam = -1e9
    best_mus = [6] * len(geom)
    if regime == 'johnson':
        # Coordinate search over mu in 3..24
        mus = [8] * len(geom)
        for _ in range(4):
            for idx in range(len(geom)):
                best_m, best_v = mus[idx], -1e9
                for mu in range(3, 25):
                    if geom[idx]['rho'] - 2.0 * mu / geom[idx]['N_col'] <= 0:
                        continue
                    cand = list(mus); cand[idx] = mu
                    v = min(eval_terms(cand).values())
                    if v > best_v:
                        best_v, best_m = v, mu
                mus[idx] = best_m
        best_mus = mus
        terms = eval_terms(mus)
    else:
        terms = eval_terms(best_mus)

    lam_iop = min(terms.values())
    binding = min(terms, key=terms.get)

    # Proof byte breakdown (matching whir-m1-v2 exact outer M1 Zerocheck + Shift SC when outer_m1=True)
    # Outer M1 (whir-m1-v2 exact): 2,576 B (rt0 counted in roots below -> 2,544 B excluding rt0)
    outer_B = 2544 if (outer_m1 and field == 'gl3') else (round(2544 * (ext_B / 24.0)) if outer_m1 else 0)
    roots_B = len(geom) * digest_B
    # Per-round folding sumchecks (r_bits * 2 * ext_B) + optional OOD (ext_B) + PoW witnesses
    sc_B = sum(g['r_bits'] * 2 * ext_B for g in geom) + m_final * 2 * ext_B
    ood_B = (len(geom) - 1) * ext_B if use_ood else 0
    # PoW witnesses: 1 per binary fold step (or 1 per round) + 1 per query round
    n_pows = sum((g['r_bits'] if g['fpow'] > 0 else 0) + (1 if g['qpow'] > 0 else 0) for g in geom)
    pow_B = 8 * n_pows
    final_poly_B = final_len * ext_B

    leaves_B = 0
    salts_B = 0
    sibs_B = 0.0
    per_tree = []
    for g in geom:
        elem_B = base_B if g['i'] == 0 else ext_B
        leaf_B = g['rows'] * elem_B
        sibs = exp_siblings(g['q'], g['tree_h'])
        t_leaves = g['q'] * leaf_B
        t_salts = g['q'] * salt_B
        t_sibs = sibs * digest_B
        leaves_B += t_leaves
        salts_B += t_salts
        sibs_B += t_sibs
        per_tree.append(dict(
            tree=g['i'], h=g['tree_h'], q=g['q'], rows=g['rows'],
            leaf_B=leaf_B, sibs=round(sibs, 1),
            total_B=round(t_leaves + t_salts + t_sibs),
        ))

    raw_proof_B = round(outer_B + roots_B + sc_B + ood_B + pow_B + final_poly_B + leaves_B + salts_B + sibs_B + 2 * len(geom))

    # CashVM Op-Cost Estimator (calibrated directly to whir-m1-v2 measured 39.49M op-cost & bench_results.json!)
    # Fixed outer M1 (HEAD + CODE): in whir-m1-v2, HEAD(6.18M) + CODE(7.87M) = 14.04M (includes outer ZC+SH+AIR+W0+final_sc+transcript)
    # Scale by ext_mul ratio if gf128
    ext_scale = fc['ext_mul_hoist'] / 7449.0
    op_head_code = round(14_040_000 * ext_scale)

    # Per-tree CashVM op-cost:
    # 1. Pruned Merkle verification: exp_nodes * 5,103 + leaf SHA blocks * 420
    # 2. Leaf parsing: q * rows * (1 if i==0 else 3) * leaf_parse_per_base
    # 3. Column dot-product with fixed tensor r_i (NO per-query FRI twiddle POW_F!):
    #    - Tree 0 (base elements * EF tensor r_0): rows * (ext_x_base + ext_add)  [32 * (2896 + 1632) = 144,896 vs WHIR's ~310K FOLD_T0 + POW_F!]
    #    - Tree i>0 (EF elements * EF tensor r_i): rows * (ext_mul_hoist + ext_add) [16 * (7449 + 1632) = 145,296 vs WHIR's ~220K FOLD_T1 + POW_F!]
    # 4. Glue evaluation on final_poly:
    #    - For Tree 0 (q0 queries): MUST evaluate a_final(x_j) at ALL q0 Tree-0 points + tensor factor <pow(x_j^n1), r_1>!
    #      Cost = q0 * (final_eval_128 * (final_len/128) + r1_bits * ext_mul_hoist + 10_500 POW_F)!
    #    - For Final Tree (q_last queries): MUST evaluate a_final(y_k) at ALL q_last points!
    #      Cost = q_last * (final_eval_128 * (final_len/128) + 10_500 POW_F)!
    tree_ops = []
    total_sha = 542  # HEAD+CODE baseline
    for idx, g in enumerate(geom):
        elem_B = base_B if idx == 0 else ext_B
        leaf_B = g['rows'] * elem_B + salt_B
        leaf_sha_blocks = math.ceil((leaf_B + 9) / 64)
        nodes = exp_nodes(g['q'], g['tree_h'])
        op_merkle = nodes * fc['merkle_node'] + g['q'] * leaf_sha_blocks * 420
        n_parse = g['rows'] * (1 if idx == 0 else (3 if field == 'gl3' else 1))
        op_parse = g['q'] * n_parse * fc['leaf_parse_per_base']
        if idx == 0:
            op_dot = g['q'] * g['rows'] * (fc['ext_x_base'] + fc['ext_add'])
        else:
            op_dot = g['q'] * g['rows'] * (fc['ext_mul_hoist'] + fc['ext_add'])
        # Glue / final_poly evaluation at this tree's query points!
        op_glue_eval = g['q'] * (fc['final_eval_128'] * (final_len / 128.0) + 10_500 + 4 * fc['ext_mul_hoist'])
        tot_t = round(op_merkle + op_parse + op_dot + op_glue_eval)
        sha_t = round(nodes * 2 + g['q'] * leaf_sha_blocks)
        total_sha += sha_t
        tree_ops.append(dict(tree=idx, op_merkle=round(op_merkle), op_parse=round(op_parse),
                             op_dot=round(op_dot), op_glue_eval=round(op_glue_eval), total_op=tot_t, sha=sha_t))

    total_op = op_head_code + sum(x['total_op'] for x in tree_ops)

    # BCH-2026 TX Byte Score Estimator (matching whir-m1-v2 exact overhead model:
    # ~9,900 B code blob, ~240 B loader/input, 10,000 B/input max unlock, 800*(41+u) op-cost,
    # 41 B input header + 80 B funding output per input + ~350 B tx/output overhead).
    code_B = 9_600  # slightly simpler fold than WHIR (-300 B)
    # Count inputs needed by BOTH bytes and op-cost!
    # Head data = raw_proof_B - leaves - salts - sibs
    head_data_B = raw_proof_B - round(leaves_B + salts_B + sibs_B)
    # Estimate inputs: 1 HEAD + 1 CODE + tree shards (max 9,600 B data or 7.6M op-cost per input)
    tree_inputs = 0
    total_unlock_B = 0
    total_pad_B = 0

    # HEAD + CODE (2 inputs, similar to whir-m1-v2: HEAD ~8KB + CODE ~9.9KB)
    head_u_raw = head_data_B + 550
    head_op = round(6_180_000 * ext_scale)
    head_pad = max(0, math.ceil(head_op / 800) - 41 - head_u_raw)
    code_u_raw = code_B + 80
    code_op = round(7_870_000 * ext_scale)
    code_pad = max(0, math.ceil(code_op / 800) - 41 - code_u_raw)
    n_inputs = 2
    total_unlock_B += (head_u_raw + head_pad) + (code_u_raw + code_pad)
    total_pad_B += head_pad + code_pad
    if head_u_raw + head_pad > 10_000 or code_u_raw + code_pad > 10_000:
        # extra split needed
        extra_in = math.ceil((head_u_raw + head_pad) / 9600) - 1 + math.ceil((code_u_raw + code_pad) / 9600) - 1
        n_inputs += extra_in

    for pt, to in zip(per_tree, tree_ops):
        # Need to split tree into k shards so each shard <= 9,600 B unlock AND <= 7,700,000 op-cost
        # Note: if glue eval uses a_final (3,072 B), either HEAD/FIN does glue eval or shards carry a_final hash
        k_b = max(1, math.ceil((pt['total_B'] + 400) / 9_500))
        k_op = max(1, math.ceil((to['total_op'] + 250_000) / 7_500_000))
        k = max(k_b, k_op)
        # Recompute sharded siblings (sharding increases total siblings slightly as in whir-m1-v2!)
        q_per = pt['q'] / k
        g = geom[pt['tree']]
        sibs_sharded = k * exp_siblings(math.ceil(q_per), g['tree_h'])
        data_sharded = round(pt['q'] * (pt['leaf_B'] + salt_B) + sibs_sharded * digest_B)
        op_sharded = to['total_op'] + round((sibs_sharded - pt['sibs']) * fc['merkle_node']) + k * 220_000
        u_raw_total = data_sharded + k * 380
        u_op_needed = math.ceil(op_sharded / 800) - k * 41
        pad_t = max(0, u_op_needed - u_raw_total)
        n_inputs += k
        total_unlock_B += u_raw_total + pad_t
        total_pad_B += pad_t

    tx_B = 10 + n_inputs * 41 + total_unlock_B + 300
    funding_B = n_inputs * 80
    score_B = tx_B + funding_B
    fits_1tx = (tx_B <= 100_000)

    return dict(
        name=name, field=field, regime=regime, use_ood=use_ood,
        lam_iop=round(lam_iop, 2), binding=binding, mus=best_mus,
        raw_proof_B=raw_proof_B, final_poly_B=final_poly_B,
        leaves_salts_sibs_B=round(leaves_B + salts_B + sibs_B),
        total_op=total_op, total_sha=total_sha,
        n_inputs=n_inputs, total_pad_B=total_pad_B,
        tx_B=tx_B, score_B=score_B, fits_1tx=fits_1tx,
        per_tree=per_tree, tree_ops=tree_ops,
    )

if __name__ == '__main__':
    configs = [
        # 1. Paper-default Ligerito (unique decoding, rho=1/4, 128-bit, 2^16 ZK M1 over Gl3)
        # At rho=1/4 unique: theta = 5/8 = 0.625, -log2(theta) = 0.67807 bits/q -> need (128-26)/0.67807 = 151 queries!
        eval_ligerito_config(
            'Ligerito-PaperDefault (rho=1/4, Unique, Gl3)', 'gl3', 16,
            [(5, 2, 151, 22, 26), (4, 2, 151, 23, 26)],
            regime='unique', use_ood=False,
        ),
        # 2. Low-rate Ligerito-Unique (rho=2^-10, 2^-14, Unique decoding -> theta ~ 0.5005, 1.00 bit/q -> 103 queries!)
        eval_ligerito_config(
            'Ligerito-LowRate (Unique decoding, Gl3)', 'gl3', 16,
            [(5, 10, 103, 22, 26), (4, 14, 103, 23, 26)],
            regime='unique', use_ood=False,
        ),
        # 3. Vanilla Ligerito-RS (NO OOD) tuned to WHIR's exact low rates (rho0=2^-10, rho1=2^-14) under PROVEN Johnson!
        # Without OOD, R0 pays log2(L1) ~ 16.8 bits union bound -> needs +4 extra queries (25 vs 21)!
        eval_ligerito_config(
            'Ligerito-RS Vanilla (No OOD, Proven Johnson, Gl3)', 'gl3', 16,
            [(5, 10, 25, 22, 26), (4, 14, 15, 23, 26)],
            regime='johnson', use_ood=False,
        ),
        # 4. OOD-Ligerito-RS (adds 1 OOD sample -> eliminates log2(L1), same queries as WHIR: 21, 15!)
        eval_ligerito_config(
            'Ligerito-RS + OOD (Proven Johnson, Gl3, M0=16)', 'gl3', 16,
            [(5, 10, 21, 22, 26), (4, 14, 15, 23, 26)],
            regime='johnson', use_ood=True,
        ),
        # 5. Ligerito-RS + OOD at M0=14 (unblinded / raw M1 witness size comparison)
        eval_ligerito_config(
            'Ligerito-RS + OOD (Proven Johnson, Gl3, M0=14)', 'gl3', 14,
            [(4, 10, 21, 22, 26), (3, 14, 15, 23, 26)],
            regime='johnson', use_ood=True, zk=False,
        ),
        # 6. Ligerito-RS Capacity sensitivity (UNPROVEN, rho=1/16, 1/64 -> theta=rho)
        eval_ligerito_config(
            'Ligerito-RS (Conjectured Capacity, rho=2^-6/2^-8)', 'gl3', 16,
            [(5, 6, 18, 22, 26), (4, 8, 14, 23, 26)],
            regime='capacity', use_ood=True,
        ),
    ]

    print(f"{'Configuration':<50} | {'lam':>6} | {'Raw B':>7} | {'Op-Cost':>10} | {'In':>3} | {'Score B':>8} | {'1-TX?':>5}")
    print('-' * 105)
    for c in configs:
        print(f"{c['name']:<50} | {c['lam_iop']:>6.2f} | {c['raw_proof_B']:>7,} | {c['total_op']:>10,} | {c['n_inputs']:>3} | {c['score_B']:>8,} | {str(c['fits_1tx']):>5}")
    with open('/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet/ligerito_results.json', 'w') as f:
        json.dump(configs, f, indent=2)
