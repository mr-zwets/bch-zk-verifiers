import json, sys, os, copy

CALC = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc/whir_bits.py'
SYS_JSON = '/home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/whir-m2-blake3/calc/m2-blake3-cons.system.json'

sys.path.insert(0, os.path.dirname(CALC))
import whir_bits

params0, meta0 = whir_bits.load_system(SYS_JSON)
res0 = whir_bits.calculate(params0, meta0, floor=128)
print("Baseline M2-BLAKE3 (M0=19, LB0=8, K=[5,4,3], Q=[26,17,14]):")
print(f"  meetsFloor={res0['meetsFloor']}, lamIOP={res0['lambdaIop']:.2f}, binding={res0['bindingRound']}")
pb0 = whir_bits.whir_proof_bytes(params0)
ram0 = whir_bits.prover_ram_mb(params0)
print(f"  WHIR proof bytes={pb0['total']} B (leaves={pb0['leaves']}, siblings={pb0['siblings']}, sumcheck={pb0['whir_sumchecks']}, final={pb0['final_poly']}), proverRAM={ram0:.0f} MB")

# Sweep M0 in [18, 19], 2-round and 3-round WHIR with conservative Johnson >= 128.0 bits!
# Note: actual tx score = WHIR_proof + outer(3,480) + GKR(9,000 for M19 / ~4,500 for M18) + code(14,728) + shared(1,600) + pads + tx_overhead
print("\nSweeping 128-bit conservative WHIR geometries for M0=19 and M0=18 (RAM <= 8000 MB):")
print(f"{'M0':>2} {'LB0':>3} {'K':>11} {'ds':>7} {'Q':>12} | {'lamIOP':>6} {'RAM_MB':>6} | {'whirB':>6} {'leaves':>6} {'merkle':>6} {'finB':>5} | {'estTx_vs_base':>13}")

configs = [
    # Baseline M0=19
    (19, 8, (5,4,3), (1,1), (26,17,14), (21,27,21), (28,28,27)),
    # M0=19 higher blowup (LB0=9, 10, 11) -> 2-round WHIR!
    (19, 9, (6,6),   (1,),  (22,15),    (28,28),    (28,28)),
    (19, 9, (6,5),   (1,),  (22,16),    (28,28),    (28,28)),
    (19, 9, (5,5,2), (1,1), (22,15,13), (28,28,28), (28,28,28)),
    (19, 9, (5,4,3), (1,1), (22,15,13), (28,28,28), (28,28,28)),
    (19, 10, (6,6),  (1,),  (19,14),    (28,28),    (28,28)),
    (19, 10, (6,6),  (2,),  (19,14),    (28,28),    (28,28)),
    (19, 10, (6,5),  (1,),  (19,14),    (28,28),    (28,28)),
    (19, 10, (6,5),  (2,),  (19,15),    (28,28),    (28,28)),
    (19, 10, (5,4,3),(1,1), (19,14,12), (28,28,28), (28,28,28)),
    (19, 11, (6,6),  (1,),  (17,13),    (28,28),    (28,28)),
    (19, 11, (6,6),  (2,),  (17,13),    (28,28),    (28,28)),
    # M0=18 (if BLAKE3 AIR cuts cells 2x: 4,096 x 32 instead of 8,192 x 32!)
    (18, 8, (5,4,2), (1,1), (26,17,14), (28,28,28), (28,28,28)),
    (18, 9, (6,5),   (1,),  (22,15),    (28,28),    (28,28)),
    (18, 9, (5,6),   (1,),  (22,15),    (28,28),    (28,28)),
    (18, 10, (6,5),  (1,),  (19,14),    (28,28),    (28,28)),
    (18, 10, (6,5),  (2,),  (19,14),    (28,28),    (28,28)),
    (18, 10, (5,6),  (1,),  (19,14),    (28,28),    (28,28)),
    (18, 11, (6,5),  (1,),  (17,13),    (28,28),    (28,28)),
    (18, 11, (6,5),  (2,),  (17,13),    (28,28),    (28,28)),
]

for m0, lb0, K, ds, Q_init, fp, qp in configs:
    # Auto-tune smallest Q that meets >= 128.0 conservative!
    best_r = None
    best_q = None
    q_list = list(Q_init)
    # Try adjusting queries around Q_init
    found = None
    for dq0 in range(-3, 4):
        for dq1 in range(-3, 4):
            dq2_rng = range(-3, 4) if len(K) == 3 else [0]
            for dq2 in dq2_rng:
                q_try = tuple([q_list[0]+dq0, q_list[1]+dq1] + ([q_list[2]+dq2] if len(K)==3 else []))
                if any(x < 8 for x in q_try): continue
                p = copy.deepcopy(params0)
                p.m0 = m0
                p.log_inv_rate_0 = lb0
                p.fold_factors = K
                p.domain_shrink = ds
                p.ood_samples = tuple([1] * (len(K) - 1))
                p.queries = q_try
                p.caps = tuple([0] * len(K))
                p.fold_pow = fp
                p.query_pow = qp
                p.ood_pow = tuple([0] * (len(K) - 1))
                p.comb_pow = tuple([0] * (len(K) - 1))
                p.multifold_conservative = True
                try:
                    r = whir_bits.calculate(p, meta0, floor=128)
                except Exception:
                    continue
                if not r['meetsFloor']: continue
                pb = whir_bits.whir_proof_bytes(p)
                if found is None or pb['total'] < found[0]:
                    found = (pb['total'], q_try, r, pb, whir_bits.prover_ram_mb(p))
    if found:
        tot, q_best, r, pb, ram = found
        delta_whir = tot - pb0['total']
        gkr_delta = -600 if m0 == 18 else 0 # d=14 vs d=15 saves 1 layer = 15*3*24 = ~1080 B
        est = 89161 + delta_whir + (-(15*72) if m0 == 18 else 0)
        print(f"{m0:2d} {lb0:3d} {str(list(K)):>11} {str(list(ds)):>7} {str(list(q_best)):>12} | {r['lambdaIop']:6.2f} {ram:6.0f} | {tot:6d} {pb['leaves']:6d} {pb['siblings']:6d} {pb['final_poly']:5d} | {est:7d} ({delta_whir:+6d}B)")
