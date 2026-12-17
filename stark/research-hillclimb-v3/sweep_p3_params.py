import json, sys, os, copy

CALC = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/calc/stark_bits.py'
VK_PATH = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/.cache/stark/sets/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/vk/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28.json'

sys.path.insert(0, os.path.dirname(CALC))
import stark_bits

tables, fri0, meta = stark_bits.load_vk(VK_PATH)

def math_max_sibs(H, capH, k):
    n = lambda d: min(1 << d, k)
    return sum(2*n(d) - n(d+1) for d in range(capH, H))

best = []
for lb in [10, 11, 12]:
    for arity in [1, 2, 3, 4]:
        for lf in range(3, 10):
            for q in range(14, 21):
                for cpow in [0, 14, 20, 28]:
                    f = copy.deepcopy(fri0)
                    f.log_blowup = lb
                    f.max_log_arity = arity
                    f.log_final_poly_len = lf
                    f.Q = q
                    f.query_pow = 28
                    f.commit_pow = cpow
                    f.batch_pow = 28
                    try:
                        res = stark_bits.calculate(tables, f, meta, floor=128)
                    except Exception:
                        continue
                    if not res['meetsFloor']:
                        continue
                    geom = stark_bits.fri_geometry(tables, f)
                    sched = geom['schedule']
                    top = geom['heights'][0]
                    fri_depths = [r['tree_h'] for r in geom['rounds']]
                    all_depths = [top, top, top] + fri_depths
                    # Exact L_q:
                    # For d28 (sched=[4]): 74*8 (592) + 3*16 (48) + 16*24 (384) + 16 (salt) + 96 (hints?) = 1136 B!
                    # Wait: check what the 96 B is! 96 = 4*24? No: 16*24=384, + 16 = 400. 1136 - 400 = 736.
                    # Wait: in trace/random/quotient: random(6) + trace(20) + quot(48) = 74 cols? Wait: 74*8 = 592 + 3*16 = 640!
                    # Difference 736 - 640 = 96 B! That's 12 u64s = 4 EF hints or something per query? Let's keep 736 + sum((2^a)*24+16)
                    fri_leaves_per_q = sum(((1 << a) * 24 + 16) for a in sched)
                    lq = 736 + fri_leaves_per_q
                    fin_b = (1 << lf) * 24
                    ood_b = 2256
                    # cap=5 full:
                    cap5_roots = len(all_depths) * 32 * 32
                    cap5_paths = q * sum((d - 5) for d in all_depths) * 32
                    tot_cap5 = cap5_roots + fin_b + ood_b + 380 + q * lq + cap5_paths
                    # cap=0 pruned math max:
                    cap0_roots = len(all_depths) * 32
                    cap0_paths_max = sum(math_max_sibs(d, 0, q) for d in all_depths) * 32
                    tot_cap0_max = cap0_roots + fin_b + ood_b + 380 + q * lq + cap0_paths_max
                    best.append((tot_cap0_max, tot_cap5, lb, lf, arity, sched, q, cpow, res['lambdaIop'], len(all_depths), lq, fin_b, cap5_roots+cap5_paths, cap0_roots+cap0_paths_max))
                    break

best.sort()
print(f"{'cap0Max':>8} {'cap5Full':>8} | lb lf arity sched          q cpow | lamIOP | nT   Lq  FIN  cap5M  cap0M")
seen = set()
for row in best[:20]:
    key = (row[2], row[3], tuple(row[5]), row[6])
    if key in seen: continue
    seen.add(key)
    print(f"{row[0]:8d} {row[1]:8d} | {row[2]:2d} {row[3]:2d}   {row[4]}   {str(row[5]):14s} {row[6]:2d} {row[7]:4d} | {row[8]:6.2f} | {row[9]:2d} {row[10]:4d} {row[11]:4d} {row[12]:6d} {row[13]:6d}")
