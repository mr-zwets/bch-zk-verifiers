#!/usr/bin/env python3
"""round-terms.py: the round terms of set B28 (and Z128 for comparison) recomputed from the printed theorems.

Second review of the candidate, 2026-12-09 (SOUNDNESS-T8-ADDENDUM-1.md section 14). Nothing is imported from the
calculator (zk-verifier-bench stark/calc/stark_bits.py) or from params8.py. Every figure is CALCULATED, NOT PROVED.

Formulas, as read in the sources:
  [ADK]     ePrint 2024/1553, Theorem 2 (list decoding), items 1 to 5:
              L = m / (rho - 2m/|D|);  eps1 = L/|G|;  eps2 = L^2 max{d(k+ - 1) + (k - 1), k + (f - 1) l + (k+ - 1)} / (|G| - |D u H|)
              eps3 = (m + 1/2)^7 |D|^2 / (3 rho^(3/2) |G|)
              eps_i = (t - 1) (eps3 / prod t_j^2 + (2m + 1)(|D| + 1) / (sqrt(rho) |G|))   (fold rounds)
              eps_k = (sqrt(rho) (1 + 1/2m))^Q
  [BCIKS20] ECCC TR20-083 revision 3, Theorem 7.2 (curves of degree l: l max(A0, B1)), Theorem 7.4 (affine spaces)
  [Sta23]   ethSTARK documentation 1.2 (ePrint 2021/582), Theorem 5 item 4, printed with t in place of t - 1:
              eps_i = eps3 / (t prod_{earlier} t_j^2) + (2m + 1)(n + 1) t / (q sqrt(rho))
            Theorem 6 and 8: a grinded round has error eps_i 2^(-z_i)  (the "+g bits" of each PoW site)
  T8        SOUNDNESS-T8.md Lemma 1 (|C| constraints folded by powers of alpha), Lemma 3 (powers batching: (t - 1)(A0 + B1))
Shape of M1 under both sets: trace 2^10 rows, doubled for ZK; 53 constraints of degree 4; 8 quotient chunks; 94 batched
openings; one arity-8 fold; Goldilocks cubic extension.

usage: python3 round-terms.py
"""
from fractions import Fraction as Fr
from math import log2

P = 2 ** 64 - 2 ** 32 + 1
Q3 = P ** 3


def lg(x):
    return log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x)


def terms(m, lb, q, pows, logn=10, zk=1, ncons=53, deg=4, chunks=8, t=94, arity=8):
    k = 2 ** (logn + zk)             # degree bound of the committed polynomials
    n = k * 2 ** lb                  # |D|
    rho = Fr(k, n)
    L = Fr(m) / (rho - Fr(2 * m, n))
    eps1 = L * ncons / Q3
    kp = k + 2
    numer = max(deg * (kp - 1) + (k - 1), k + (chunks - 1) * k + (kp - 1), deg * (k + 1) + (k - 1), (chunks + 1) * k + 1)
    eps2 = L * L * numer / Fr(Q3 - (n + k))
    lq = 3 * log2(P)
    a0 = 7 * log2(m + 0.5) + 2 * log2(n) - log2(3) + 1.5 * lb - lq       # log2 A0 = log2 eps3
    b1 = log2(2 * m + 1) + log2(n + 1) + 0.5 * lb - lq                   # log2 B1
    s = 300                                                               # shift to keep 2^x in float range
    add = lambda *xs: log2(sum(2 ** (x + s) for x in xs)) - s
    r = {
        'L': float(L), 'ali': -lg(eps1), 'deep': -lg(eps2),
        'batch': -(log2(t - 1) + add(a0, b1)),                            # T8 Lemma 3
        'batch_indep': -max(a0, b1),                                      # BCIKS20 Thm 7.4
        'fold1': -add(log2(arity - 1) + a0 - 2 * log2(arity), log2(arity) + b1),      # the calculator's form
        'fold1_adk': -(log2(arity - 1) + add(a0 - 2 * log2(arity), b1)),               # ADK item 4
        'fold1_sta': -add(a0 - log2(arity), log2(arity) + b1),                         # ethSTARK Thm 5 item 4
        'query': -q * (log2(1 + 1 / (2 * m)) - lb / 2),
    }
    r['tot'] = {'ali': r['ali'], 'deep': r['deep'], 'batch': r['batch'] + pows[0], 'fold1': r['fold1'] + pows[1], 'query': r['query'] + pows[2]}
    r['lam'] = min(r['tot'].values())
    r['bind'] = min(r['tot'], key=r['tot'].get)
    return r


SETS = {'B28 (lb 12, 18 queries, PoW batch/commit/query 28/13/23)': (12, 18, (28, 13, 23)),
        'Z128 (lb 9, 24 queries, PoW 20/2/24)': (9, 24, (20, 2, 24))}
for name, (lb, q, pows) in SETS.items():
    print(name)
    for m in (3, 4, 5, 6, 7, 8):
        r = terms(m, lb, q, pows)
        print(f"  m={m}: L {r['L']:.2f} | raw ali {r['ali']:.2f} deep {r['deep']:.2f} batch {r['batch']:.2f} fold1 {r['fold1']:.2f} query {r['query']:.2f}"
              f" | with PoW batch {r['tot']['batch']:.2f} fold1 {r['tot']['fold1']:.2f} query {r['tot']['query']:.2f} | lambda_IOP {r['lam']:.2f} ({r['bind']})")
    r = terms(5, lb, q, pows)
    raw = {k: r[k] for k in ('ali', 'deep', 'batch', 'fold1', 'query')}
    print(f"  m=5: fold1 by ADK item 4 {r['fold1_adk'] + pows[1]:.2f}, by ethSTARK Thm 5 item 4 {r['fold1_sta'] + pows[1]:.2f}; batch with independent challenges {r['batch_indep'] + pows[0]:.2f}")
    print(f"  m=5: PoW needed to reach 128: batch {128 - r['batch']:.2f}, fold1 {128 - r['fold1']:.2f}, query {128 - r['query']:.2f}")
    best = lambda f: max((f(terms(m, lb, q, pows)), m) for m in range(3, 40))
    none = best(lambda x: min(x[k] for k in raw))
    qonly = best(lambda x: min(min(x[k] for k in ('ali', 'deep', 'batch', 'fold1')), x['query'] + pows[2]))
    print(f"  no PoW credit at all: {none[0]:.2f} (m={none[1]}); PoW credited at the query site only: {qonly[0]:.2f} (m={qonly[1]})")
    # hiding conditions of p3-fri hiding_pcs.rs at the pin: mask height (LDE height >> log_blowup) / 2 >= 2 (Q + D points); rc >= D
    mask = (2 ** (10 + 1 + lb) >> lb) // 2
    print(f"  hiding: mask height {mask}; needed 2 (Q + 3 points) = {2 * (q + 6)} (trace, 2 points), {2 * (q + 3)} (quotient, random, 1 point); random codewords 3 >= D = 3; salt 2 elements")
