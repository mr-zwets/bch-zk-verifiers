#!/usr/bin/env python3
"""Parameter sweep for the M1 "private spend" verifier, layout a' (1 transaction, today's BCH rules).

Step 1 of the exp-params experiment (candidates E1, E2, E4 of RESEARCH-STARK-SCAN-2026-12-09.md).

Soundness: the existing accounting, unchanged. Every round term comes from the Track 8 calculator
(zk-verifier-bench research/pq-stark/design-t8/params8.py, imported, not copied): ALI, DEEP, batching,
one term per fold round, query. Johnson regime, proven bounds, powers batching. 32-byte digests, ZK on
(rc = 3, salt = 2), OOD PoW 0 (the generator refuses any other value). A candidate is kept only if
  * ALI and DEEP are >= 128 bits without PoW (they have no usable PoW site),
  * batch, every fold and query reach >= 128 bits with a PoW of at most 28 bits per site,
  * params8.soundness() on the final set (best m in 3..24) reports lambda_IOP >= 128.

Bytes: layout a' as built (onchain/gena.mjs, layouta.mjs). The model below is exact for the baseline
(Z128 cap 5: 98,690 B) and assumes the two code blobs keep their baseline size (18,638 B with ACC and
push headers). The measured runs in results/ check that assumption.
  HEAD  = 3 input caps + FRI caps + OOD values + PoW witnesses + NF + CTXW, with push headers
  CODE  = 2 inputs, baseline size
  FIN   = final polynomial + TBL
  QRY   = n queries of (rows + salts + FRI leaves + hint, full paths below the cap), n <= floor(10,000 / size)
  tx    = 44 + sum(unlocking + 43)

Op-cost of the QRY and FIN inputs: ESTIMATE, calibrated on the measured runs of this experiment (see OPC).
It is only used to flag plans; the measured runs decide.

usage: python3 sweep.py [--design-dir DIR]   writes sweep-table.md and sweep.json next to this file
Standard library only.
"""
import json
import math
import os
import subprocess
import sys
from dataclasses import replace, asdict

HERE = os.path.dirname(os.path.abspath(__file__))


def find_design_dir():
    if '--design-dir' in sys.argv:
        return sys.argv[sys.argv.index('--design-dir') + 1]
    if os.environ.get('T8_DESIGN_DIR'):
        return os.environ['T8_DESIGN_DIR']
    d = HERE
    for _ in range(8):
        d = os.path.dirname(d)
        for rel in ('zk-verifier-bench/research/pq-stark/design-t8', '../zk-verifier-bench/research/pq-stark/design-t8'):
            c = os.path.normpath(os.path.join(d, rel))
            if os.path.exists(os.path.join(c, 'params8.py')):
                return c
    raise SystemExit('params8.py not found: pass --design-dir or set T8_DESIGN_DIR')


DESIGN = find_design_dir()
sys.path.insert(0, DESIGN)
import params8 as p8  # noqa: E402
import bytes8 as b8   # noqa: E402

TARGET = 128.0
POW_CAP = 28
UNLOCK_MAX = 10_000
TX_MAX = 100_000
IN_OVH = 43            # outpoint 36 + sequence 4 + compact size 3 (unlocking >= 253 B)
TX_OVH = 44            # version, locktime, counts, one P2PKH output (measured: 98,690 - inputs)
CODE_BYTES = 9_322 + 9_316   # the two CODE inputs of the baseline (blob + ACC + push headers), ASSUMED constant
BASE = dict(tx=98_690, inputs=12, worst_pct=91.01)

# Op-cost estimates (BCHN-adjusted), calibrated on measurements of this experiment (results/*/grade-a.json):
#   QRY, 3 queries, rate 2^-9 / 2^-10 / 2^-12: 6.07M / 6.14M / 6.31M; QRY, 2 queries, 2^-9: 5.09M, 2^-12: 5.28M
#   -> fixed 3.115M + 0.986M per query at 2^-9; per rate step: fixed +34k, per query +15k
#   the fixed part holds the final-polynomial unpack (1.263M at length 256, scaled with the length)
#   one arity-8 fold is 127k of the per-query part; arity 16 measured 183k (candidate D); arity 2, 4 are scaled, not measured
#   FIN 3.72M (the A sums over the 94 opened values; does not shrink with the final polynomial)
OPC = dict(fixed=3_115_000, unpack_256=1_262_600, per_q=986_000, fold={1: 18_000, 2: 54_000, 3: 127_000, 4: 183_000},
           fixed_per_lb=34_000, per_q_per_lb=15_000, fin=3_720_000)


def push_len(n):
    return n + (1 if n <= 75 else 2 if n <= 255 else 3)


def layout(s):
    """Layout a' bytes for FriSet s (M1). Returns None if an input cannot fit."""
    g = b8.fri_geometry(b8.M1, s)
    R = len(g['rounds'])
    pb = b8.proof_bytes(b8.M1, s)
    pq = b8.per_query_full_path_bytes(b8.M1, s)
    cap_in = (2 ** s.cap) * 32
    pows = [(8, s.batch_pow)] + [(8 * R, s.commit_pow)] + [(8, s.query_pow)]
    head = push_len(3 * cap_in) + push_len(pb['ood_values']) + sum(push_len(n) for n, bits in pows if bits > 0) \
        + push_len(sum((2 ** min(s.cap, r['tree_h'])) * 32 for r in g['rounds'])) + push_len(32) + push_len(32)
    idx_b = math.ceil((g['heights'][0] + 1) / 8)
    tbl = s.Q * idx_b + 24 + R * 24 + 2 * 72 + 2 * 24
    fin = push_len(pb['final_poly']) + push_len(tbl)
    # one query: L_q (rows, salts, FRI leaves, hint) and PTH_q (full paths), two pushes
    lq = pq['leaves'] + pq['fri_leaves'] + 8
    per_q = push_len(lq) + push_len(pq['path_digests'] * 32)
    nmax = UNLOCK_MAX // per_q
    if nmax < 1 or head > UNLOCK_MAX or fin > UNLOCK_MAX:
        return dict(fits=False, head=head, fin=fin, per_q=per_q, nmax=nmax, why='HEAD > 10,000 B' if head > UNLOCK_MAX else
                    'FIN > 10,000 B' if fin > UNLOCK_MAX else 'one query > 10,000 B')
    full, rem = divmod(s.Q, nmax)
    plan = [nmax] * full + ([rem] if rem else [])
    n_in = 4 + len(plan)
    unl = head + CODE_BYTES + fin + s.Q * per_q
    tx = TX_OVH + unl + n_in * IN_OVH
    return dict(fits=tx <= TX_MAX, why='' if tx <= TX_MAX else 'tx > 100,000 B', head=head, fin=fin, per_q=per_q, nmax=nmax,
                plan=plan, inputs=n_in, tx=tx, proof=pb['total'], R=R, schedule=g['schedule'], top=g['heights'][0])


def qry_opcost_est(s, n, lay):
    g = b8.fri_geometry(b8.M1, s)
    d = s.log_blowup - 9
    fixed = OPC['fixed'] - OPC['unpack_256'] * (1 - (2 ** s.log_final_poly_len) / 256) + OPC['fixed_per_lb'] * d
    per_q = OPC['per_q'] - OPC['fold'][3] + sum(OPC['fold'][r['log_arity']] for r in g['rounds']) + OPC['per_q_per_lb'] * d
    cost = fixed + n * per_q
    budget = (41 + n * lay['per_q']) * 800
    return cost, budget


def min_pow_for(s):
    """Smallest PoW per site, over m in 3..24, that brings every round to TARGET with each site <= POW_CAP.
    Among feasible m: least total grinding work sum(2^bits). Returns None if no m works."""
    s0 = replace(s, query_pow=0, commit_pow=0, batch_pow=0, ood_pow=0, lookup_pow=0)
    best = None
    for m in p8.M_RANGE:
        raw = p8.rounds(b8.M1, s0, m)
        if raw['ali'] < TARGET or raw['deep'] < TARGET:
            continue
        need = lambda v: max(0, math.ceil(TARGET - v - 1e-9))   # noqa: E731
        bp, qp = need(raw['batch']), need(raw['query'])
        cp = max(need(v) for k, v in raw.items() if k.startswith('fold'))
        if max(bp, qp, cp) > POW_CAP:
            continue
        nfold = sum(1 for k in raw if k.startswith('fold'))
        work = 2 ** bp + nfold * 2 ** cp + 2 ** qp
        if best is None or work < best[0]:
            best = (work, m, bp, cp, qp)
    return best


def evaluate(lb, arity, lf, cap, Q):
    s = b8.FriSet(f'lb{lb}-a{arity}-lf{lf}-cap{cap}-q{Q}', log_blowup=lb, max_log_arity=arity, log_final_poly_len=lf, Q=Q,
                  query_pow=0, commit_pow=0, batch_pow=0, cap=cap)
    ck = b8.checks(b8.M1, s)
    if not (ck['strict_height']['ok'] and ck['hiding_budget']['ok'] and ck['rc_ge_D']['ok']):
        return None
    mp = min_pow_for(s)
    if mp is None:
        return None
    work, m_pick, bp, cp, qp = mp
    s = replace(s, batch_pow=bp, commit_pow=cp, query_pow=qp)
    snd = p8.soundness(b8.M1, s)
    assert snd['lam_iop'] >= TARGET - 0.005, (s, snd)   # rounded to 2 decimals by params8
    lay = layout(s)
    row = dict(lb=lb, arity=2 ** arity, lf=lf, cap=cap, Q=Q, bpow=bp, cpow=cp, qpow=qp, m=snd['m'], lam_iop=snd['lam_iop'],
               lam=snd['lam'], binding=snd['binding'], rounds=snd['rounds'], grind_log2=round(math.log2(work), 1),
               arity_grid=ck['arity_grid']['ok'], set=asdict(s), layout=lay)
    if lay.get('plan'):
        pcts = []
        for n in sorted(set(lay['plan'])):
            c, b = qry_opcost_est(s, n, lay)
            pcts.append((n, round(100 * c / b, 1)))
        row['qry_pct_est'] = pcts
        row['fin_pct_est'] = round(100 * OPC['fin'] / ((41 + lay['fin']) * 800), 1)
        row['opcost_est_ok'] = all(p <= 100 for _, p in pcts) and row['fin_pct_est'] <= 100
    return row


def generator_note(r):
    """What the a' generator (gena.mjs) has been run on before this experiment."""
    notes = []
    sched = r['layout'].get('schedule', [])
    if sched == [4]:
        notes.append("arity 16: first run in layout a' in this experiment (candidate D)")
    elif sched != [3]:
        notes.append(f"fold schedule {[2 ** a for a in sched]} never run in layout a'")
    return '; '.join(notes) or 'parameter change only'


def main():
    rows, dropped = [], []
    for lb in range(8, 15):
        for arity in (1, 2, 3, 4):
            for lf in range(3, 10):
                for cap in range(3, 8):
                    # smallest Q with a feasible PoW, then every Q up to the next multiple of the per-input count
                    qmin = None
                    for Q in range(8, 60):
                        r = evaluate(lb, arity, lf, cap, Q)
                        if r is not None:
                            qmin = Q
                            break
                    if qmin is None:
                        dropped.append(dict(lb=lb, arity=2 ** arity, lf=lf, cap=cap, why='no Q <= 59 reaches 128 bits with PoW <= 28'))
                        continue
                    first = evaluate(lb, arity, lf, cap, qmin)
                    nmax = max(first['layout'].get('nmax', 1), 1)
                    qtop = -(-qmin // nmax) * nmax
                    for Q in range(qmin, qtop + 1):
                        r = first if Q == qmin else evaluate(lb, arity, lf, cap, Q)
                        if r is None:
                            continue
                        if not r['layout'].get('plan'):
                            dropped.append(dict(lb=lb, arity=2 ** arity, lf=lf, cap=cap, Q=Q, why=r['layout']['why']))
                            continue
                        rows.append(r)
    # a larger max arity that gives the same fold schedule is the same verifier: keep one row
    seen, uniq = set(), []
    for r in rows:
        k = (r['lb'], tuple(r['layout']['schedule']), r['lf'], r['cap'], r['Q'])
        if k not in seen:
            seen.add(k)
            uniq.append(r)
    rows = uniq
    rows.sort(key=lambda r: (r['layout']['tx'], r['grind_log2']))
    base = evaluate(9, 3, 8, 5, 24)
    try:
        bench_commit = subprocess.check_output(['git', '-C', DESIGN, 'rev-parse', '--short', 'HEAD'], text=True).strip()
    except Exception:
        bench_commit = 'unknown'

    out = []
    P = out.append
    P('# exp-params step 1: calculator sweep for M1, layout a\' (1 transaction)')
    P('')
    P(f'Generated by `sweep.py`. Soundness from `params8.py` / `bytes8.py` (zk-verifier-bench at `{bench_commit}`), unchanged.')
    P('Every row: lambda_IOP >= 128 bits (Johnson regime, proven bounds, powers batching by BCIKS20 Thm 7.2 with the FRI step')
    P('of BATCHING-PROOF.md, internally reviewed only), 32-byte digests (digest term 128), ZK on, PoW <= 28 bits per site,')
    P('OOD PoW 0. PoW bits are the smallest that reach 128 for some m in 3..24. All byte figures here are PREDICTIONS.')
    P('The op-cost column is an ESTIMATE (calibrated on the measured runs in results/); "n: p%" is a QRY input with n queries,')
    P('"FIN p%" the FIN input; OVER = an input is estimated above its budget (41 + unlocking) x 800.')
    P('')
    bl = base['layout']
    P(f"Model check on the baseline (lb 9, arity 8, final 2^8, cap 5, Q 24): model {bl['tx']:,} B, {bl['inputs']} inputs; "
      f"measured 98,690 B, 12 inputs. Model PoW q/c/b {base['qpow']}/{base['cpow']}/{base['bpow']} "
      f"(as built: 24/2/20; the batch site needs only {base['bpow']}).")
    P('')
    hdr = ('| # | rate | folds | final | cap | Q | PoW q/c/b | m | lambda_IOP (binding) | proof B (p3b-v1, expected) | per query B | plan | inputs | tx B (predicted) | vs 98,690 | QRY op-cost est. | grinding log2 | LDE rows | generator |')
    sep = '|' + '---|' * 19

    def line(i, r):
        L = r['layout']
        plan = '+'.join(str(x) for x in L['plan']) if len(L['plan']) <= 3 else f"{L['plan'][0]}x{sum(1 for x in L['plan'] if x == L['plan'][0])}" + (f"+{L['plan'][-1]}" if L['plan'][-1] != L['plan'][0] else '')
        pct = ', '.join(f'{n}: {p}%' for n, p in r['qry_pct_est'])
        flag = '' if r['opcost_est_ok'] else ' OVER'
        fit = '' if L['fits'] else ' (tx > 100,000)'
        sch = 'x'.join(str(2 ** a) for a in L['schedule'])
        pct += f"; FIN {r['fin_pct_est']}%"
        return (f"| {i} | 2^-{r['lb']} | {sch} | 2^{r['lf']} | {r['cap']} | {r['Q']} | {r['qpow']}/{r['cpow']}/{r['bpow']} | {r['m']} | "
                f"{r['lam_iop']} ({r['binding']}) | {L['proof']:,} | {L['per_q']:,} | {plan} | {L['inputs']} | {L['tx']:,}{fit} | "
                f"{L['tx'] - BASE['tx']:+,} | {pct}{flag} | {r['grind_log2']} | 2^{L['top']} | {generator_note(r)} |")

    # Table 0: the smallest plans whose op-cost estimate fits, built FRI shape
    P('## Table 0: the 12 smallest plans whose op-cost estimate fits, built FRI shape (one arity-8 fold, final polynomial 2^8)')
    P('')
    P(hdr); P(sep)
    ok = [r for r in rows if r['layout']['schedule'] == [3] and r['lf'] == 8 and r['opcost_est_ok'] and r['layout']['fits']]
    for i, r in enumerate(ok[:12], 1):
        P(line(i, r))
    P('')
    # Table A: single arity-8 fold, final 2^8 (the shape the a' generator was built and tested on), cap 5
    P('## Table A: the built FRI shape (one arity-8 fold, final polynomial 2^8), cap 5: queries against query PoW and rate (E1, E2)')
    P('')
    P(hdr); P(sep)
    a_rows = [r for r in rows if r['layout']['schedule'] == [3] and r['lf'] == 8 and r['cap'] == 5]
    for i, r in enumerate(a_rows, 1):
        P(line(i, r))
    P('')
    P('## Table B: cap height (E4), built FRI shape: per (rate, cap) the smallest plan whose op-cost estimate fits (else the smallest)')
    P('')
    P(hdr); P(sep)
    i = 0
    for lb in range(8, 15):
        for cap in range(3, 8):
            c = [r for r in rows if r['layout']['schedule'] == [3] and r['lf'] == 8 and r['cap'] == cap and r['lb'] == lb]
            if c:
                i += 1
                P(line(i, min(c, key=lambda r: (not r['opcost_est_ok'], r['layout']['tx']))))
    P('')
    P('## Table C: fold arity and final-polynomial length (E4): per (rate, fold schedule, final length) the smallest plan whose op-cost estimate fits (else the smallest); top 40 by bytes')
    P('')
    P(hdr); P(sep)
    best = {}
    for r in rows:
        k = (r['lb'], tuple(r['layout']['schedule']), r['lf'])
        if k not in best or (r['opcost_est_ok'], -r['layout']['tx']) > (best[k]['opcost_est_ok'], -best[k]['layout']['tx']):
            best[k] = r
    for i, r in enumerate(sorted(best.values(), key=lambda r: (not r['opcost_est_ok'], r['layout']['tx']))[:40], 1):
        P(line(i, r))
    P('')
    P('## Dropped shapes')
    P('')
    why = {}
    for d in dropped:
        why.setdefault(d['why'], []).append(d)
    for k, v in why.items():
        ex = ', '.join(sorted({f"2^-{d['lb']}/a{d['arity']}/2^{d['lf']}/cap{d['cap']}" for d in v})[:12])
        P(f'- {k}: {len(v)} (examples: {ex})')
    P('')
    with open(os.path.join(HERE, 'sweep-table.md'), 'w') as fh:
        fh.write('\n'.join(out) + '\n')
    with open(os.path.join(HERE, 'sweep.json'), 'w') as fh:
        for r in rows:
            r.pop('set', None)
        fh.write('{"bench_commit": %s, "target": %s, "pow_cap": %s, "opc_model": %s,\n "baseline": %s,\n "rows": [\n' % (
            json.dumps(bench_commit), TARGET, POW_CAP, json.dumps(OPC), json.dumps(base)))
        fh.write(',\n'.join('  ' + json.dumps(r, separators=(',', ':')) for r in rows))
        fh.write('\n ],\n "dropped_count": %d\n}\n' % len(dropped))
    print('\n'.join(out[:14]))
    print(f'... {len(rows)} rows, {len(dropped)} dropped; wrote sweep-table.md, sweep.json')


if __name__ == '__main__':
    main()
