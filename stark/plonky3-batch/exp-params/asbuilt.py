#!/usr/bin/env python3
"""exp-params: lambda for the parameter sets as run, rebuilt from the VK data of the real vectors (shape, DAG, set),
with the Track 8 calculator's own functions (params8.tables_from_vector, set_from_vector, shape_agrees, soundness).
Nothing is written into the bench repo.   usage: python3 asbuilt.py VECTOR.json...  > results/asbuilt.txt"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sweep  # noqa: E402  (finds the design dir and puts it on sys.path)
import params8 as p8  # noqa: E402
import bytes8 as b8   # noqa: E402

print('JB, powers batching by BCIKS20 Thm 7.2 (FRI step proved in BATCHING-PROOF.md; internally reviewed, not externally);')
print('digest term 128 (strict reading 127.21); best m in 3..24. Gate: lambda_IOP >= 128 and every PoW site <= 28 bits.')
for f in sys.argv[1:]:
    v = json.load(open(f))
    tables, s = p8.tables_from_vector(v), p8.set_from_vector(v)
    errs = p8.shape_agrees(v, tables, s)
    ck = b8.checks(tables, s)
    r = p8.soundness(tables, s)
    pows = dict(query=s.query_pow, commit=s.commit_pow, batch=s.batch_pow, ood=s.ood_pow)
    ok = r['lam_iop'] >= 128 and max(pows.values()) <= 28 and s.digest == 32 and s.zk and not errs
    print(f"{os.path.basename(f)}")
    print(f"   set: log_blowup {s.log_blowup}, max_log_arity {s.max_log_arity}, log_final_poly_len {s.log_final_poly_len}, Q {s.Q}, "
          f"PoW {pows}, cap {s.cap}, digest {s.digest} B, zk {s.zk} (rc {s.rc}, salt {s.salt})")
    print(f"   byte model's view of the VK equals the exported shape: {not errs}; fold schedule {b8.fri_geometry(tables, s)['schedule']}; "
          f"checks: strict height {ck['strict_height']['ok']}, hiding budget {ck['hiding_budget']['ok']}")
    print(f"   lambda_IOP {r['lam_iop']} (binding {r['binding']}, m={r['m']}); lambda {r['lam']}; rounds: {p8.fmt(r['rounds'])}")
    print(f"   gate (>= 128 bits, PoW <= 28 per site, 32-byte digests, ZK): {'MET' if ok else 'NOT MET'}")
