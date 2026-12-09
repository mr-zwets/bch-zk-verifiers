#!/usr/bin/env python3
"""Statement-level rejection cases for the benchmark statements, as a case file for `check` and for
the JS reference verifier (../verifier/verify-batch.mjs).

  bench-statement-cases.py --base A.json --same-note-t1 T.json --other-note B.json --other-set O.json --out CASES.json

All inputs are full vectors written by `stmt --full-out`: A is the statement under test; T is the same
note index and outputs in tree T1; B is another note of T0 with other outputs; O is A's statement
proved under another parameter set. Every proof here is an honest proof of its own statement. The
cases pair an honest proof with a statement it was not made for; all of them must be rejected.
The output is A's vector with these cases as its `tampered` list.
"""
import json
import sys

args = sys.argv[1:]
opt = {args[i]: args[i + 1] for i in range(0, len(args), 2)}
A, T, B, O = (json.load(open(opt[k])) for k in ("--base", "--same-note-t1", "--other-note", "--other-set"))
pa, pt, pb = A["public_values"][0], T["public_values"][0], B["public_values"][0]
assert pa[0:4] == pb[0:4] and pa[0:4] != pt[0:4], "A and B must share ROOT; T must have another ROOT"
P = 2**64 - 2**32 + 1
cases = [
    {"name": "statement: NF of another note", "public_values": [pa[0:4] + pb[4:8] + pa[8:12]]},
    {"name": "statement: NF[0] + 1", "public_values": [pa[0:4] + [str((int(pa[4]) + 1) % P)] + pa[5:12]]},
    {"name": "statement: CTX of other outputs", "public_values": [pa[0:8] + pb[8:12]]},
    {"name": "statement: ROOT of T1", "public_values": [pt[0:4] + pa[4:12]]},
    {"name": "statement: note of T1 (ROOT and NF of T1), proof for T0", "public_values": [pt]},
    {"name": "proof for T1 (same note index and outputs)", "replace": T["proof_hex"]},
    {"name": "proof of another note", "replace": B["proof_hex"]},
    {"name": "proof under another parameter set (%s)" % O["set"]["name"], "replace": O["proof_hex"]},
]
A["tampered"] = cases
A["tamper_sweep"] = {"cases": len(cases), "note": "statement-level cases from bench-statement-cases.py"}
json.dump(A, open(opt["--out"], "w"))
print("%d statement-level cases for %s (%s)" % (len(cases), A["case"].rsplit("@", 1)[0], A["set"]["name"]))
