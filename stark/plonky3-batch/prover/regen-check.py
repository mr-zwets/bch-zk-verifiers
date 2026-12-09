#!/usr/bin/env python3
"""Regenerate every committed vector with a prover binary and compare it with the committed file.

  regen-check.py BIN [--tmp DIR] [--only SUBSTR] [--report OUT.json] [--ref-dir DIR] [--allow-unstable]
                 [VECTOR.json ...]

For each vector under vectors/{P3,Z128,S2,S4,S5,S7} (or the files given) the script reads `case`,
`set.name`, `shift`, `seed` and whether a tamper sweep was stored, runs

  BIN prove --case CASE --set SET --shift SHIFT --seed SEED [--sweep] --out TMP

and compares every field of the new file with the committed one, except the run-dependent fields
(VOLATILE) and fields that other tools appended to the committed file (s3_*, s4_*). Exit code 1 if
any vector differs. The thread count is whatever RAYON_NUM_THREADS says; run under nice.

--ref-dir DIR compares with DIR/<file name> instead of the committed file (the --tmp folder of an
earlier run, for example one made with another binary). Proofs with more than one table and ZK are
not reproducible above one thread (README, finding 7): compare those at RAYON_NUM_THREADS=1.
--allow-unstable still regenerates and reports those vectors but does not count a difference in them
as a failure.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile

VOLATILE = {"prove_ms", "peak_rss_kb_after_prove", "rayon_threads", "rust_verify_ms"}
HERE = os.path.dirname(os.path.abspath(__file__))


def committed():
    out = []
    for d in ("P3", "Z128", "S2", "S4", "S5", "S7"):
        p = os.path.join(HERE, "vectors", d)
        for f in sorted(os.listdir(p)):
            if f.endswith(".json") and not f.startswith("accept-"):
                out.append(os.path.join(p, f))
    return out


def main():
    args = sys.argv[1:]
    opt = {}
    for k in ("--tmp", "--only", "--report", "--ref-dir"):
        if k in args:
            i = args.index(k)
            opt[k] = args[i + 1]
            del args[i:i + 2]
    allow_unstable = "--allow-unstable" in args
    args = [a for a in args if a != "--allow-unstable"]
    binary, files = args[0], args[1:] or committed()
    if "--only" in opt:
        files = [f for f in files if opt["--only"] in f]
    tmp = opt.get("--tmp") or tempfile.mkdtemp(prefix="regen-check-")
    os.makedirs(tmp, exist_ok=True)
    rows, bad = [], 0
    for f in files:
        old = json.load(open(f))
        out = os.path.join(tmp, os.path.basename(f))
        cmd = [binary, "prove", "--case", old["case"], "--set", old["set"]["name"], "--shift", str(old["shift"]),
               "--seed", str(old["seed"]), "--out", out]
        if old.get("tamper_sweep") is not None:
            cmd.append("--sweep")
        r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        if r.returncode != 0:
            rows.append({"file": os.path.relpath(f, HERE), "same": False, "differs": ["prover exit %d" % r.returncode]})
            bad += 1
            print("FAIL %s: prover exit %d\n%s" % (f, r.returncode, r.stderr[-400:]))
            continue
        new = json.load(open(out))
        if "--ref-dir" in opt:
            old = json.load(open(os.path.join(opt["--ref-dir"], os.path.basename(f))))
        keys = [k for k in new if k not in VOLATILE]
        differs = [k for k in keys if old.get(k) != new[k]]
        # fields of the committed file that the prover no longer writes (appended ones are allowed)
        missing = [k for k in old if k not in new and not k.startswith(("s3_", "s4_"))]
        same = not differs and not missing
        unstable = len(new["log_heights"]) > 1 and new["set"]["zk"]
        excused = not same and unstable and allow_unstable
        bad += not same and not excused
        rows.append({"file": os.path.relpath(f, HERE), "same": same, "differs": differs + ["missing " + m for m in missing],
                     "proof_sha256": hashlib.sha256(bytes.fromhex(new["proof_hex"])).hexdigest(),
                     "instances": len(new["log_heights"]), "zk": new["set"]["zk"], "multi_table_zk": unstable})
        print("%s %s%s" % ("same" if same else "diff (multi-table ZK, allowed)" if excused else "DIFF", os.path.relpath(f, HERE),
                           "" if same else "  " + ",".join(differs + missing)))
    summary = {"binary_sha256": hashlib.sha256(open(binary, "rb").read()).hexdigest(),
               "rayon_threads": os.environ.get("RAYON_NUM_THREADS"), "compared_with": "ref-dir " + os.path.basename(os.path.normpath(opt["--ref-dir"])) if "--ref-dir" in opt else "committed vectors",
               "vectors": len(rows), "different": sum(not r["same"] for r in rows),
               "different_single_table_or_non_zk": sum(not r["same"] and not r["multi_table_zk"] for r in rows),
               "different_multi_table_zk": sum(not r["same"] and r["multi_table_zk"] for r in rows), "rows": rows}
    if "--report" in opt:
        json.dump(summary, open(opt["--report"], "w"), indent=1)
    print("regen-check: %d vectors, %d different (%d of them multi-table ZK), threads %s" % (
        len(rows), summary["different"], summary["different_multi_table_zk"], summary["rayon_threads"]))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
