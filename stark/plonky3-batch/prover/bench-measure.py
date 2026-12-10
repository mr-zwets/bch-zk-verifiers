#!/usr/bin/env python3
"""Determinism, prove time and peak memory of the `stmt` mode, per parameter set.

  bench-measure.py BIN --out REPORT.json [--sets Z128,Z128+cap=3,Z128+cap=5,Z128+cap=7]
                   [--det-threads 1,2,4,6] [--time-threads 1,6] [--runs 5] [--tmp DIR]

Determinism: for each set, three statements of tree T0 (the example outputs profiles) are proved in a
fresh process at every thread count of --det-threads, twice at the first one. The stark-vector-v1 file
must be byte-identical in all runs.

Time and memory: for each set and each thread count of --time-threads, --runs fresh processes prove one
statement. Recorded per run: `prove_ms` (the prove_batch call, from the prover), the wall time of the
whole process and its peak resident set size (ru_maxrss from wait4, which covers setup, proving,
self-verification and JSON writing).

One prover process runs at a time. Run under nice. Other load on the machine changes the timings.
"""
import hashlib
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENTS = [(17, 0, 400), (512, 2, 401), (1023, 3, 402)]  # (note, outputs profile, zk seed)


def run(binary, set_name, note, profile, zk_seed, threads, out, full=None):
    cmd = [binary, "stmt", "--tree", "0", "--note", str(note), "--outputs",
           os.path.join(HERE, "examples", "outputs-profile%d.json" % profile), "--zk-seed", str(zk_seed),
           "--set", set_name, "--profile", str(profile), "--out", out]
    if full:
        cmd += ["--full-out", full]
    env = dict(os.environ, RAYON_NUM_THREADS=str(threads))
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, status, ru = os.wait4(p.pid, 0)
    wall = time.monotonic() - t0
    p.returncode = os.waitstatus_to_exitcode(status)
    if p.returncode != 0:
        raise SystemExit("prover failed: %s" % " ".join(cmd))
    return wall, ru.ru_maxrss


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def main():
    args = sys.argv[1:]
    opt = {"--sets": "Z128,Z128+cap=3,Z128+cap=5,Z128+cap=7", "--det-threads": "1,2,4,6", "--time-threads": "1,6",
           "--runs": "5"}
    for k in ("--out", "--sets", "--det-threads", "--time-threads", "--runs", "--tmp"):
        if k in args:
            i = args.index(k)
            opt[k] = args[i + 1]
            del args[i:i + 2]
    binary = os.path.abspath(args[0])
    tmp = opt.get("--tmp") or tempfile.mkdtemp(prefix="bench-measure-")
    os.makedirs(tmp, exist_ok=True)
    sets = opt["--sets"].split(",")
    det_threads = [int(x) for x in opt["--det-threads"].split(",")]
    time_threads = [int(x) for x in opt["--time-threads"].split(",")]
    runs = int(opt["--runs"])
    version = json.loads(subprocess.run([binary, "version"], capture_output=True, text=True, check=True).stdout)
    report = {"binary_sha256": sha(binary), "prover": {k: version[k] for k in ("crate", "version", "plonky3", "srcSha256")},
              "machine": {"cpus": os.cpu_count(), "loadavg_start": os.getloadavg()[0]},
              "determinism": [], "measure": []}
    all_same = True
    for s in sets:
        tag = s.replace("+", "_").replace("=", "")
        for note, profile, zk_seed in STATEMENTS:
            hashes = {}
            for k, th in enumerate([det_threads[0]] + det_threads):
                out = os.path.join(tmp, "det-%s-%d-t%d-%d.json" % (tag, note, th, k))
                run(binary, s, note, profile, zk_seed, th, out)
                hashes["run %d, %d thread%s" % (k, th, "" if th == 1 else "s")] = sha(out)
            v = json.load(open(out))
            same = len(set(hashes.values())) == 1
            all_same &= same
            report["determinism"].append({"set": s, "note": note, "profile": profile, "zkSeed": zk_seed, "identical": same,
                                          "vector_sha256": hashes, "proofSha256": v["proofSha256"],
                                          "proof_bytes": len(v["proofHex"]) // 2})
            print("determinism %-11s note %4d: %d runs at threads %s -> %s (%d B)" % (
                s, note, len(hashes), det_threads, "identical" if same else "DIFFERENT", len(v["proofHex"]) // 2))
        for th in time_threads:
            rows = []
            for k in range(runs):
                out = os.path.join(tmp, "time-%s-t%d-%d.json" % (tag, th, k))
                wall, rss = run(binary, s, 17, 0, 500 + k, th, out, full=out + ".full")
                f = json.load(open(out + ".full"))
                rows.append({"prove_ms": f["prove_ms"], "process_wall_ms": round(wall * 1000), "process_peak_rss_kb": rss,
                             "rss_kb_after_prove": f["peak_rss_kb_after_prove"], "proof_bytes": f["sizes"]["total"]})
            med = lambda key: statistics.median(r[key] for r in rows)  # noqa: E731
            m = {"set": s, "threads": th, "runs": rows,
                 "prove_ms": {"median": med("prove_ms"), "min": min(r["prove_ms"] for r in rows), "max": max(r["prove_ms"] for r in rows)},
                 "process_wall_ms": {"median": med("process_wall_ms"), "min": min(r["process_wall_ms"] for r in rows),
                                     "max": max(r["process_wall_ms"] for r in rows)},
                 "process_peak_rss_kb_max": max(r["process_peak_rss_kb"] for r in rows)}
            report["measure"].append(m)
            print("measure     %-11s %d thread%s: prove %d ms median (%d-%d), process %d ms, peak RSS %.2f GB" % (
                s, th, " " if th == 1 else "s", m["prove_ms"]["median"], m["prove_ms"]["min"], m["prove_ms"]["max"],
                m["process_wall_ms"]["median"], m["process_peak_rss_kb_max"] / 1048576))
    report["machine"]["loadavg_end"] = os.getloadavg()[0]
    report["determinism_all_identical"] = all_same
    if "--out" in opt:
        json.dump(report, open(opt["--out"], "w"), indent=1)
        open(opt["--out"], "a").write("\n")
    print("bench-measure: determinism %s" % ("ALL IDENTICAL" if all_same else "DIFFERENCES"))
    sys.exit(0 if all_same else 1)


if __name__ == "__main__":
    main()
