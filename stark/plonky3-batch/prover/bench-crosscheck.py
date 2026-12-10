#!/usr/bin/env python3
"""Independent check of the benchmark trees and of `stmt` vectors (TREE.md, BENCH.md).

  bench-crosscheck.py <design-t8 dir> --tree TREE.json [--tree TREE.json ...] [VECTOR.json ...]

<design-t8 dir> is zk-verifier-bench research/pq-stark/design-t8: its air8_ref.py supplies Poseidon2
(`perm`), written from AIR-SPEC and sharing no code with the Rust prover.

- Each TREE.json (written by `pq-stark-batch-prover tree --tree T --notes --out TREE.json`) is rebuilt
  here from the definition in TREE.md: seed, every note's leaf index, nullifier and leaf, and ROOT.
- Each VECTOR.json (stark-vector-v1, written by `stmt`) is checked against its tree file and its own
  outputs: publicValues = ROOT, NF of the note, CTX lanes of SHA-256(serialization of the outputs);
  `ctx` and `proofSha256` are recomputed; the sections must tile the proof with whole units.
Exit code 1 on any mismatch.
"""
import hashlib
import json
import struct
import sys

ref_dir = sys.argv[1]
sys.path.insert(0, ref_dir)
import air8_ref as A  # noqa: E402

P = 2**64 - 2**32 + 1
DOMAIN = b"verifier.cash/stark/private-spend/tree/v1"
DEPTH, LOG_NOTES = 30, 10
SUB = DEPTH - LOG_NOTES
TAG_NF = 0x76632E6E66763031
UNIT = {"lane": 8, "ext": 24, "digest": 32, "pow": 8, "count": 2, "bytes": 1}


def sha(*parts):
    return hashlib.sha256(b"".join(parts)).digest()


def lanes(h):
    return [int.from_bytes(h[8 * k:8 * k + 8], "little") % P for k in range(4)]


def H(a, b):
    return A.perm(a + b)[:4]


def build(t):
    seed = sha(DOMAIN, struct.pack("<I", t))
    empty = [[0, 0, 0, 0]]
    for d in range(SUB):
        empty.append(H(empty[d], empty[d]))
    notes, level = [], []
    for i in range(1 << LOG_NOTES):
        ib = struct.pack("<I", i)
        nk, r = lanes(sha(seed, b"nk", ib)), lanes(sha(seed, b"r", ib))
        low = int.from_bytes(sha(seed, b"pos", ib)[:4], "little") % (1 << SUB)
        nf = A.perm(nk + [0, 0, 0, TAG_NF])[:4]
        leaf = H(nf, r)
        node = leaf
        for d in range(SUB):
            node = H(empty[d], node) if (low >> d) & 1 else H(node, empty[d])
        level.append(node)
        notes.append({"note": i, "leafIndex": (i << SUB) | low, "nf": nf, "leaf": leaf})
    while len(level) > 1:
        level = [H(level[2 * k], level[2 * k + 1]) for k in range(len(level) // 2)]
    return seed, notes, level[0]


def serialize(outputs):
    s = struct.pack("<I", len(outputs))
    for o in outputs:
        t = o.get("token")
        cat, com, amount = b"", b"", 0
        if t:
            cat = bytes.fromhex(t["category"])[::-1]
            cap = t.get("capability")
            cat += {"mutable": b"\x01", "minting": b"\x02"}.get(cap, b"")
            com = bytes.fromhex(t.get("commitment", ""))
            amount = int(t.get("amount", "0"))
        lb = bytes.fromhex(o["lockingBytecode"])
        s += struct.pack("<Q", int(o["valueSatoshis"])) + bytes([len(cat)]) + cat + struct.pack("<H", len(com)) + com
        s += struct.pack("<Q", amount) + struct.pack("<I", len(lb)) + lb
    return s


def main():
    args = sys.argv[2:]
    trees, vectors, ok = {}, [], True
    i = 0
    while i < len(args):
        if args[i] == "--tree":
            f = args[i + 1]
            i += 2
            d = json.load(open(f))
            seed, notes, root = build(d["tree"])
            I = lambda xs: [int(x) for x in xs]  # noqa: E731
            same_notes = len(d.get("notes", [])) == len(notes) and all(
                n["note"] == m["note"] and n["leafIndex"] == m["leafIndex"] and I(n["nf"]) == m["nf"] and I(n["leaf"]) == m["leaf"]
                for n, m in zip(d.get("notes", []), notes))
            good = d["seedHex"] == seed.hex() and I(d["root"]) == root and same_notes and d["noteCount"] == len(notes)
            ok &= good
            trees[d["tree"]] = (notes, root)
            print(f"{f}: T{d['tree']} seed {seed.hex() == d['seedHex']}, ROOT {I(d['root']) == root}, "
                  f"{len(notes)} notes (leaf index, NF, leaf) {same_notes} -> {'PASS' if good else 'FAIL'}")
        else:
            vectors.append(args[i])
            i += 1
    for f in vectors:
        v = json.load(open(f))
        notes, root = trees[v["gen"]["tree"]]
        h = hashlib.sha256(serialize(v["outputs"])).digest()
        ctx = [int.from_bytes(h[7 * k:7 * k + 7], "little") for k in range(4)]
        pv = root + notes[v["gen"]["note"]]["nf"] + ctx
        proof = bytes.fromhex(v["proofHex"])
        at, tiled = 0, True
        for s in v["sections"]:
            tiled &= s["at"] == at and s["len"] % UNIT[s["unit"]] == 0
            at += s["len"]
        tiled &= at == len(proof)
        good = ([int(x) for x in v["publicValues"]] == pv and v["ctx"] == h.hex()
                and v["proofSha256"] == hashlib.sha256(proof).hexdigest() and tiled and v["schema"] == "stark-vector-v1")
        ok &= good
        print(f"{f}: T{v['gen']['tree']} note {v['gen']['note']} set {v['set']}: public values {[int(x) for x in v['publicValues']] == pv}, "
              f"ctx {v['ctx'] == h.hex()}, sections tile {len(proof)} B {tiled} -> {'PASS' if good else 'FAIL'}")
    print("ALL:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
