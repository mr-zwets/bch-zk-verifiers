# STARK verifiers for CashVM

This folder holds the STARK verifiers of this repo: generators that write raw Bitcoin Cash Script
(BCH 2026 rules: BigInt, loops, `OP_DEFINE`/`OP_INVOKE`, shifts), the provers that produce their
test proofs, the committed test vectors and the recorded results.

All three builds use SHA-256 for commitments and the transcript, the Goldilocks field
(p = 2^64 - 2^32 + 1) and FRI. They are research builds. None of them is registered in the
benchmark harness (zk-verifier-bench `REGISTRY`, `results.json`).

| folder | what it verifies | prover | written report (zk-verifier-bench) |
|---|---|---|---|
| [`plonky3-batch/`](plonky3-batch) | Plonky3 `p3-batch-stark` proofs (format p3b-v1). Statement M1: Merkle membership at depth 30 plus a nullifier, bound to the spending transaction's outputs. Measured under today's standard rules: 1 transaction, 12 inputs, 98,690 B. | Rust, Plonky3 at `0d803737` (`prover/`) | `research/pq-stark/REPORT.md`, Track 8 |
| [`plonky3-uni/`](plonky3-uni) | Plonky3 `p3-uni-stark` proofs (format p3s-v1) of two test AIRs (Fibonacci, MiMC). `field/verifier/` is a copy of the `deep-fri-mimc` verifier with cheaper field arithmetic. | Rust, Plonky3 at `0d803737` (`prover/`) | `research/pq-stark/REPORT.md`, Track 5 |
| [`deep-fri-mimc/`](deep-fri-mimc) | A DEEP-ALI / DEEP-FRI STARK written for this project, for a MiMC-7 hash chain. No zero knowledge. | Python reference prover (`prover/`) | `research/pq-hash/REPORT.md`, Track 4 |

Each folder has its own README files with the file list, the results and the commands to
reproduce them. The soundness argument of `plonky3-batch` is
[`plonky3-batch/SOUNDNESS-T8.md`](plonky3-batch/SOUNDNESS-T8.md).

`plonky3-batch` imports the generic model functions of `plonky3-uni` (`verifier/model.mjs`,
`prover/verify.mjs`). `plonky3-uni/field/verifier` reads the vectors of `deep-fri-mimc`.
The three folders must stay siblings.

## Moved from `research/` (2026-12-09)

These folders were under `research/` up to commit `4571af9`. The files were moved with `git mv`
and are otherwise unchanged, apart from the paths in imports, scripts and documents.

| old path | new path |
|---|---|
| `research/pq-stark-batch/` | `stark/plonky3-batch/` |
| `research/pq-stark/` | `stark/plonky3-uni/` |
| `research/pq-hash/` | `stark/deep-fri-mimc/` |

The sub-folders inside each (`prover/`, `verifier/`, `onchain/`, `field/`) keep their names.

What did **not** change:

- **Names that are part of the protocol or the build.** The domain-separation strings
  (`verifier.cash/pq-hash/v1`, `verifier.cash/pq-hash/rc`, `verifier.cash/pq-hash/x_in`,
  `pq-hash/thread`, `pq-stark/thread`, `pq-stark-batch/thread`), the vector format id
  `pq-hash/vector/v1` and the Rust crate and binary names (`pq-stark-prover`,
  `pq-stark-batch-prover`) are as before. Changing them would change the proofs, the scripts or
  the build commands.
- **Recorded data.** Files under `vectors/`, `results/` and `report/` are byte-identical to the
  ones before the move. Some logs in them print vector paths as they were typed at the time
  (for example `../../../pq-hash/prover/vectors/P100-0.json`).
- **Older commits and branches.** A commit hash or a `wip/` branch cited in these documents that
  predates the move has the folders at the old paths.
- **Paths in zk-verifier-bench.** That repo has its own `research/pq-stark/` and
  `research/pq-hash/` folders (reports, design notes, calculators). They did not move. In the
  documents here, a `research/pq-stark/...` or `research/pq-hash/...` path that is labelled
  "bench" or "zk-verifier-bench" is a path in that repo.
- **Applications.** `research/pq-pool/` and `research/pq-wrap/` stay where they are, as a
  record. They import code from `stark/plonky3-batch` and `stark/plonky3-uni`.

## Quick check

The generators need `@bitauth/libauth` 3.1.0-next.8 in a `node_modules` folder at the repo root
(gitignored). The runs below take a few seconds each, on one thread. Each writes into the
tracked `results/` folder of its script: restore it afterwards with `git checkout -- <folder>`.

```sh
cd stark/plonky3-batch/onchain
node grade-a.mjs ../prover/vectors/S7/m1-s7-0-Z128_cap5.json
#   1tx: ACCEPTED 1 tx, 12 inputs, 98690 B ...
node s8-arith.mjs          # s8-arith: 69 cases; fixed ops and MULE: 0 wrong ...

cd ../../plonky3-uni/verifier
node test-model.mjs $(ls ../prover/vectors/*-[0-9].json)    # test-model: 1159 cases, 0 mismatches
node grade-a.mjs ../prover/vectors/mimc-S128-0.json         # tx 2 inputs 17 bytes 123452 ...

cd ../../deep-fri-mimc/verifier
node grade-a.mjs ../prover/vectors/P100-0.json              # tx 1 inputs 10 bytes 77623 ...
```

**Op-cost depends on which libauth build is installed.** The recorded results were produced with
an unpatched libauth 3.1.0-next.8. The scripts add the `OP_DEFINE` body bytes themselves to get
the "BCHN-adjusted" op-cost. `pnpm install` at the repo root applies
`patches/@bitauth__libauth@3.1.0-next.8.patch`, which makes libauth charge those bytes as well,
so they are counted twice. Measured on 2026-12-09 for `m1-s7-0-Z128_cap5`, 1-transaction plan:
64,105,734 with the unpatched build (equal to the recorded value) and 64,547,862 with the
patched build. The difference, 442,128, is 12 inputs times the 36,844 `OP_DEFINE` body bytes
each input executes. The transaction size (98,690 B) and the accept verdict were the same in
both runs.

A layout that pads inputs to buy op-cost budget also changes size with the patched build, because
the pad is computed from the op-cost. Measured on 2026-12-09 for `deep-fri-mimc` `P100-0`:
77,623 B (pad 6,337) with the unpatched build, as in the quick check above, and 77,796 B
(pad 6,510) with the patched build. `mimc-S128-0` (123,452 B) has no pad and gave the same size
with both builds.
