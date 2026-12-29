# STARK & zkVM Verifiers for CashVM

This folder holds the post-quantum STARK verifiers, recursive RISC-V zkVM prototypes, compiler
experiments, and research studies built for Bitcoin Cash (BCH-2026 rules: arbitrary-precision
BigInt, `OP_BEGIN`/`OP_UNTIL`, `OP_DEFINE`/`OP_INVOKE`, shifts).

Every verifier uses SHA-256 for CashVM-checked commitments and Fiat-Shamir transcripts over the
Goldilocks field (`p = 2^64 - 2^32 + 1`, with cubic extension `F_p^3`). Scored benchmark
submissions live in `zk-verifier-bench/stark/submission/`, with Lean 4 formal certificates in
`zk-verifier-bench/formal/`.

## Current Board Leaders & Active zkVM

| folder | what it verifies | current size / layout | notes |
|---|---|---|---|
| [`whir-m1-d13-v2/`](whir-m1-d13-v2) | Statement M1 (depth-30 Poseidon2 Merkle membership + nullifier + tx output binding), 1-round WHIR | `35,925 B`, 1 tx, 4 inputs | `private-spend.open-system.bch-2026.128` leader (unreviewed; Lean 4 certified) |
| [`minivm-v3/`](minivm-v3) | Statement G1 (general 4-program MiniVM), 1-round WHIR | `36,256 B`, 1 tx, 4 inputs | `general-program.open-system.bch-2026.128` leader (unreviewed; Lean 4 certified) |
| [`plonky3-batch/`](plonky3-batch) | Statement M1 fixed-proof Plonky3 `p3-batch-stark` (`d28-p2-1tx-cap5` and predecessors) | `75,297 B`, 1 tx, 8 inputs | `private-spend.fixed-proof.bch-2026.128` leader (unreviewed; Lean 4 certified); see [`SOUNDNESS-T8.md`](plonky3-batch/SOUNDNESS-T8.md) |
| [`whir-m2-blake3-v2/`](whir-m2-blake3-v2) | Statement M2 (zero-Poseidon BLAKE3 Merkle membership + nullifier), 2-round WHIR + GKR | `77,484 B`, 1 tx, 8 inputs | `private-spend-blake3.open-system.bch-2026.128` leader (unreviewed; Lean 4 certified) |
| [`bch-reccpu/`](bch-reccpu) | Program-pinned universal RISC-V (`RV32IM`) ELF32 recursive STARK + Multi-Chunk Binary-Tree IVC (`K <= 64` chunks / `262,080` cycles + `8,192` native Poseidon2 calls) settling compiled C and safe Rust `#![no_std]` binaries | `94,266 B` (1 tx, 10 inputs, single-chunk) or `112,601 B` (2 txs, atomic CashToken custody, multi-chunk IVC) | Active zkVM prototype on live BCHN `v29.2.0`; see [`bch-reccpu/REPORT.md`](bch-reccpu/REPORT.md) |

## Earlier Iterations, Predecessors & Compiler Tooling

| folder | role |
|---|---|
| [`whir-m1/`](whir-m1), [`whir-m1-d13/`](whir-m1-d13) | Earlier M1 WHIR iterations leading to `whir-m1-d13-v2` (`52,311 B` -> `38,586 B` -> `35,925 B`). |
| [`whir-m2-blake3/`](whir-m2-blake3) | First zero-Poseidon BLAKE3 WHIR submission (`89,161 B`, 11 inputs), superseded by `whir-m2-blake3-v2` (`77,484 B`, 8 inputs). |
| [`minivm-v2/`](minivm-v2) | Earlier MiniVM build (withdrawn due to `SHR2` floor-division constraint gap; replaced by `minivm-v3`). |
| [`rv32im/`](rv32im), [`recursive-whir/`](recursive-whir), [`recursive-rv32im/`](recursive-rv32im) | Stage 1-2 RV32IM and recursive WHIR milestones that preceded `bch-reccpu/`; see each folder's `REPORT.md` and `SPEC.md`. |
| [`cashir/`](cashir) | Experimental CashVM IR / codegen framework (`REPORT.md`, `README.md`). |
| [`plonky3-uni/`](plonky3-uni) | Plonky3 `p3-uni-stark` test AIRs (Fibonacci, MiMC) and shared generic verifier model imported by `plonky3-batch`. |
| [`deep-fri-mimc/`](deep-fri-mimc) | First DEEP-ALI / DEEP-FRI STARK written for this project (MiMC-7 hash chain, non-ZK). |

`plonky3-batch` imports the generic model functions of `plonky3-uni` (`verifier/model.mjs`,
`prover/verify.mjs`). `plonky3-uni/field/verifier` reads the vectors of `deep-fri-mimc`.
Those three folders stay siblings.

## Research Studies & Parameter Sweeps

| folder / file | focus |
|---|---|
| [`ARCHITECTURE_NEXT.md`](ARCHITECTURE_NEXT.md) | Architecture notes on recursive STARK and zkVM tradeoffs. |
| [`research-clean-sheet/`](research-clean-sheet) | STIR vs WHIR, Ligerito, Binius, and lattice comparisons on CashVM. |
| [`research-31bit-whir/`](research-31bit-whir) | 31-bit field vs Goldilocks WHIR budget and soundness sweeps. |
| [`research-m1-compact/`](research-m1-compact) | M1 parameter sweeps and compactness analysis. |
| [`research-m2-sha/`](research-m2-sha) | SHA-256 / BLAKE3 M2 algebraicization and budget calculators. |
| [`research-zkvm-whir/`](research-zkvm-whir) | Early zkVM WHIR feasibility study and calculators. |
| [`research-hillclimb-v3/`](research-hillclimb-v3) | CashVM codegen and layout micro-benchmarks across WHIR and Plonky3 builds. |

## Moved from `research/` (2026-12-09)

The earliest three STARK folders were under `research/` up to commit `4571af9` and moved with
`git mv`:

| old path | new path |
|---|---|
| `research/pq-stark-batch/` | `stark/plonky3-batch/` |
| `research/pq-stark/` | `stark/plonky3-uni/` |
| `research/pq-hash/` | `stark/deep-fri-mimc/` |

Domain-separation strings, recorded vectors/logs, and `research/pq-pool/` / `research/pq-wrap/`
remained untouched for reproducibility.

## Quick Checks

The JS/CashVM scripts expect `@bitauth/libauth` 3.1.0-next.8 installed at the repo root
(`pnpm install`, which also applies `patches/@bitauth__libauth@3.1.0-next.8.patch` for BCHN
`OP_DEFINE` op-cost parity).

- **Active zkVM (`bch-reccpu`):** see [`bch-reccpu/REPORT.md`](bch-reccpu/REPORT.md) for single-chunk
  (`node onchain/tx.mjs`), multi-chunk IVC (`node onchain/tx-ivc.mjs`), Rust prover (`cargo test --release`),
  and live BCHN `v29.2.0` regtest commands.
- **Legacy Plonky3 / DEEP-FRI quick check:**
  ```sh
  cd stark/plonky3-batch/onchain
  node grade-a.mjs ../prover/vectors/S7/m1-s7-0-Z128_cap5.json
  node s8-arith.mjs

  cd ../../plonky3-uni/verifier
  node test-model.mjs $(ls ../prover/vectors/*-[0-9].json)
  ```
  (Note: the legacy Dec 9 scripts above add `OP_DEFINE` body bytes themselves when run with the
  patched `libauth`, so their printed op-cost reflects double-counted `OP_DEFINE` bytes while the
  accept verdict and transaction layout remain identical; restore any rewritten files in `results/`
  with `git checkout -- <folder>`.)
