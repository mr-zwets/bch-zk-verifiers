# The CashScript Compiler Fork

The verifiers in this repo are compiled with a fork of `cashc`:
[`mr-zwets/cashscript`](https://github.com/mr-zwets/cashscript), branch
`compiler-optimizations-9`, on top of upstream `master` (`a611f681`, twelve commits after
the v0.14.0 release; `cashc` still reports version 0.14.0). `package.json` links
`cashc` to `../cashscript/packages/cashc`, so that sibling checkout **must be on
`compiler-optimizations-9`** (its `master` is stock cashc, which builds different bytes).
Upstream moved from yarn/lerna to pnpm: run `pnpm install` at the root of the cashscript
checkout once (it installs and builds `utils`, `cashc` and the SDK), and `pnpm build` at
the root after any compiler edit or branch switch. The graders and
`_harness.mjs` call `packages/cashc/dist/cashc-cli.js`.

`compiler-optimizations-9` is a rebase of `compiler-optimizations-8`, not a codegen change:
it compiles every source to the same bytes (see [co-9](#rebase-onto-upstream-master-co-9)).
The older branch still works for building, with its yarn steps (`yarn build` in
`packages/utils` and `packages/cashc`).

## Why not stock cashc

CashScript v0.14 has every language feature the verifier needs (see the
[README](README.md#why-a-cashscript-fork)). What it does not have is a cost model for
contracts of this size. A pairing verifier runs thousands of field operations per input,
and on BCH both bytes and executed operations are consensus-limited per input: the
unlocking script is capped at 10,000 bytes and buys `(41 + length) * 800` op-cost. Stock
`cashc` has one objective, bytes. The fork adds a second objective and one large
scheduling pass, both of which only matter once a contract is big enough that stack
traffic and per-iteration stepping dominate.

They are experimental. The objective changes are small and local; the rescheduler is a
new backend pass with its own correctness argument and test rig. Neither has been
proposed upstream yet; the intent is to do so once they are better understood, and to
eventually compile with stock CashScript.

## What the fork adds

### The `optimizeFor` objective

`optimizeFor: 'size' | 'opcost'` (CLI `-O, --optimize-for`, default `opcost`) selects
what codegen decisions trade against. Passes that read it:

- **Inlining.** Upstream inlines a function wherever that is cheaper by exact byte
  accounting. Under `opcost`, bodies of at most 6 bytes inline regardless of use count
  (each call site saves the ~200 op-cost invoke overhead), unless their call sites are
  spread across contract entry functions, where an inlined body in an untaken branch
  would be stepped for nothing. Under `size`, a byte tie keeps the function defined.
- **Functions called in a repeated branch stay `OP_DEFINE`'d.** The VM charges every
  opcode inside a loop on every iteration, including untaken branches, so a body inlined
  into a branch that is skipped on some iterations costs its full length for nothing,
  while an invoke site costs two ops. Since co-8 this applies only to call sites inside a
  branch that repeats (a branch inside a loop body, or anywhere in a loop-resident
  function's body); a call that runs on every iteration costs the same inlined as invoked,
  minus the two invoke ops, so it is inlined. Before co-8 every function called from a
  loop stayed defined (internal option `branchAwareLoopInlining: false` restores that).
- **Shared helpers need `disableInlining`.** The compiler sees one contract at a time. When
  helpers are defined once and loaded by several inputs (the vk_x MSM helpers defined in
  genesis, `chunked/bn254/pairfold5-msm/vkx-msm.mjs`), inlining them looks free to the
  compiler but copies them into every stage (+1,629 B on densless-msm under co-8), so those
  builds compile with `disableInlining`.
- **Constant hoisting** (`size` only). Repeated in-body literals such as the field prime
  are bound to a local, so later uses are 2-byte stack picks. Literal-sensitive
  positions (split and slice bounds, `toPaddedBytes` sizes, `.length == N` comparisons,
  console arguments) are never hoisted, and the hoisted compile is kept only when it is
  strictly smaller. Since co-8 an internal `constantHoisting: 'frequency'` mode estimates
  how often each literal executes (loop trip counts, nesting, call graph) and hoists only
  where the bytes saved outweigh the added op-cost; hot occurrences keep the push.
- **Definition sinking** (`size` only). Definitions move down to just before their first
  use, so values sit near the top of the stack and accesses get shallower. Both variants
  are compiled and the smaller one kept. Sinking can change which `require` fails first
  on an invalid witness, never whether a spend is accepted; definitions count as
  assignments in the reorder analysis so a use-before-definition program cannot be
  reordered into a valid one.
- **Right-to-left argument staging.** User-function call sites push arguments so the
  first parameter arrives on top of the stack, which is the common access pattern in the
  tower code. Upstream showed this is a mirror image of the current convention (reversing
  a parameter list gives byte-identical output), so it stays in the fork only because
  the contract sources are written for it.

The byte-scored singletons compile with `optimizeFor: 'size'`; the chunk and `minop`
builds use the `opcost` default.

### Scoped reassignment (co-7)

Reassigning a variable inside a branch or loop used to roll the new value down into the
variable's fixed stack slot, which costs instructions proportional to its depth. For
loop-carried state this dominated loop bodies (a GLV MSM loop spent ~375 of its ~854
instructions per iteration on these shuffles). The `rename` strategy leaves the new value
on top and renames it, restoring the entry layout once at the end of each branch arm or
loop body. Each branch/loop is compiled both ways and the cheaper one kept under the
objective, so no contract gets larger; loop heads are laid out in the order the body leaves
them, and block-local variables are rolled at their final read. Worth about 20 % op-cost on
loop-heavy code. This is the in-compiler version of the Tier-2 fix diagnosed in
[cashc-stack-optimization.md](archive/cashc-stack-optimization.md).

### Loop inversion and post-reschedule optimisation (co-8)

- **Loop inversion.** `for`/`while` loops test their condition once on entry and then run
  as a do-while that re-tests at the bottom, instead of testing at the top and carrying the
  result over the body on the altstack: five instructions fewer per iteration. Internal
  option `loopInversion: false` keeps the old codegen.
- **Re-optimise after `rescheduleStacks`.** The rescheduler peepholes one block at a time,
  so redundancies across block boundaries survived; the main optimiser now runs over each
  rescheduled body and once more over the main script.

### Rebase onto upstream master (co-9)

`compiler-optimizations-9` (2026-12-09, head `1b89c88c`) is the 15 fork commits replayed on
upstream `master` `a611f681`, plus 3 adaptation commits: one keeps the internal option
destructuring clean under upstream's new linter (oxlint), two re-derive test fixtures (the
loop bitauth-script fixtures and the SDK op-cost budget tests) on the fork's loop codegen.
It adds no optimisation and changes no codegen.

The gate for that claim was a side-by-side compile on co-8 and co-9, comparing bytecode
and the full artifact JSON for each compile:

| set | compiles | equal |
| --- | ---: | ---: |
| fork test fixtures | 648 | 648 |
| singleton sources and probes, CLI and API option sets | 43 | 43 |
| singleton sources with `rescheduleStacks` (small) | 18 | 18 |
| `groth16_minop` sources with `rescheduleStacks` | 3 | 3 |
| generated twoloop / shamir chunks, densless-msm and its `-spec` twin | 33 | 33 |
| compiles captured from the chunked BN254 generators (`chunked/pairing/gen_*.mjs`) | 662 | 662 |
| compiles captured from the chunked BLS12-381 generators | 175 | 175 |
| committed generated chunks, recompiled with the final-stage flags | 170 | 170 |
| **total** | **1,752** | **1,752** |

Three of those compiles are sources that both compilers reject with the same error
(`groth16_strict.cash` twice, one BLS Miller probe); they count as equal because the error
text is identical. An independent re-check on a different sample agreed: 864 fixture
compiles and 630 compiles of tracked `.cash` files (220 of them rejected identically by both
compilers), plus 160 compiles captured from three generator runs
(BN254 and BLS12-381 fused Miller-residue, GLV vk_x). The sources were this repo at
`4571af9`.

So every statement below that pins an artifact or a number to co-8 also holds for co-9.
One direct check against the committed benchmark vectors was made as well: the co-9
compiles of `singleton/bn254/vkx.cash` (813 B), `verify.cash` (5,761 B) and `groth16.cash`
(7,847 B) with `optimizeFor: 'size'` and `rescheduleStacks` appear byte-for-byte in the
committed zk-verifier-bench vector files (bench `db068eb`). No benchmark vector was
regenerated for co-9, and none needs to be.

### `rescheduleStacks`

An opt-in pass (`packages/cashc/src/stack-rescheduling.ts`) that lifts each
straight-line block of the compiled script to a dataflow DAG and re-emits it so operands
are computed onto the top of the stack instead of fetched from variable slots with
`<depth> OP_PICK` / `OP_ROLL`. It also chooses each `OP_DEFINE`'d function's
argument-arrival order jointly with its schedule. Candidate schedules are ranked by the
`optimizeFor` objective, per block the compiler keeps `min(original, rescheduled)`, and
the pass is restricted to single-function contracts. Worth −4.9 % to −6.7 % of the whole
score on the op-bound chunk families and −37.7 % on the plain BN254 singleton.

This is the risky part of the fork. Its safety rests on a per-block structural guarantee
(exact entry-to-exit stack layout, boundaries kept verbatim), fail-closed fallbacks to
the plain compile on any unexpected condition, never eliminating dead computation (a
node unreachable from a block's exit can only reject a spend), and differential tests of
function bodies on a loosened BCH2026 VM. Rescheduling compiles are slow (about a minute
for the BN254 singleton). Read [The `rescheduleStacks` Compile Mode](rescheduling-stacks.md)
before relying on it; the chunk-build wiring and result table are in
[chunked/rescheduler/README.md](chunked/rescheduler/README.md), and the pre-landing
diagnosis of why stock codegen wastes these bytes is in
[cashc-stack-optimization.md](archive/cashc-stack-optimization.md).

## What used to be in the fork

Earlier fork branches carried language features that upstream has since landed, and
the contracts were converted to the upstream forms as they arrived:

- user-defined functions, `import`, dead-code elimination, multi-return functions
  (#423), global constants and byte-accounted inlining (#426): the first fork
  (`feat/library-support`, from v0.13.1) had its own `library` / `internal function`
  front-end for these;
- the `unused` modifier (#425), tuple reassignment (#436), the exact inlining byte model
  and the faster peephole optimiser (#441): carried by `compiler-optimizations` and
  `compiler-optimizations-2` until v0.14.0-next.4/5 absorbed them.

Recompiling the converted singletons after the first switch to upstream functions
(2026-07-02) shrank all 28 contracts by 2.1 % in total and the full BN254 verifier by
1.5 %; the move to `compiler-optimizations-2` (2026-07-23) improved the byte-scored
singletons a further 1–4 % while trading some op-cost back under the size objective, and
regressed a few op-bound chunk builds (shamir vk_x +12 % op; the BN254 grouped-residue
plan overflows its per-input caps and awaits replanning).

## Branch history and pins

| branch | base | status |
| --- | --- | --- |
| `feat/library-support` | v0.13.1 | retired; custom `library` front-end |
| `compiler-optimizations` | next.0 (`1c707c1`) | retired; still needed to reproduce kallisti's BLS `run_full_multiproof.mjs` build |
| `compiler-optimizations-2` | next.2 (`9fb1483`) | retired; some committed artifacts are still built with it (below) |
| `compiler-optimizations-3` | next.3 | review reference for the upstream discussion (no `-4` exists on the remote) |
| `compiler-optimizations-5` | next.5 | retired; reproduces the `9fb1483` singleton templates byte-for-byte except the `vkx` contracts (±2 B from where upstream drops an `unused` parameter) |
| `compiler-optimizations-6` | v0.14.0 | the -5 patch set re-derived on the v0.14.0 release |
| `compiler-optimizations-7` | v0.14.0 | -6 + scoped reassignment (rename in branches and loops) |
| `compiler-optimizations-8` | v0.14.0 | superseded by -9 (same output); -7 + loop inversion, post-reschedule re-optimisation, frequency-weighted constant hoisting, branch-aware loop inlining |
| `compiler-optimizations-9` | upstream `master` `a611f681` (v0.14.0 + 12 commits, pnpm) | **current**: -8 rebased, plus 3 lint/test adaptation commits; same codegen as -8 (1,752 side-by-side compiles byte-identical) |

### Which artifacts were built with which compiler

The benchmark vectors are frozen JSON in zk-verifier-bench, so each entry keeps the
compiler it was last regenerated with. Nothing was regenerated for
`compiler-optimizations-9`; entries listed under co-8 rebuild to the same bytes on co-9
because the two branches compile identically (checked directly for the three BN254
singleton templates, see [co-9](#rebase-onto-upstream-master-co-9)):

- **`compiler-optimizations-8`** (2026-10-17, bench `2f0a920`): the BN254 and BLS12-381
  singletons (plain, opcode-optimized, minop), both pairing singletons,
  `bch-vkx-chunked-twoloop`, `-intratx-pairfold5-densless-msm` and its `-spec` twin, both
  `-intratx-residue-large` spec entries and `bch-groth16-bls12381-grouped-residue`. Every one
  shrank and kept every gate result. Also on co-8 since 2026-10-30 (bench `wip/housekeeping`):
  `bch-vkx-singleton`, `bch-vkx-bls12381-singleton` and `bch-vkx-chunked-shamir`, whose
  co-2 files did not match a rebuild (the builds are deterministic; the committed files were
  stale). Every gate result unchanged.
- **`compiler-optimizations-2`** (2026-07-23, bench `082da7c`), not yet regenerated: the
  plain chunked / covenant-residue / grouped / intra-tx families on both curves, the
  pairing chunked and intra-tx milestones, `bch-groth16-bls12381-singleton-fs`, and the
  `vkx` covenant entries.
- **Older than co-2**: `bch-groth16-grouped-residue` and `bch-groth16-intratx-residue`,
  kept deliberately at the co-2 switch (the first plan overflowed its per-input caps under
  the new compiler; the second scored worse and its relay certificate pins the old
  schedule).
- **Not cashc-built**: both `genpow` singletons (symbolic assembly, see
  `singleton/bn254/genpow-reconstructed` and `singleton/bls12-381/leader-recovered`).
- **Contributor entries** (`-densless-msm-slim`, the PairFold, crown8, general and
  direct-state builds) pin their own compiler/runtime; see each folder's README. The merged
  `-densless-msm-slim` (35,143 B; withdrawn, bch-zk-verifiers#32 F6) rebuilds only with `compiler-optimizations-7`: its
  prime-cache recipes check the hashes of the compiled `dbl`/`madd` bodies, and co-8 compiles
  those differently. Its build therefore fails with "unreviewed prime-cache helper body"
  against this repo's co-8 link until the recipes are re-qualified on co-8
  (bch-zk-verifiers PR #22). The same holds against a co-9 link, since co-9 compiles as
  co-8 does.
