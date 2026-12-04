# CRONOS: bounded Catalogue18 certificate generation (pilot)

## Status and scope

This is an **unmerged pilot** for `sparse` on branch
`lean/cronos-catalogue-certificates`. The seven heavy modules owned by ATLAS
and BOREAS remain untouched. No production workflow or paid cloud job is added.

The old `sparse.gauge_entries` proof asks the Lean kernel to reduce all
`48 * 3 * 4 * 4 = 2304` scalar rational identities in one command.
The pilot preserves `sparse.gauge_entries`, `sparse.raw`, and
`sparse.equivalent` verbatim as propositions and constructs the first theorem
from 48 independently named summand-level facts. They are grouped into six
separately importable `BlockN` modules, eight summands per module.
Each summand is 48 scalar identities. The explicit module boundaries make
compiled `.olean` artifacts reusable when unchanged; **memory improvement
has not been measured** and must not be inferred from proposition counts.

## Source binding and trust boundary

`sparse/Data.lean` carries the original catalogue table, permutation,
gauge matrices, rational scales, and the existing inverse proofs. Its
`cronos_table_binding` is proved with `decide +kernel` and identifies the
authoritative `table` with the compact packed representation. The shared
`PackedTable.lean` already binds `dps48Table` similarly. Each bounded
proof rewrites those equalities, proves its arithmetic with the Lean kernel,
and the final module reconstructs the original theorem without a new axiom.
A generator or Python integer replay is **never** accepted as a proof.

The generator is deterministic: it uses only its checked-in source template,
the exact mode rotation in `verification/dps48-catalogue-maps.json`, and
the explicit block size. It refuses noncyclic rotations and refuses a change
to the pilot's original rotation of 1.

## Reproduction

From the repository root:

```sh
python3 lean/ci/generate_catalogue18_cronos.py --check
python3 -m unittest lean/ci/test_catalogue18_cronos.py -v
python3 lean/ci/generate_catalogue18_cronos.py --write
python3 lean/ci/generate_catalogue18_cronos.py --check
cd lean
lake build Brent.Paper2.Early.Catalogue18.sparse
```

`--check` is nonmutating and detects missing, stale, or unexpected
`Block*.lean` files. `--write` replaces only generated sparse
`BlockN.lean` files and the sparse assembly module; it does not edit
authoritative data. Only use `--write` on a clean branch when changing the
generation configuration. If changing block size, remove obsolete old block
modules explicitly (the check intentionally detects them).

The regression suite cross-checks the `sparse` chunks with the
`scan-inputs.npz` table, checks signed-byte packing against
`cronosPackedRows`, checks the authoritative DPS48 NPZ data against the
checked-in `dps48PackedRows`, compares the scale/permutation/gauge witness
to `dps48-catalogue-maps.json`, and independently replays each integer
equality with `mu = 4*scale`. It checks completeness, original public
theorem signatures, and rejects common proof placeholders in generated
output. This source audit is defense-in-depth, not an alternative to
the existing strict source audit or Lean's kernel.

## Adoption gates

1. Compile the **full pilot** and record the maximum resident set size of
   the new Data/BlockN/assembly units, then compare against the original
   `sparse.lean` in the same environment with identical resource limits.
   Record cumulative build time and verify incremental `.olean` reuse.
2. Run the pure-Python tests against the actual repository NPZ inputs,
   deterministic `--check`, the existing strict source audit, and kernel
   axiom audits. Preserve the exact downstream theorem types.
3. Review BOREAS's `BoreasInteger.restore` and its packed integer gauge
   representation for use with the non-heavy catalogue. A factor 4 is
   valid only where the actual rational scale denominators divide 4;
   calculate and certify the correct common denominator per entry instead
   of assuming it globally. Retain all inverse certificates unchanged.
4. Once the pilot is measured and accepted, generalize generation using
   the authoritative rotation, permutation, scale, and table for each entry.
   Do not preassign "heavy" or "light" classes. Select block sizes by a
   reproducible measured memory budget, without requiring production CI
   scheduling edits.
5. Avoid simultaneously storing enormous rational, packed, and integer
   representations unless kernel-verified binding lemmas justify that
   tradeoff. Preserve the original public theorem statements in all cases.

**Current limitations:** The sparse pilot uses rational scalar checks; its
integer replay is presently an independent regression diagnostic.
The reusable production integer-certificate generator, final performance
benchmarks, and rollout to the other ten non-heavy catalogues are not
finished. Do not merge or expand the change until kernel verification and
resource benchmarks are available.

## Integer staging and exact variant reuse (2026-12-04)

The separate stage-only generator `lean/ci/generate_catalogue18_integer.mjs`
now reads the original Lean source and exact JSON maps, validates cyclic
rotation, all 48 source chunks and their append order, permutation, integral
vertex matrices, all scale fractions and their products, and derives the
least common denominator. It independently replays all gauge equations in
BigInt arithmetic. All eleven CRONOS entries passed (25,344 / 25,344).
Nine require denominator 4; the two rational presentations require only 1.
The archived NPZ entries also agree exactly with the original Lean literals
(27,648 integers including DPS48).

Five distinct source/witness groups were found. Reuse is conditional on
exact original-definition and gauge-type equality, not the filename.
Generated variant modules keep the original table, G, permutation, scale
and inverse proof definitions, and prove four equalities to the parent
using kernel reflexivity before reusing its gauge theorem. This reduces
528 independent summand proofs to 240 (13,824 redundant scalar gauge
reductions avoided in the plan). It does not remove any original theorem.

Generate and check a sparse-only staging tree without modifying tracked
Lean sources:

```sh
node lean/ci/generate_catalogue18_integer.mjs --entry sparse --out /tmp/cronos-int-sparse
node lean/ci/generate_catalogue18_integer.mjs --entry sparse --out /tmp/cronos-int-sparse --check
python3 -m unittest lean/ci/test_catalogue18_integer_plan.py -v
```

For design inspection only, generate all eleven entries:

```sh
node lean/ci/generate_catalogue18_integer.mjs --all --out /tmp/cronos-int-all
```

The latter yields 47 Lean files: a generic restoration helper, five
data/assembly pairs, 30 block modules and six variant modules. The output
manifest records exact replay counts, rotation, denominator, scale, and
parent identity. The optional `--no-deduplicate` flag generates all eleven
independently for controlled benchmarking. Block size is explicit and
uniform by default, not a hardcoded scheduling classification.

For the **integer sparse pilot only**, the supervisor may apply the staged
`lean/` overlay to a disposable clean checkout of this PR, then build the
same sparse target as the rational pilot. Use the same already-compiled
dependencies and measure the actual per-module process peaks. The
original monolithic base, current rational block pilot, and staged integer
block pilot are three distinct experimental configurations. Do not overlay
the eleven-entry plan before the sparse pilot is verified and measured.

The staging generator's pure generation/replay functions were executed
against the real repository Lean/JSON inputs, producing identical results
on repeated execution and rejecting a mutated entry. NPZ agreement was
independently checked against the actual archived files. The new Node CLI
and Python regression suite must still be run in a normal repository
checkout; this environment has no GitHub shell access or Lean/Lake.
The generated Lean restoration helper, binding proofs, and variant reuse
proofs are **uncompiled**. Do not interpret the arithmetic replay or
source assertions as kernel certificates.

Related work: BOREAS PR #219 supplies a factor-four integer restoration
lemma and per-summand checks; ATLAS PR #220 supplies separately compiled
blocks and T204 variant reuse. CRONOS adds a data-driven common denominator
and generic generation with source-equality-gated deduplication. The
generic helper is a staging prototype, not a second required production
helper; consolidation should adopt one verified shared helper after
compilation.
