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
