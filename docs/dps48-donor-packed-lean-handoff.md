# Donor packed Lean replay — source candidate

Status: **not kernel-accepted**. This worktree has no Lean executable, and the
connector does not expose a kernel runner. No new Cloud compilation is
requested by this change. Do not replace the existing resolvent imports
on the strength of the JavaScript benchmark or this source candidate.

## Implemented in Lean

- `DonorPackedDigits`, `DonorPackedSoundness`: signed radix uniqueness,
  support-box injectivity, and formal multivariate polynomial semantics.
- `DonorPackedTree`: exact small sparse leaves (cap 160), circuit arithmetic,
  exponent box propagation, a conservative absolute coefficient-mass bound,
  and signed integer mantissa/offset replay using bit shifts.
- `DonorPackedFrame`: exact source bidegree expansion; extraction and
  verification of every named coefficient and of the entire complement.
- `DonorPackedInventory`: the 164 explicitly enumerated source slots in
  16 matrix entries. Count and uniqueness have proposed kernel proofs.
- `DonorPackedTactic`: reflection of the original Lean scalar equality,
  definitional-equality check, and `decide +kernel`.
- `DonorEvenResolventPacked`: 16 candidate entry theorems and
  `residue_zero_packed`, with an axiom inventory.

The proposed proof path has no JavaScript, Python, external oracle,
native-decision certificate, or generated answer as a premise. It uses
the repository's existing pinned Mathlib and Lean toolchain.

## Focused verification

In a separate checkout of this PR's exact revision, with its pinned
Mathlib dependency already available, run:

```sh
cd lean
lake build Brent.Paper2.Nonlinear.DonorEvenResolventPacked
lake env lean Brent/Paper2/Nonlinear/DonorEvenResolventPacked.lean
```

Record the exact commit, Lean version, elapsed time, peak RSS, exit status,
and all axiom inventory output. Require all 16 entry declarations and
the final theorem to pass. Count the 164 inventory slots only after
the inventory and all entry proofs compile. Do not treat the closed
Boolean inventory proof alone as an identity receipt.

## Remaining before production adoption

The first proof-oriented port uses a conservative L1 radix rather than
the benchmark's tighter L1/Linf slice bound and content-normalized
radix. Flat, memoized physical-coefficient DAG replay and its binding
to the source compiler also remain open. The numerical JavaScript
speedup is not a Lean performance measurement. The new declarations
have not been elaborated or kernel-checked; resolve actual diagnostics
on the focused target before making any correctness or timing claim.

Keep the current production import graph, release ref and Cloud cache
untouched. No cache purge, Lake configuration change, or release
dispatch is required for this source candidate.
