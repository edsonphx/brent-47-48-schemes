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

## Follow-up implementation

- `DonorPackedSlice`: combines a uniform L1/L-infinity convolution bound
  with an independently computed absolute (z,w)-slice mass majorant.
  This is a conservative bound, not the full experimental per-slice
  L1/L-infinity convolution algorithm.
- `DonorPackedContent`: recursively certified integer content, smaller
  checked radix, and signed-digit soundness without dividing the
  executable packed value.
- `DonorPackedDag`: bounded (512-entry) physical-circuit memoization;
  exact tree and radix equality is required for every reuse. The Nat
  fingerprint is only a lookup filter. This is not the experimental
  flat, globally interned DAG, and no speedup is claimed for it yet.
- `DonorPackedFrame.checkWithSlots`: uses this replay for the entire
  reflected coefficient frame, including unlisted coefficients.
- `DonorPackedFoundationAudit`: positive and negative controls, mixed
  radix collision rejection, fingerprint collision rejection, cache
  reuse, missing-slot/complement rejection and transitive axiom receipts.
- `DonorPackedResidualAudit`: axiom receipts for all 16 original entry
  statements and their aggregate residue theorem.

## Remaining before production adoption

The new declarations have not yet been elaborated or kernel-checked.
The original 164-slot inventory is a source candidate, not a verified
receipt. The full experimental slice-tight bound and global flat DAG
are not claimed to have been reproduced. Measure kernel time and peak
RSS and resolve actual compiler diagnostics before any production import
change. The JavaScript benchmark does not establish a Lean speedup.

Keep the current production import graph, release ref and Cloud cache
untouched. No cache purge, Lake configuration change, or release
dispatch is required for this source candidate.
