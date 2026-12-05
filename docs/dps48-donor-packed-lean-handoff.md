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


## Global Lean DAG follow-up

The new, separate candidate `DonorEvenResolventPackedGlobal` uses one
kernel-checked Boolean premise for all 16 scalar entries. It obtains
the same explicit 164-slot inventory and independently checks every
remaining source coefficient. `DonorPackedBatch.equal_of_check_get`
binds the shared result to each original scalar equality.

- `DonorPackedFlat`: stable Nat IDs, exact sparse leaf keys and
  operation/operand-ID keys, append-only array topology, generic
  semantic simulation, no 512-entry limit. The first pass constructs
  the topology; the second traverses that same topology.
- `DonorPackedTight`: per-(z,w) L1/L-infinity envelopes; product
  contributions use min(L1(a)*Linf(b), Linf(a)*L1(b)) and accumulate
  by slice. A proof-only exact slice frame establishes soundness.
- `DonorPackedGlobal`: one common content-normalized radix selected
  from the root metadata, exact signed mantissa/offset evaluation,
  independent strict-bound and support-box checks for every root.
- `DonorPackedGlobalFoundationAudit`: small positive, negative,
  collision, complement and shared-node controls.
- `DonorPackedGlobalResidualAudit`: full original-residue theorem
  and axiom inventory.
- `DonorPackedPerformanceAudit`: same-runner #time commands for the
  complete global and previous per-entry bounded-cache proofs.
  Both must pass with the allowed axioms before quoting a ratio.

The global graph is shared across all entries. The next implementation
checkpoint adds reference-counted release of dead values, commutative
canonicalization and a shared source-expression compiler. The exact
2,987-node / 25-bit historical experimental result has not been
reproduced or measured in Lean; the source candidates and closed
controls still need actual kernel receipts.

Suggested isolated commands, after dependencies have been built:

```sh
cd lean
lake build +Brent.Paper2.Nonlinear.DonorPackedBatch
lake env lean -s 65536 DonorPackedGlobalFoundationAudit.lean
lake build +Brent.Paper2.Nonlinear.DonorEvenResolventPackedGlobal
lake env lean -s 65536 DonorPackedGlobalResidualAudit.lean
/usr/bin/time -v lake env lean -s 65536 DonorPackedPerformanceAudit.lean
```

The #time values compare elaboration including the actual closed
kernel check; the external time command records process wall time and
peak RSS, not a separate RSS for each theorem. No new dependency,
production import, or paid Cloud dispatch is required.


## Source DAG and last-use replay checkpoint

The production candidate (not a production import) now proceeds through
two separate shared graphs:

1. `DonorPackedSourceDag` interns the entire reified source expression
   before constructing any coefficient frames. Its first topology has
   unit payloads. Reference-counted replay compiles the source frames
   once per distinct node; `compileOne_sound` binds the result to the
   original reified scalar expression. `DonorPackedBatch.prepare_sound`
   binds the resulting complete set of requested and complementary slots.
2. `DonorPackedCanonical` orders commutative operands, using complete
   structural syntax to break fingerprint ties; cancellation of equal
   subtrees requires exact equality. Zero and unit simplifications have
   ring-semantic proof candidates.
3. `DonorPackedGlobal` builds one physical-coefficient topology and
   tight per-slice summary. Its packed pass drops metadata payloads and
   uses one common checked content-normalized radix.
4. `DonorPackedLive` counts every operand occurrence and requested root.
   It releases a value when its last reference is consumed. Every
   missing read yields none and makes the enclosing checker false.
   The generic replay agreement theorem proves soundness of any
   successful replay independently of counter correctness.
5. `DonorPackedFast` removes zero offsets and uses signed unit
   mantissa shortcuts; its soundness theorem proves equality after
   unpacking, rather than incorrectly requiring the same offset.

The global foundations audit includes the new source-topology,
commutative-tie, last-use, invalid-schedule, zero-offset and signed-unit
controls, in addition to the previous slot, complement and collision
controls. The A/B benchmark still compares the actual global
certificate against the previous per-entry checker in the same runner.

No exact Lean time, node count for the full residual, or peak RSS is
claimed. The historical 13.82x result is an experimental measurement,
not a kernel receipt. The reference-counted replay has not been profiled in Lean. The
next checkpoint replaces full-graph linear lookup with bucket indexing.
All mathematical proof candidates must pass the pinned Lean kernel,
the full original residue proof, and the transitive axiom audits before
production adoption. No Cloud dispatch or production import change was made.

## Indexed interning checkpoint

`DonorPackedIndex` uses a 4096-bucket Nat fingerprint index, shared
by the source and physical DAG construction. Each bucket contains
candidate node IDs; every reuse checks the complete original node
key in the graph. No probabilistic equality or completeness claim
about the index is used in the soundness proof. Invalid IDs and
collisions are ignored; omitted entries can only duplicate nodes.
The bucket count limits neither graph size nor certificate coverage.
The algebra-independent replay theorem preserves the topology across
metadata and packed arithmetic, and the focused foundations audit
includes collision and invalid-hint controls. The old linear builder
remains available as a reference implementation.

This optimization is a Lean source candidate, not a measured speedup.
Array update cost during kernel reduction may differ from native
execution. Confirm the pinned kernel receipt and actual A/B time
before adopting it in the production import graph.
