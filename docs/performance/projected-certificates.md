# Projected certificate engineering — code-only handoff

Base: lean/to-compile at 16dfb3f5002ebc99999f2c979d528057ee4a6b88.
Incident revision: ddaed52eeda38027fc584221d9efa3e90cd09633.
Team: ORIVEX (integration/basis), ARVION (source binding),
BELQIS (proof architecture), CYRUNE (evaluation/profiling).

## Status

The implementation is source-reviewed and submitted for review.
**The new Lean modules, compiled axiom audit, and projected performance
remain unverified.** The user changed the instruction to "no build just
code"; the local prerequisite build was interrupted and no projected
coordinate benchmark was run. Before that instruction, the exact Lean
4.29.1 toolchain and pinned Mathlib cache were obtained, and some unchanged
prerequisites compiled. Those prerequisite results are not evidence for
the new implementation. No production cloud build was launched.

The final PR head uses [skip ci], and the PR targets lean/to-compile.
No CI configuration, release branch, or production branch is modified.

## Identified costs

Source tracing shows the old eight quantified decide +kernel proofs
reach ActualTransport.actual, whose field access passes through archive
decoding, complete fraction arrays, a 266-entry dictionary, and polynomial
expansion. The existing SourceReader.actual_eq_reader theorem already
provides a certified route around complete table materialization.

Each projected residual reconstructs the common denominator and 32
outer-product triples. Original sparse multiplication materializes Cartesian
products and normalizes them; sort comparisons repeatedly evaluate the
six-coordinate exponent key. These are source-level observations. The
production RSS figures are user-reported incident evidence; this PR does
not present a kernel profile proving their relative contributions.

## Implemented changes

1. **ProjectedSource.lean — reusable archive-bound targets.**
   The 512 entries select 218 distinct numerator inputs and 47 denominator
   inputs. Their 265 expansions have separate exact-list proof obligations,
   using eq_of_tableExponents and the existing kernel_rfl.
   Another 512 cheap bindings connect parsed fraction records to their
   indices. The original_eq_values theorem transfers through
   SourceReader.actual_eq_reader to the unchanged original checker.
   Individual coordinate checks do not decode, construct dictionaries,
   or expand source fractions.

2. **ProjectedBasis — reusable ambient values.**
   One 27-term common denominator and 768 projected outer entries are
   represented as literals. Of the outer entries, 290 are nonzero, with
   2,299 terms in total and at most 60 per entry. Every entry has a
   kernel-check obligation against outer q m (pivots m a).
   Opaque equality theorems transport their values without rebuilding
   those formulas for every coordinate.

3. **ProjectedEval.lean — projected-only arithmetic.**
   The evaluator uses SparseExpression.normalize, with its existing
   exact stable-order equality theorem. It retains full exponent equality,
   multiplication order, and both final-check normalizations; it assumes
   neither packed-key injectivity nor normalization idempotence.
   Its generic residual theorem requires exact denominator and outer-table
   bindings. Shared arithmetic definitions and instances are unchanged.

4. **ProjectedCertificates and 64 coordinate modules.**
   Each of the 512 coordinates first certifies a materialized residual,
   then checks the cleared identity over bound literals. Structural finite
   aggregation replaces quantified polynomial decision procedures.
   Shards bound independent obligations, while source/basis reuse and the
   new evaluator remove the repeated reconstruction within them.

The exact public statement remains:

~~~lean
theorem projected_checks (a b c : Fin 8) : projectedCheck a b c=true
~~~

Residual.lean, Flatten0/1/2.lean, Transport/*, KernelReflexivity.lean,
SparseRat.lean, SparsePullback.lean, SparseExpression.lean,
lean-toolchain, lake-manifest.json, and lakefile.toml retain their
original bytes. The new modules are discovered through existing imports;
default build targets and compilation arguments are unchanged.

## Evidence and trust boundary

- Deterministic source generation/checks passed for the basis, target
  values, and all coordinate files.
- Exact Python rational cross-products matched for all 512 generated
  candidates. This is an untrusted generation check, not a Lean proof.
- Source review covers all 512 distinct coordinates with no missing or
  duplicate index; every literal is connected by an explicit equality
  obligation before reaching the original Boolean checker.
- No new axiom declaration, sorry, admit, native_decide, or unsafe
  evaluation mechanism is introduced. The compiled transitive axiom
  status is **pending**, not inferred from this source inspection.
- The repository-wide source audit reported two pre-existing axioms
  collector-token findings in MatrixCertificateAudit.lean and
  WeightedReferenceMinorsAudit.lean; those files are unchanged.
- No completed projected Lean timing, CPU/RSS comparison, or compiled
  certificate-size measurement is available. No speedup factor or
  memory reduction is claimed.

## Reproduction without a build

From the repository root:

~~~sh
python3 lean/ci/projected_certificates.py --check
~~~

This reconstructs temporary inventories and checks all generated source.
It invokes no Lean or Lake process. To regenerate candidates, omit
--check. Candidate generation is never a substitute for the Lean
binding obligations.

## Future compilation and profiling commands — not executed

These commands are recorded for a later build-authorized handoff.
Use Lean 4.29.1 and the unchanged Mathlib revision
5e932f97dd25535344f80f9dd8da3aab83df0fe6.

First produce one standalone coordinate source without building:

~~~sh
python3 lean/ci/projected_certificates.py --check \
  --probe /tmp/ProjectedProbe000.lean --coordinate 0 0 0
~~~

Build only its shared prerequisites, then use the bounded direct compiler:

~~~sh
cd lean
lake build +Brent.Paper2.Archive.Ambient.ProjectedCertificates
python3 scripts/profile_projected.py --lean /path/to/lean-4.29.1/bin/lean \
  --source /tmp/ProjectedProbe000.lean --timeout 60 --memory-mib 4096 \
  --output /tmp/projected-bound-000
~~~

The profiling harness starts no dependency builds. It records command,
version, source/manifest hashes, wall and child CPU time, Linux wait4
peak RSS, and produced certificate sizes. A timeout is reported as
incomplete. Coordinate (6,6,4) is a useful later arithmetic stress
case; (2,3,0) has the largest generated residual, 126 terms.

Only after representative checks are acceptable, the exact projected
assembly and axiom commands are:

~~~sh
lake build +Brent.Paper2.Archive.Ambient.Projected
lake env lean -s 65536 -DElab.async=false ProjectedCertificateAudit.lean
~~~

These are projected-cone commands, not a production build.

## Remaining risks

Lean elaboration and kernel acceptance of the new modules are unverified.
The source/basis certificate cost must be measured separately from
coordinate cost; moving expensive work into an unmeasured binding module
would not by itself demonstrate the incident is fixed. Actual memory
behavior of the cached normalizer must likewise be measured.

The 64 independent coordinate modules can run concurrently under Lake,
so host-wide peak memory still depends on scheduling. Shared-definition
cache preservation limits recompilation but does not establish a runtime
budget. The bounded profiler is supplied for this later validation.

The Flatten team was notified on release PR #116 of the additive API
boundary. Its three primary modules are untouched, and the projected
source/basis/evaluator theorems are available for reuse.
