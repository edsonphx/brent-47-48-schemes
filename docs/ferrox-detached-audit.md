# FERROX — detached proof-source handoff

Base: ef87f28ed67c57fe95963bf2e674ba0c54dfc39f.
The coordinator owns all ref updates and integration. No branch was created or
updated, no release/infrastructure/production import was modified, and no CI
was dispatched by FERROX. The commits are Git objects, not a new branch.
Because other agents have advanced the shared branch, integrate the additive
patches on the current head; do not reset the shared branch to this chain.

## Candidate cones

| Commit | Scope | Standalone audit |
|---|---|---|
| 2ca54d85f291ebe956deaf7b558f5192974b2d47 | Literal Appendix supports, actual sparse J, half-residual | FerroxLiteralWitnessAudit |
| 93f437f314d53f87326a06ba78645fff0240572b | Rank-multiset invariant, extension-field inequivalence | FerroxRankFingerprintAudit |
| 3d07a89e8cf6bd366ec0378ac4c791b72c37ccd1 | Explicit three-dimensional central differential kernel | FerroxCentralKernelAudit |
| 145ff84d166dbd8ea460e18b7f2a4237ae9f7518 | Actual local domain and integral reduction consequences; arbitrary local residue fields | FerroxLocalGeometryAudit |
| 7ed3d6d401128d4203d8ec7050b0939119fa0585 | Selected-equation quotient and independent-relation cotangent bound | FerroxSelectedEquationsAudit |
| d309821df0ae2e551a035ca98f6c0cc06544bf3d | Square-zero correction with a unit selected Jacobian minor; source-review fixes | FerroxSquareZeroCorrectionAudit |

## Evidence and limits

Independent exact arithmetic replay established J rank 2117, augmented
rank 2118, orbit rank 139, the six printed supports against the actual
Jacobian and half-residual, 846 factor ranks, and 2256 Gamma47-B to C5
coordinate comparisons. The literal mask source is separately bound to
verification/hensel-witnesses.json by verification/ferrox_witness_binding.py.
The six cones above are **uncompiled Lean source candidates**, not kernel
receipts. No audit item is closed on the strength of these candidates.
No new axioms, sorry or admit are intended; check transitive axioms on
every declaration. The integral statements depend on the inherited
Atlas.SpecialFiberReduction / OrbitParameterRigidity / RamifiedObstruction
cones and are not an independent replacement for them.

Validation, after coordinator-approved integration and dependency build:
- Run python3 verification/ferrox_witness_binding.py at repository root.
- Under lean/, compile the six audit modules with lake env lean, in order,
  after building their imported modules (or use existing target discovery).
- Examine all #print axioms output. Do not accept theorem declarations with
  kernel errors or unintended assumptions.

## Remaining actual geometric obligation

SelectedEquations uses the genuine ambient polynomial localization and
selected ideal, not a formal surrogate. If accepted, the 2117-equation
quotient is the full marked local ring, with an invertible minor at the mark.
SquareZeroCorrection implements the exact infinitesimal correction step,
using the existing cubic Taylor expansion. It is not yet the formal
smoothness theorem: one must lift an arbitrary algebra hom from the
selected quotient to a square-zero quotient B/I. Lift all coordinate
values, show the determinant is a unit in B because its residue is a unit
and I is square-zero, correct the equations, and extend the corrected
evaluation across all ambient denominators (units lift across nilpotent
ideals). Factor through the selected ideal and prove compatibility with
the original map. Then apply Mathlib's actual formal smoothness lifting
criterion and transport along the selected-local algebra isomorphism.
The finite-type geometric smoothness statement needs that final bridge.

For local openness, construct the actual finite-type symmetry orbit map
on the invertible group chart and identify its image with the orbit.
Full differential rank and the local domain/regularity result give the
expected dimension and dominance at the marked component. The image is
constructible by Chevalley; a dense constructible subset of an irreducible
component contains a nonempty relative open, and group translations move
that open throughout the orbit. Use the local domain result to exclude
other components in an open neighborhood of the mark. Over algebraically
closed extensions, establish the corresponding rational-point orbit-image
claim; a formal germ alone is not a proof of actual orbit openness.
This is the mathematical route, not a checked Lean theorem.

No CI wait or shared ref update is required to prepare these sources.
