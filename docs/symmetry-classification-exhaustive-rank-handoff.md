# SYMMETRY_CLASSIFICATION exhaustive rank and chart handoff

**Status:** exact arithmetic replay completed; Lean source candidates staged; no Lean kernel receipt for this detached chain. Do not mark the audit closed on the basis of this document alone.

## Traceability

- Domain: `Brent.Paper2.SymmetryClassification.Presentation`, the 21 stored presentations in `Classification.lean`.
- Four actual symmetry classes of sizes 18/1/1/1, with distinct exact trace invariants 2/4/8/17.
- `Rank/AllPresentations.lean` binds the actual factor coordinates to that exact domain; states Jacobian rank 2153 and orbit rank 141 over Q and F3, plus kernel dimension 3 and the rational kernel span of the three scalar gauges.
- `Rank/FieldAction.lean` and `Rank/JetTransport.lean` give a field-independent gauge action and tangent equivalence, without a smoothness assumption and without a Q-to-F3 homomorphism.
- Ten distinct catalogue tables: 23040 independently replayed ternary gauge scalar equalities; 141 independent orbit directions per table; 1746 packed elimination operations in total. Eight ALT entries use the existing exact parent table bindings, not fingerprints.
- Three singleton classes: exact integral products with 10 transverse vectors each, and saturated combined 151-dimensional Jacobian kernels; full packed modular rank traces from the preceding detached commits.
- `Chart/All.lean`: five explicit bindings, DPS48 t=1/4, LWH t=1, Agarwal t=2, replacement h=-1/2 and h=-3/2. Independently checked 11520 rational factor equalities and 720 scalar entries, all product one.
- Independent replay data: `verification/symmetry-classification-chart-binding.json`, `docs/symmetry-classification-catalogue-replay-{1,2,3}.json`. These are arithmetic replay records, not Lean receipts.

## Kernel audit targets

`lean/SymmetryClassificationCatalogueRankAudit.lean` prints the axiom dependencies of the aggregate statements and tangent transport. Run together with the previous standalone SymmetryClassification audit targets after source integration. No CI dispatch or shared-ref update was requested/performed by SYMMETRY_CLASSIFICATION.

## Open gates

- Lean elaboration, kernel replay, axiom audit and integration review for this detached chain.
- Authenticate and enumerate the complete external Kauers catalogues and bind all original files to checked classifications; previous retrieval attempts did not supply the full collections. Do not equate the finite 21-presentation scan with exhaustive Kauers coverage.
- Universal first-chart involution beyond the five checked parameter bindings, if required by the manuscript obligation.
