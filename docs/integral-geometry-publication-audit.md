# PROMETHEUS — publication audit

> Historical reproduction commands use the executable paths at the receipt-pinned revision. For archived publication-added programs, see [the separate worktree procedure](publication-reproduction/README.md) and [manifest](publication-reproduction/manifest.json). Do not restore scripts into the active Lean tree.
Baseline: 62065d53d123d6bea1d389a2ffc6d66b82860d57 (lean/to-compile).
Status: source inspection only; no local Lean/Lake/Elan available, network checkout unavailable. No kernel acceptance or measured compilation memory claimed. No paid cloud build requested.

## Declaration matrix (preliminary)
Status S = source declaration identified, not independently kernel checked; C = consequence route rather than literal manuscript claim; O = open or incomplete traceability. Paths below are relative to lean/Brent/Paper2 unless otherwise noted.

| Item | Source / declaration | Status and remaining evidence |
|---|---|---|
| 11 | DPS48Closure.dps48_local_dimension, dps48_dimension_and_jacobian | Source theorem: original ordered rational point, local dimension 151 and Jacobian rank 2153; current-head kernel receipt not independently established |
| 12 | Geometry/MarkedRegularity.dps48_regular; FieldModelGeometry.dimension_and_regular | Source theorems: rational and actual F3 local regularity/dimension routes; scheme-smoothness and algebraic-closure base-change consequences still need explicit closure |
| 27 | Integral.normal_elimination_exists; IntegralConsequences.actual_models_of_embedding; IntegralLocalCompletion.originalMarkedLocalCompletion | Source-level chain now reaches the original uncentered marked integral local ring: coefficient embedding, original-to-centered translation, localization, compatible finite quotients and mixed maximal-adic completion. Current-head kernel acceptance remains unverified |
| 28 | Integral.dpsR0_mod3; IntegralPrimeModels.actual_special_model; FieldModelGeometry.actual_special_dimension_and_regular | Actual F3 local dimension 151 and regularity have source theorems; the completed special-fibre identification is not yet separately stated as a theorem about the original marked special-fibre local ring |
| 29 | Integral.residuals_zero_of_generic_dimension; IntegralPrimeModels.odd_prime_models; IntegralLocalCompletion.originalMarkedLocalCompletion | Generic-fibre residual descent and odd-prime formal-model specialization are source theorems. Odd p requires p prime, p ≠ 2, and a selected 2153-minor determinant nonzero mod p. Associated-graded/Hilbert formalization remains open |
| 30 | Archive/Ambient/ResidualSound.full_residual, residual0/1/2, residual_projected | S: full tensor identities indexed by Fin 16 cubed, actual transport numerators/denominators; archive provenance pending |
| 31 | Archive/Ambient/Embedding.pivot_identity | O: candidate incidence binding; literal 96 identities not yet matched |
| 32 | Archive/Ambient/IntegerRank.source_rank | S: sourceQ built from sourceEntry, integral mod-3 rank |
| 33 | Archive/Ambient/ProjectedRank.normal_mod3; IntegerRank.normal_rank_ge; NormalComplement.normal_minor | S: modular rank 1805 and rational lower bound; exact rational upper bound trace pending |
| 34 | Archive/SixthLine/ResidualBinding.residual_binding, ideal_binding, sixthLineEquiv | C: actual flow and initial residual ideal; literal 512 transport checks not separately matched |
| 35 | Archive/NormalizedSection.factor_original; NormalizedSectionAlgebra.section_eval; Geometry/MovingCoreDimensionTransfer.completed_initial_residual | S: normalized fractions and actual target binding |
| 36 | Nonlinear/CrossRank.kernel_zero; ActualGraphCrossClosure.actual_cross_zeros | S/C: 160-column operator, actual weighted derivative and field descent |
| 37 | Nonlinear/OddJetRank.kernel_zero, generic_kernel; ActualMarkedOddClosure.actual_odd_zeros | S/C: 448-column operator and actual odd closure; exact route comparison pending |
| 38 | Residual/ActualAnchorCoefficient.Q; ActualAnchorRank84.residual_eq_table, rank84 | S: actual 576 x 84 matrix via nine groups |
| 39 | Residual/ActualAnchorRank84.residual_eq_table; ActualAnchorResidualDeterminant.residual_minor_det_1785 | S candidate: packed modular LU binds the literal 84-square table and proves determinant 1785; focused Lean receipt pending |
| 40 | Geometry/LocalSpectralRecovery.exists_matrix_cover; Spectral/Marked/Bindings | O: literal 16-projector and 32-anchor data mapping incomplete |
| 41 | Geometry/AbsoluteImageDimension.compatible_dimension, strict_absolute, transverse_dimension; AbsoluteCoreRecovery.core_dimension | Source theorems prove a strict inclusion of actual prime ideals and local lower bounds ≥8 and ≥9 at the mark. Exact dimensions 8 and 9 (upper bounds) are not yet established; do not label the dimensions exact |
| 42 | Geometry/ActualCoreDimension.exists_extended_chain, completed_dimension; MovingCoreDimensionTransfer.catalogue_lower; DPS48Closure.dps48_local_dimension | Source chain gives 142 free coordinates plus a nine-dimensional marked-core lower bound, hence a 151-step prime chain; exact upper-bound transfer must be tied to the same target ring before claiming equality |
| 43 | Archive/Ambient/CatalogueBinding; Geometry/CatalogueSparseTransfer.reverse_ideal_le | O: original published input table and archive byte binding not independently verified |
| 47 | Nonlinear/ActualGraphCrossClosure.actual_cross_zeros; ActualMarkedOddClosure.actual_odd_zeros; MarkedDescentFinal.marked_receiving | C: actual field identities; full literal source coefficient inventory O |
| 48 | Residual/RelativePivotHull.factor, h_nonzero; RelativeDivisor.factor, transverse_nonzero | O: compare exact g=he with manuscript parameter and regular relative ring |
| 49 | Residual/ActualAnchorPhysical.physical_minor_ne_zero; ActualAnchorVertical.vertical_minor_mod; ActualAnchorSchurComplement.normal_derivative | S/C: 2206 and 2831 literal; 2776 not established by nonzero alone |
| 50 | Residual/ActualAnchorResidualReferences; RelativeTarget.physical_regular | O: full regular divided references and anchors |
| 51 | Spectral/RelativeIdeal.exact_membership; Spectral/RiccatiExact; Residual/ActualAnchorRank84.pivot_eq_table, pivot_left_mul | O: actual full-ring Riccati and unit 46-minor transport |
| 52 | Residual/RelativePhysicalError.residual_packed, combine_error, physical_pullback | O: literal all-orders f_j=s_j H_j e expansion and units |
| 53 | verification/regenerate_dps48_jets.py; verification/certificates/dps48/verify_full_chain.sh | O: upstream regeneration receipts and independent provenance |
| 54 | verification/certificates/dps48/ARCHIVES.sha256; AUDIT_RECEIPT.sha256 | O: 12 external ZIPs not in tree; manifest is not freshly verified data |
| 55 | lean/DPS48ReleaseAudit.lean; lean/BrentAxiomAudit.lean; lean/ci/closure_groups.json | O: 181 closure groups, 772 targets and 653 audit entrypoints have no missing paths; complete trust coverage and exact-head kernel receipts remain pending |
| 56 | lean/lakefile.toml; .github/workflows/lean-audit.yml; lean/DPS48ReleaseAudit.lean | O: DPS48ReleaseAudit is a registered lean_lib and is explicitly run by the conditional RELEASE_GATE step; it is not a default target, and no exact-head release-gate receipt or committed-manifest comparison is available |

## Integral proof plan and mathematical consequences
For a coefficient ring A embedded in Q, the actual 2153-unit-minor coordinate change over A has an inverse commuting coefficientwise with base change. Killing the normal variables gives 151 free formal coordinates. The actual characteristic-zero centered quotient has dimension at least 151 by MovingCoreSlice.catalogue_lower, and the residual ideal vanishes by the maximum-dimension argument. IntegralConsequences contains this all-orders descent. The subsequent IntegralLocalCompletion modules now provide a source-level finite-quotient chain through the original polynomial Brent equations, localization at the original marked point, translation to centered coordinates, and the genuine mixed maximal-adic completion. The conclusion is source-level only until the exact current head is kernel-checked.
To finish: construct the canonical localization embedding R0 -> Q, prove normalization agrees with dps48 Rat, and compare the completed localized polynomial quotient at (p,x) with the centered quotient over Z_p. Do not identify Z_(p) with Z_p or confuse x-adic with (p,x)-adic completion. The same chart over F_p yields the special-fibre completed quotient after the actual comparison. For odd p require the unit-minor premise and invertibility of 16.
Under the proposed integral completion Z_3[[X_1,...,X_151]], the mixed maximal ideal is (3,X_1,...,X_151), so its associated graded ring has 152 generators, Hilbert series (1-t)^(-152), and degree-d Hilbert function binom(d+151,151). The 151-generator polynomial associated graded ring, Hilbert series (1-t)^(-151), and degree-d function binom(d+150,150) apply to the rational local ring and the F_3 special fibre. The integral mixed-maximal-adic associated-graded and all-degree Hilbert statements have not yet been formalized in Lean.

## Provenance and release trust
The twelve external archives must be supplied byte-for-byte and checked with sha256sum -c ARCHIVES.sha256 in their directory. The existing verify_full_chain.sh checks hashes, archive internal manifests, and twenty stage exit/log receipts. Replaying archived code is not independent regeneration. Independent residual rebuild/minor scripts and the rational jet reconstruction have narrower scopes; require exact source hashes, algorithm, outputs and comparisons before calling any regeneration independent.
The baseline BrentAxiomAudit uses Lean.CollectAxioms across imported Brent declarations (including private helpers), with propext, Classical.choice, Quot.sound only. This does not establish coverage of omitted modules or successful execution. Require a complete module inventory, explicit principal and integral audits, coverage for BINARY_SCHEME and RATIONAL_FAMILIES new declarations, and exact commit/pinned toolchain/dependency receipts. Record actual exit and RSS separately. Do not merge other agents' branches. No release acceptance until all obligations pass.

BINARY_SCHEME owns binary and symmetry items; RATIONAL_FAMILIES owns rational families and secondary theorem items. Their declarations and provenance must be appended to this matrix with literal/consequence distinction and kernel evidence. No coordination receipt has been obtained yet.


## Checkpoint 02 — coefficient maps, field geometry and finite comparison

New source candidates, all pending explicit kernel acceptance:
* `IntegralPrimeModels.toRat_injective`, `normalized_map_rat`, `actual_local_models`, `actual_rational_model`, `actual_special_model`: explicit localization embedding and original marked point.
* `IntegralPrimeModels.odd_prime_models`, `three_padic_model`: actual scaled integer Jacobian minor, unit normalization, local integers and coefficient maps to the residue field and p-adic integers. The odd-prime result requires p prime, p != 2, and an actual nondivisible selected 2153-square determinant.
* `FieldModelGeometry.actual_special_dimension_and_regular`: the actual F3 polynomial local ring, not merely a centered quotient, using the already existing Jacobian rank.
* `Brent.Formal.TruncatedPolynomialComparison.finiteEquiv`, `compatible` and `rectangular_cofinal`: exact polynomial/series comparison at each finite degree, with arbitrary polynomial relation ideals and cofinal coefficient/variable filtrations.

### Exact arithmetic replay of stored witnesses

The source tables were fetched at the PR head and independently decoded and evaluated using integer modular elimination. Results:
| Source blob (Git SHA-1) | Order | det mod 3943 | transpose | duplicate row | left inverse |
|---|---:|---:|---:|---:|---|
| 711f75bc0fcc4867c5aa5c9887c1a72d37d84809 (ActualAnchorRank84Witness) | 84 | 1785 | 1785 | 0 | pass |
| ce3caeaf0d384aeb0675158fcae5dc5eb7107a34 (ActualAnchorPhysicalMinorPackedRows) | 172 | 2776 | 2776 | 0 | pass |

The modular products were exact: all integer intermediates were below 2^53. The replay program `lean/ci/replay_publication_minors.mjs` records SHA-256 of its inputs when run in a checkout. This is independent arithmetic on the stored Lean tables, NOT independent regeneration from the archive, NOT a proof of the literal determinant values in Lean, and NOT a fresh archive hash receipt. The existing kernel bindings must still be accepted. Items 39 and 49 have this additional evidence.

### Completion comparison: precise remaining steps

For the actual local integer ring A=Z_(p), the final source-level implementation is now in IntegralLocalCompletion.originalMarkedLocalCompletion. It starts from the original uncentered coordinate ring and its marked maximal ideal, explicitly transports the mark under the centered polynomial automorphism, identifies the two marked localizations, and then takes compatible finite quotients by the maximal-adic powers. Its finite comparison uses the actual Brent equation ideal and the rectangular (p^n,X^n) filtration.

1. The original marked ideal is the kernel of the explicit evaluation/reduction map to F_p; the centered coordinate automorphism transports it exactly.
2. The original and centered coordinate quotients are ring-equivalent, and the induced map on marked localizations is explicit (originalToCenteredLocal).
3. Compatible finite quotients retain the full centered Brent equation ideal; the coefficient reduction identifies Z_(p)/(p^n) with Z/p^n and never identifies Z_(p) with Z_p.
4. Cofinal rectangular and mixed maximal-adic filtrations yield the completion equivalence. At p=3 the source theorem is originalMarkedLocalCompletion, with target MvPowerSeries (Fin 151) (PadicInt 3).
5. The special-fibre actual local ring has a separate dimension-and-regularity theorem. A distinct completed special-fibre statement and the graded/Hilbert Lean declarations remain outstanding.
6. These are source-level declarations. No current-head kernel acceptance is asserted.

### Trust gates

DPS48ReleaseAudit now explicitly prints axioms of the new public declarations. BrentAxiomAudit directly imports the new modules and fails if any required principal module is missing from its environment inventory; its original three-axiom whitelist is unchanged. This is source-level audit wiring, not an audit receipt. The previous development-candidate and manuscript checks passed for the first PR revision, but were not a kernel receipt for these new changes. The local Lean toolchain remains unavailable. No workflow was manually dispatched and no paid Cloud build requested.

The older conditional comments in Main.lean describe an intermediate composition, not the final public theorem in DPS48Closure. Do not edit that widely imported Lean file just to refresh a comment: that would invalidate dependency cache unnecessarily. The current audit document supersedes that historical status text for the principal release. No other branch was merged.

## Successor checkpoint: finite localization comparison

`Brent.Formal.FiniteLocalizationComparison` adds a source candidate for the exact finite-quotient localization step: if J contains P^n at a maximal ideal P, all denominators outside P are units modulo J, the localized reduction is surjective, its kernel is exactly the extended ideal, and the quotient of the localization is ring-equivalent to the original quotient. This supplies the localization portion of completion step 1 for any ideal containing a maximal-ideal power; it does not yet construct the compatible inverse-limit isomorphism or identify coefficient quotients. Focused candidate cones now separately verify finite comparisons and actual field/integral model declarations. Kernel acceptance is pending.

## Successor checkpoint: compatible marked quotients

`localizedMap_compatible` and `quotientEquiv_compatible` establish source candidates for naturality under each inclusion of finite quotient ideals. The proof compares the actual ring homomorphisms on the unlocalized ring and invokes the localization universal property. This supplies the transition-map compatibility required for the inverse-limit argument; constructing the limit and the coefficient-wise p-adic identification still requires Lean work. No kernel receipt is claimed.

## Successor checkpoint: prime-power coefficient completion

Added `Brent.Formal.PrimePowerCoefficientComparison`: exact kernels and surjectivity of reduction from the local integers and p-adic integers at every p^n; an isomorphism of their finite coefficient quotients compatible with all transition maps; and a candidate ring equivalence between the maximal-adic completion of the local integers and PadicInt p, using the two actual inverse-limit universal properties. These are separate from the mixed (p,X)-adic polynomial/series comparison, which still needs the joint filtration and marked equation quotient transport. Kernel verification is pending.

## Cofinal completion transfer

Added `Brent.Formal.CofinalFiltration.completionEquiv`: a compatible isomorphism of finite quotients under two-sided cofinal bounds I^(2n) <= K_n <= I^n induces an isomorphism of actual adic completions, using the universal property and explicit quotient transitions. The rectangular filtration of a sum of ideals satisfies those bounds. This is the general inverse-limit step for the mixed (p,X)-adic comparison; the coefficient and centered-equation finite-level equivalences still must be instantiated together. Candidate only until kernel receipt.

## Polynomial coefficient reduction

`PolynomialCoefficientComparison.kernel_map` identifies the exact polynomial kernel of coefficient reduction by a coefficientwise monomial argument. `finiteEquiv` includes arbitrary relation ideals; `map_relation_and_variables` retains both the centered relations and all variable-ideal powers. `compareThrough` compares the two original polynomial presentations via their common finite coefficient quotient, subject to equality of the actual mapped relation ideals. The general finite comparison is a source candidate; the specialized prime-power comparison module compiled at ffd570e, but its combined axiom audit was blocked by the separate cofinal-completion elaboration errors, now repaired in ceb5999. No global completion claim yet.

## Mixed-adic completeness

`MixedAdicCompleteness.rectangle_mem_iff` identifies the low-degree coefficient conditions for the exact rectangular ideal, rather than an assumed coefficientwise topology. `complete_of_coefficient` proves separatedness and existence of limits for the mixed ideal generated by the principal coefficient ideal and the variables. Mathlib already provides `IsAdicComplete` for the p-adic integers, so `padicCompletionEquiv` compares the actual maximal-adic completion of the p-adic series ring to the series ring. Source candidates only; the theorem for the original Brent local ring still needs quotient/localization transport and the actual chart equivalence.

## Mixed-adic coefficient comparison

`MixedAdicCoefficientComparison` gives the candidate actual mixed-adic equivalence of formal series over the local integers and p-adic formal series. It proves the principal coefficient kernel on all power series, finite rectangular quotient equivalences through ZMod(p^n)[[X]]/(X)^n, transition compatibility, and applies the cofinal completion transfer and p-adic completeness. This step is general in the number of variables and prime p. The remaining application is the actual Brent centered polynomial and localized quotient comparison, followed by the established chart. All new declarations require their kernel receipts.

### Item 39 — exact residual determinant source candidate

A new Lean module, `ActualAnchorResidualDeterminant`, reconstructs the
84-square residual table as an explicit packed modular LU factorization.
The generator used no row swaps; the lower factor is unitriangular and the
upper diagonal product is 1785 in `ZMod 3943`. Seven bounded row blocks
state the complete factorization against `residualTable`; the existing
`residual_eq_table` then transports it to the original `residualMinor`.
The unified `VeridonPublicationAudit` exposes the exact determinant theorem
and prints its transitive axiom inventory.

This is a source-level proof candidate only. No Lean executable is available
in this session, no kernel receipt is claimed, and no CI was dispatched.


## Final KERNIX checkpoint — current source inventory (2026-12-05)

The completion chain is no longer merely a centered formal-chart candidate. The source declaration
`Brent.Paper2.IntegralLocalCompletion.originalMarkedLocalCompletion` has the exact source type
`AdicCompletion (maximalIdeal OriginalMarkedLocalRing) OriginalMarkedLocalRing ≃+* MvPowerSeries (Fin 151) (PadicInt 3)`.
Its dependencies explicitly include `originalToCentered`, `originalToCenteredLocal`,
`centeredFormalFiniteEquiv`, `centeredFormalFiniteEquiv_compatible`,
`actualMarkedLocalCompletion`, and `centeredFormalMaximalCompletion`. This is the original
uncentered marked coordinate-ring localization, not merely the ambient centered formal quotient.

The standalone bridge `IntegralLocalRingCompletionBridge.actualThreeAdicCompletion` is a second
source route through the localized centered polynomial quotient. The original-mark theorem above
is the preferred publication-facing declaration because it explicitly names the original marked localization.

The mixed-adic foundation uses separate `IsHausdorff` and `IsPrecomplete` constructions for the
rectangle filtration; the pinned mathlib definition of `IsAdicComplete` extends precisely those two
classes. The `exact {}` at the end of `complete_of_coefficient` constructs that class from the two
local instances; it is not a `sorry` or an axiom.

No Lean/Lake kernel acceptance for the current PR head is claimed. The audit entrypoint
`lean/OriginalIntegralCompletionAudit.lean` prints axiom dependencies for the principal completion and
localization declarations, but the source of that file is not itself a completed audit receipt.

Publication blockers still visible in the current source inventory:
- Item 41 proves strict inclusion and lower bounds `≥8` and `≥9`, not exact dimensions 8 and 9;
  the corresponding upper bounds remain open.
- Item 42 has a 151-step lower-bound chain from 142 added variables and a nine-dimensional core.
  Equality requires an upper bound for the same target ring, not merely the rational DPS48 local ring.
- Item 28 has actual F3 local dimension and regularity, but a separate theorem identifying the
  completed original special-fibre local ring is not yet present.
- The mixed integral associated graded ring has 152 generators. The rational and special-fibre
  associated graded rings have 151. The all-degree Hilbert functions and series remain mathematical
  consequences, not Lean declarations.
- Item 12's rational regularity and the F3 regularity route exist as source theorems; scheme
  smoothness and algebraic-closure base-change consequences need explicit statements.
- All source theorems remain pending kernel acceptance at the exact PR head.

## Successor checkpoint — remaining publication obligations (source candidates)

This checkpoint supersedes the *absence-of-source* entries in the preceding
KERNIX checkpoint, not its requirement for an exact-head kernel receipt.
The six listed gaps now have new candidate declarations:

| Audit item | Publication-facing Lean declaration |
| --- | --- |
| 12 | `PublicationSmoothness.rational_smoothAt`, `special_smoothAt`, `rational_algebraicClosure_smoothAt`, `special_algebraicClosure_smoothAt` |
| 19 (rational completion) | `FieldLocalCompletion.originalRationalCompletion` |
| 28 | `FieldLocalCompletion.originalSpecialCompletion`, `normalizedSpecialCompletion` |
| 41 | `Geometry.AbsoluteImageDimension.compatible_exact`, `actual_transverse_exact` |
| 42 | `Geometry.ActualCoreDimension.completed_upper`, `completed_exact` |
| Hilbert | `PublicationHilbert.rational_hilbert_actual`, `special_hilbert_actual`, `integral_hilbert_actual`, `integral_hilbert_actual_card` |

The exact-dimension candidates use the actual catalogue surjection to
bound the target of the 151-step chain and preserve dimension through the
common ordered cover. The field-completion candidates retain the actual
original marked coordinate-ring localization and all equation ideals in
the finite-level comparisons. The smoothness candidate uses an explicit
selected-equation comparison and square-zero lifting, rather than
merely asserting that a regular local ring is smooth.

For the Hilbert function, `Brent.Formal.PublicationHilbert.mixed_mem_iff`
is the candidate coefficient description of the **actual** mixed powers:
the coefficient of a monomial of degree d must be divisible by
3^(max(n-d,0)) in degree n of the filtration. The publication module
uses the exact completion-evaluation kernels to compare consecutive
maximal-adic layers of the original rings, not just cofinal rectangular
quotients. The proposed all-degree dimensions are choose(150+n,n)
in the rational and special rings, and choose(151+n,n) in the integral
ring. These are the coefficient formulas for (1-t)^(-151) and
(1-t)^(-152), respectively. This checkpoint does not separately
construct an isomorphism of the entire associated graded algebra.

**Verification status:** candidate source only; zero new kernel receipts
for these six gaps. The modules have not been elaborated in Lean in this
session. No claim that they compile or that the audit is discharged is
made. The full original audit remains subject to its other traceability
obligations and its frozen-head axiom whitelist.

The focused entrypoint is `lean/PublicationClosureAudit.lean`.
In a separate checkout of the final reviewed revision with the pinned
Lean v4.29.1 / Mathlib dependency and compatible cache, run:

```sh
cd lean
lake build Brent.Paper2.Geometry.PublicationExactDimensions Brent.Paper2.FieldLocalCompletion Brent.Paper2.PublicationSmoothness Brent.Paper2.PublicationHilbert
lake env lean PublicationClosureAudit.lean
```

The build must exit successfully, and the printed transitive axioms must
satisfy the existing release whitelist. A failure or missing receipt is
a blocker, not evidence of proof. No old production imports, release
reference, Lake configuration, or cache artifacts were changed by this
checkpoint; no Cloud job was canceled or manually launched.


## Successor checkpoint — original audit numbering: 8, 27, 49

The numbering here follows the original 56-item audit supplied by the
publication coordinator, not the earlier local completion subinventory.

- **8:** `PublicationFiniteJets.rational_sixth_jet` and
  `special_sixth_jet` compare the actual original local rings modulo
  their seventh maximal-ideal powers with the 151-variable truncated
  polynomial rings. This is an all-orders completion consequence, not
  the independent archived finite certificate requested in item 46.
- **27:** `PublicationAssociatedGraded.rationalAssociatedGraded` and
  `specialAssociatedGraded` give candidate ring isomorphisms with
  151-variable polynomial rings; `PublicationIntegralGraded.originalAssociatedGraded`
  gives the corresponding integral mixed graded ring over F3 with
  152 variables. The source defines the associated graded ring as
  the canonical Rees quotient R[It]/I R[It]. The leading-form map
  must be multiplicative, surjective, and have exactly the extended
  ideal as its kernel. The homogeneous representative theorems retain
  the grading. The integral proof uses the uniformizer as the additional
  direction and checks multiplication by exact series monomial lifts.
- **49:** `Residual.ActualAnchor.physical_minor_det_2776` states the
  literal determinant of the original 172-square physical minor.
  A generated sparse permuted LU certificate is checked in Lean against
  the unchanged physical witness. Independent arithmetic confirmed
  all 29,584 factor entries and determinant 2776 modulo 3943; this
  arithmetic run is not a kernel receipt.

The focused audit now imports these modules and prints their transitive
axioms. Source candidates have not been elaborated or kernel-accepted
in this session. In particular no completed status is asserted for
item 49's other literal pivots, the independent item 46, the remaining
catalogue and restricted-geometry items, or gates 54–56. No existing
production module, release reference, or cache artifact was changed
by this checkpoint.


## Successor checkpoint — original audit item 29

`Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_models`
is a candidate statement for the original marked integral and special
fibre local-ring completions at an arbitrary odd prime p. The hypotheses
are that p is prime, p is not 2, and a selected 2153-square minor of the
actual scaled integer Jacobian has determinant not divisible by p
(with injective column selection). The proof retains the translation of
the original polynomial relation ideal, its reduction mark, the
localization, exact finite-power quotient comparisons, and compatibility
of their transition maps.

The two targets are Z_p[[X_1,...,X_151]] and
F_p[[X_1,...,X_151]], respectively. The former uses the full mixed
maximal-adic topology. The uncompleted local integers are not identified
with Z_p. The theorem `exists_fixed_admissibility_minor` supplies a
nonzero determinant from the known unit-minor witness at 3; the same
witness works at every odd prime not dividing it. No assertion is made
about primes for which that chosen minor vanishes modulo p (a different
minor could be invertible).

The new module is isolated from the prior production import graph.
`PublicationClosureAudit.lean` now imports it and prints its axioms.
These are source candidates only; neither elaboration nor kernel
acceptance has been obtained in this session. No cache artifact, Lake
configuration, production release, or Cloud job was modified.


## Successor checkpoint — original audit items 31, 33, 34

The original manuscript Appendix F specifies 96 incidence scalar
products, the 499 source and 1805 projected normal ranks, and 512
sixth-line transport identities. Review found that their arithmetic
certificates already exist in `Ambient/Lines.lean`,
`Ambient/NormalAnnihilation.lean` and `Transport/TensorCertified.lean`.
They must not be recomputed just to create publication-facing theorem names.

The new isolated module
`Brent.Paper2.Archive.Ambient.PublicationIncidenceRankTransport`
adds the following explicit bindings:

* **31:** The 32 incidence pairs at each of the three vertices are
  distinct and are the complement of the 32 pairs read from the exterior
  term constructor (taking the third-mode transpose into account).
  `incidence_rational` interprets their numerator identities as rational
  vector/covector scalar products. A source-level comparison of all three
  pair lists found 32 distinct exterior pairs and no intersections with
  the corresponding incidence lists at each vertex.
* **33:** `projected_normal_rank_1805` identifies the manuscript's full
  tensor-space projection with the efficient stored normal matrix and
  reuses its existing exact characteristic-zero rank proof. The lower
  bound transfers the integral modular witness; the upper bound follows
  from source rank 499 and exact rational matrix annihilation.
  `actual_normal_minor` binds the selected minor to the derivatives of
  the actual formal normal equations.
* **34:** `equationIndex` enumerates the full 8-by-8-by-8 tensor with
  a two-sided inverse. `original_data_binding` reuses the certified
  embedded text reader; `target_is_pivot_subtensor` binds its target to
  the pivot subtensor of the ambient residual. `scaledT_eq` retains the
  original scaling polynomial, and `F4_all_512` states the rational
  transport identity for every index and every field interpretation
  with the appropriate nonzero denominators. The marked common
  denominator is -8.

No new large numerical certificate is introduced. The source-level
index checks in the new module are small; the remaining proofs reuse
existing theorem declarations. The full independent authentication of
the external line-incidence files, group labels, triangular substitutions
and scan input (item 43/53 provenance) is not supplied by this checkpoint;
the original raw files were not located in the reviewed tree. The
comparison is with the stored line formulas and outer constructor.
The new declarations have not been elaborated or kernel-accepted in
this session. Focused axiom entrypoints are in PublicationClosureAudit.
No cache, production imports, release or Cloud job was changed.


## Successor checkpoint — original audit items 48–52

At source level the existing physical closure already constructs the
compatible divisor, regular reference matrices, graph charts, exact
physical block equations and residual stack. New publication modules
strengthen the interfaces instead of replacing the prior certificates.

| Item | Publication-facing declaration / scope |
|---|---|
| 48 | `PublicationRelativeHull.solution_kernel`, `originalRelativeEquiv`, `original_relative_regular`, `original_relative_dimension`, `divisor_kernel`, `exact_divisibility`: exact completed quotient by the 172 original selected equations, ten-dimensional regular hull, normalized nonzerodivisor and shared 84 divided errors with zero marked value. This does not separately identify an uncompleted algebraic local ring. |
| 49 | `PublicationRelativePivots.physical_pivot`, `vertical_pivot`, `schur_derivative`: good-denominator reduction of the actual rational determinant/derivative to 2776, 2206 and 2831. The vertical proof requires only the first pivot and lower two-by-two block; it does not assert binding of the two unused lower z entries. The order-five determinant derivative has residue 2332, not 2831, because of the additional unit Schur pivot determinant. |
| 50 | `PublicationRelativeGroups.reference_units`, `reference_mark`, `moving_reference_divided`, `moving_reference_mark`, `alternate_reference_binding`: original regular R/S/Y references and exact divided rows/columns, with their existing rational anchor bindings. |
| 51 | `ActualPhysicalClosure.charts_bound`, `PublicationRelativeGroups.chart_data`, `relative_ideal_membership`, `spectral_pivots_units`: the actual graph charts retain the original physical group data; all 64 equations belong to the selected 46 ideal in each group. Existing Riccati identities are included in the axiom inventory. |
| 52 | `PublicationRelativeGroups.exact_error_expansion`, `H_mark`, `group_scales`, `actual_stack_unit`, `shared_error_zero`, `full_tensor_closure`: the actual f_j=s_j H_j e, with the same e in all nine groups, scale 1 in the two moving groups and h in the other seven; the common stack uses the actual marked H/L and concludes all physical tensor coordinates. |

The strengthened chart construction retains equality of its data with
the actual physical groups; the old Nonempty interface did not state
that equality. The divided error is chosen from the divisor factorization
before using the rank-84 elimination, not set to zero using the desired
conclusion. Determinant transport is performed on the admissible
rational-denominator subring. The 2776 result relies on the existing
candidate sparse LU certificate. Independent provenance against the raw
external arithmetic archive remains a separate item 43/53 obligation.
No claim of exact rational equality to the archive's different choice
of normal representative is made.

**Status:** candidate source and traceability improvement only.
No Lean executable is available in this environment, so no new
elaboration or kernel receipt exists for these declarations.
The focused publication axiom entrypoint includes them. No old
production module, cache, release reference, or Cloud job was changed.
