# PROMETHEUS — publication audit
Baseline: 62065d53d123d6bea1d389a2ffc6d66b82860d57 (lean/to-compile).
Status: source inspection only; no local Lean/Lake/Elan available, network checkout unavailable. No kernel acceptance or measured compilation memory claimed. No paid cloud build requested.

## Declaration matrix (preliminary)
Status S = source declaration identified, not independently kernel checked; C = consequence route rather than literal manuscript claim; O = open or incomplete traceability. Paths below are relative to lean/Brent/Paper2 unless otherwise noted.

| Item | Source / declaration | Status and remaining evidence |
|---|---|---|
| 11 | DPS48Closure.dps48_local_dimension, dps48_dimension_and_jacobian | S: original ordered rational point, rank 2153 and dimension 151; kernel receipt pending |
| 12 | Geometry/MarkedRegularity.dps48_regular | S: regularity; smoothness and algebraic closure comparison O |
| 27 | Integral.normal_elimination_exists; IntegralConsequences.models_of_dimension, actual_models_of_embedding | S candidate: all-orders centered quotient; explicit coefficient embedding and actual maximal-adic completion identification O |
| 28 | Integral.dpsR0_mod3; IntegralConsequences.actual_models_of_embedding | S candidate: centered special fibre; completion, regularity and dimension 151 O |
| 29 | Integral.residuals_zero_of_generic_dimension | S: generic dimension descent; odd-prime unit minor specialization, graded rings and Hilbert formulas O |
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
| 41 | Geometry/AbsoluteImageDimension.compatible_dimension, strict_absolute, transverse_dimension; AbsoluteCoreRecovery.core_dimension | S/C: strict prime comparison and lower bounds 8,9; exact dimensions and original image mapping review pending |
| 42 | Geometry/ActualCoreDimension.exists_extended_chain, completed_dimension; MovingCoreDimensionTransfer.catalogue_lower; DPS48Closure.dps48_local_dimension | S: explicit 142 added coordinates and nine-dimensional lower bound, upper bound via rational rank |
| 43 | Archive/Ambient/CatalogueBinding; Geometry/CatalogueSparseTransfer.reverse_ideal_le | O: original published input table and archive byte binding not independently verified |
| 47 | Nonlinear/ActualGraphCrossClosure.actual_cross_zeros; ActualMarkedOddClosure.actual_odd_zeros; MarkedDescentFinal.marked_receiving | C: actual field identities; full literal source coefficient inventory O |
| 48 | Residual/RelativePivotHull.factor, h_nonzero; RelativeDivisor.factor, transverse_nonzero | O: compare exact g=he with manuscript parameter and regular relative ring |
| 49 | Residual/ActualAnchorPhysical.physical_minor_ne_zero; ActualAnchorVertical.vertical_minor_mod; ActualAnchorSchurComplement.normal_derivative | S/C: 2206 and 2831 literal; 2776 not established by nonzero alone |
| 50 | Residual/ActualAnchorResidualReferences; RelativeTarget.physical_regular | O: full regular divided references and anchors |
| 51 | Spectral/RelativeIdeal.exact_membership; Spectral/RiccatiExact; Residual/ActualAnchorRank84.pivot_eq_table, pivot_left_mul | O: actual full-ring Riccati and unit 46-minor transport |
| 52 | Residual/RelativePhysicalError.residual_packed, combine_error, physical_pullback | O: literal all-orders f_j=s_j H_j e expansion and units |
| 53 | verification/regenerate_dps48_jets.py; verification/certificates/dps48/verify_full_chain.sh | O: upstream regeneration receipts and independent provenance |
| 54 | verification/certificates/dps48/ARCHIVES.sha256; AUDIT_RECEIPT.sha256 | O: 12 external ZIPs not in tree; manifest is not freshly verified data |
| 55 | lean/DPS48ReleaseAudit.lean; lean/BrentAxiomAudit.lean | O: source audit whitelist correct; complete import coverage and actual kernel log pending |
| 56 | lean/lakefile.toml; release workflow; dependency lock | O: DPS48ReleaseAudit absent from inspected defaultTargets; ReleaseTrustAudit not found in baseline tree; explicit release gate and exact SHA receipt needed |

## Integral proof plan and mathematical consequences
For a coefficient ring A embedded in Q, use the actual 2153-unit-minor coordinate change over A. Its inverse commutes coefficientwise with base change. Killing the normal variables gives a free-series quotient with 151 variables. The actual characteristic-zero centered quotient has dimension at least 151 by MovingCoreSlice.catalogue_lower, with unconditional receiving compatibility from DPS48Closure. The residual ideal in the rational free series ring must be zero since every nonzero ideal lowers dimension. Injectivity of A -> Q then kills every integral residual coefficient. IntegralConsequences implements this chart argument as a new source candidate, including arbitrary nontrivial coefficient base change; it does not identify the actual adic completion yet.
To finish: construct the canonical localization embedding R0 -> Q, prove normalization agrees with dps48 Rat, and compare the completed localized polynomial quotient at (p,x) with the centered quotient over Z_p. Do not identify Z_(p) with Z_p or confuse x-adic with (p,x)-adic completion. The same chart over F_p yields the special-fibre completed quotient after the actual comparison. For odd p require the unit-minor premise and invertibility of 16.
Once those isomorphisms are established, the regular local dimensions are 152 and 151 respectively. Over the fields Q and F3 the associated graded ring is polynomial on 151 variables by total-degree filtration. Degree d has dimension binom(d+150,150), length modulo m^(d+1) is binom(d+151,151), and the Hilbert series is (1-t)^(-151). These are mathematical consequences, not yet Lean declarations here.

## Provenance and release trust
The twelve external archives must be supplied byte-for-byte and checked with sha256sum -c ARCHIVES.sha256 in their directory. The existing verify_full_chain.sh checks hashes, archive internal manifests, and twenty stage exit/log receipts. Replaying archived code is not independent regeneration. Independent residual rebuild/minor scripts and the rational jet reconstruction have narrower scopes; require exact source hashes, algorithm, outputs and comparisons before calling any regeneration independent.
The baseline BrentAxiomAudit uses Lean.CollectAxioms across imported Brent declarations (including private helpers), with propext, Classical.choice, Quot.sound only. This does not establish coverage of omitted modules or successful execution. Require a complete module inventory, explicit principal and integral audits, coverage for ATLAS and HELIOS new declarations, and exact commit/pinned toolchain/dependency receipts. Record actual exit and RSS separately. Do not merge other agents' branches. No release acceptance until all obligations pass.

ATLAS owns binary and symmetry items; HELIOS owns rational families and secondary theorem items. Their declarations and provenance must be appended to this matrix with literal/consequence distinction and kernel evidence. No coordination receipt has been obtained yet.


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

For the actual local integer ring A=Z_(p), set B=A[X_1,...,X_2304]/(centered Brent equations), and m=(p,X)B. Localize B at m. The following sequence proves the desired completion identification mathematically; only the finite polynomial/series comparison and rectangular cofinality are new Lean source candidates so far.

1. Powers of m and the images of (p^n,(X)^n) are cofinal. In a quotient by either family with n>0 the maximal ideal is nilpotent and the residue is F_p. Every element outside m is already invertible in these quotients. Hence localization does not change them.
2. Modulo p^n the canonical localization of Z at p has the same residue ring as Z_p, namely Z/p^n. This is an isomorphism of coefficient rings, not of Z_(p) with Z_p.
3. Transport the actual centered polynomial equations modulo p^n and apply the finite polynomial-series equivalence. The all-orders formal coordinate change and its inverse, including all residual zero equations, commute with this reduction. They preserve the variable ideal and its powers because both substitutions are centered.
4. Consequently each rectangular quotient is naturally isomorphic to (Z/p^n)[[x_1,...,x_151]]/(x)^n; the maps are compatible with changing n. The limit of this system is Z_p[[x_1,...,x_151]]: every monomial coefficient is a compatible sequence of residues in Z/p^n for n larger than its degree. Ring operations are compatible coefficientwise because each convolution coefficient is a finite sum.
5. For the special fibre and the rational point, the analogous argument uses just the variable powers, giving the complete power-series rings over F3 and Q.
6. Formalize the finite-level localization, coefficient quotient comparison, and the inverse-limit identifications in Lean; then transfer regularity, dimension and associated graded statements. No claim of actual mixed-characteristic completion or graded/Hilbert kernel acceptance is made yet.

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

