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
| 39 | Residual/ActualAnchorRank84.residual_minor_ne_zero | C: inverse witness proves nonzero, not literal determinant 1785 |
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
