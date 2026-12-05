import Brent.Paper2.Geometry.PublicationExactDimensions
import Brent.Paper2.FieldLocalCompletion
import Brent.Paper2.PublicationSmoothness
import Brent.Paper2.PublicationHilbert
import Brent.Paper2.PublicationFiniteJets
import Brent.Paper2.PublicationAssociatedGraded
import Brent.Paper2.PublicationIntegralGraded
import Brent.Paper2.Residual.PublicationPhysicalDeterminant
import Brent.Paper2.OddPrimeLocalCompletion
import Brent.Paper2.Archive.Ambient.PublicationIncidenceRankTransport
import Brent.Paper2.Residual.PublicationRelativeHull

/-! Focused publication-gap audit. A successful build of this file at
the frozen release revision, followed by an axiom whitelist check, is
required; the presence of these commands in source is not a receipt. -/

#print axioms Brent.Paper2.IntegralLocalCompletion.originalMarkedLocalCompletion
#print axioms Brent.Paper2.FieldLocalCompletion.originalRationalCompletion
#print axioms Brent.Paper2.FieldLocalCompletion.originalSpecialCompletion
#print axioms Brent.Paper2.FieldLocalCompletion.normalizedSpecialCompletion
#print axioms Brent.Paper2.PublicationSmoothness.baseChange_formallySmooth
#print axioms Brent.Paper2.PublicationSmoothness.rational_smoothAt
#print axioms Brent.Paper2.PublicationSmoothness.special_smoothAt
#print axioms Brent.Paper2.PublicationSmoothness.rational_algebraicClosure_smoothAt
#print axioms Brent.Paper2.PublicationSmoothness.special_algebraicClosure_smoothAt
#print axioms Brent.Paper2.Geometry.ActualCoreDimension.completed_upper
#print axioms Brent.Paper2.Geometry.ActualCoreDimension.completed_exact
#print axioms Brent.Paper2.Geometry.ActualCoreDimension.marked_core_exact
#print axioms Brent.Paper2.Geometry.AbsoluteImageDimension.compatible_exact
#print axioms Brent.Paper2.Geometry.AbsoluteImageDimension.actual_transverse_exact
#print axioms Brent.Formal.PublicationHilbert.mixed_mem_iff
#print axioms Brent.Paper2.PublicationHilbert.completion_eval_kernel
#print axioms Brent.Paper2.PublicationHilbert.rational_hilbert_actual
#print axioms Brent.Paper2.PublicationHilbert.special_hilbert_actual
#print axioms Brent.Paper2.PublicationHilbert.integral_hilbert_actual
#print axioms Brent.Paper2.PublicationHilbert.integral_hilbert_actual_card

#print axioms Brent.Paper2.PublicationFiniteJets.rational_sixth_jet
#print axioms Brent.Paper2.PublicationFiniteJets.special_sixth_jet
#print axioms Brent.Paper2.PublicationAssociatedGraded.rationalAssociatedGraded
#print axioms Brent.Paper2.PublicationAssociatedGraded.specialAssociatedGraded
#print axioms Brent.Paper2.PublicationAssociatedGraded.rational_graded
#print axioms Brent.Paper2.PublicationAssociatedGraded.special_graded
#print axioms Brent.Paper2.PublicationIntegralGraded.originalAssociatedGraded
#print axioms Brent.Paper2.PublicationIntegralGraded.original_graded
#print axioms Brent.Paper2.Residual.ActualAnchor.physical_minor_det_2776

#print axioms Brent.Paper2.OddPrimeLocalCompletion.originalCoordinateMarkHom_eq
#print axioms Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_completion
#print axioms Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_special_completion
#print axioms Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_models
#print axioms Brent.Paper2.OddPrimeLocalCompletion.exists_fixed_admissibility_minor
#print axioms Brent.Paper2.OddPrimeLocalCompletion.padic_maximal_eq_mixed

#print axioms Brent.Paper2.Archive.AmbientChart.Publication.incidence_count
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.incidence_pairs_injective
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.incidence_partition
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.incidence_rational
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.source_rank_499
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.projected_normal_rank_1805
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.source_projected_annihilation
#print axioms Brent.Paper2.Archive.AmbientChart.Publication.actual_normal_minor
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.equationIndex
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.original_data_binding
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.marked_denominators
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.marked_common_denominator
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.scaledT_eq
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.target_is_pivot_subtensor
#print axioms Brent.Paper2.Archive.ActualTransport.Publication.F4_all_512

#print axioms Brent.Paper2.Residual.PublicationRelativeHull.solution_kernel
#print axioms Brent.Paper2.Residual.PublicationRelativeHull.originalRelativeEquiv
#print axioms Brent.Paper2.Residual.PublicationRelativeHull.original_relative_dimension
#print axioms Brent.Paper2.Residual.PublicationRelativeHull.original_relative_regular
#print axioms Brent.Paper2.Residual.PublicationRelativeHull.parameter_regular
#print axioms Brent.Paper2.Residual.PublicationRelativeHull.divisor_kernel
#print axioms Brent.Paper2.Residual.PublicationRelativeHull.exact_divisibility
#print axioms Brent.Paper2.Residual.PublicationRelativePivots.physical_pivot
#print axioms Brent.Paper2.Residual.PublicationRelativePivots.vertical_pivot
#print axioms Brent.Paper2.Residual.PublicationRelativePivots.schur_derivative
#print axioms Brent.Paper2.Residual.PublicationRelativePivots.normalized_minor_derivative
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.reference_units
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.reference_mark
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.moving_reference_divided
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.moving_reference_mark
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.alternate_reference_binding
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.spectral_pivots_units
#print axioms Brent.Paper2.Residual.ActualPhysicalClosure.charts_bound
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.chart_data
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.H_mark
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.exact_error_expansion
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.relative_ideal_membership
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.actual_stack_unit
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.group_scales
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.shared_error_zero
#print axioms Brent.Paper2.Residual.PublicationRelativeGroups.full_tensor_closure
#print axioms Brent.Paper2.Spectral.both_riccati_products
#print axioms Brent.Paper2.Spectral.graph_spectral
