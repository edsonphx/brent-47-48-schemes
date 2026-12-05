import Brent.Paper2.Geometry.PublicationExactDimensions
import Brent.Paper2.FieldLocalCompletion
import Brent.Paper2.PublicationSmoothness
import Brent.Paper2.PublicationHilbert
import Brent.Paper2.PublicationFiniteJets
import Brent.Paper2.PublicationAssociatedGraded
import Brent.Paper2.PublicationIntegralGraded
import Brent.Paper2.Residual.PublicationPhysicalDeterminant
import Brent.Paper2.OddPrimeLocalCompletion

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
