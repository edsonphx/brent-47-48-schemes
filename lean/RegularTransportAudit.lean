import Brent.Paper2.Nonlinear.CommonReferenceSandwich
import Brent.Paper2.Nonlinear.DiagonalDeterminantJet
import Brent.Paper2.Nonlinear.LocalizedPolynomialTransport
import Brent.Paper2.Nonlinear.SpecializedMinorKernel
import Brent.Paper2.Nonlinear.OrderedRootDualAlgebra
import Brent.Paper2.Nonlinear.RegularValueTransport
import Brent.Paper2.Nonlinear.RegularMatrixTransport
import Brent.Paper2.Archive.Ambient.SeriesJets
import Brent.Paper2.Archive.Ambient.Outer
import Brent.Paper2.Archive.Ambient.Embedding

/-! Focused transitive trust audit for the regular-value transport.
This audit does not assert that the physical graph tangent obligations
or the final DPS48 dimension theorem have been discharged. -/

#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_of_lift
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_congr
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_zero
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_one
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_nat
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_int
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_add
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_neg
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_sub
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_mul
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_pow
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_sum
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_mul_eq
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_unit
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.regular_nonzero
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_inv_eq
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_of_lift
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_congr
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_zero
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_one
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_add
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_sub
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_smul
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_mul
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_transpose
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_det
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_det_unit
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_inverse_eq

#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_mul
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_C
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_X
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_C
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_fst
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_snd
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_eq_of_fraction
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_eval_constant

-- Common references, determinant jets, localization and ordered-root motion.
#check @Brent.Paper2.Nonlinear.CommonReferenceSandwich.sandwich_of_common_reference
#print axioms Brent.Paper2.Nonlinear.CommonReferenceSandwich.sandwich_of_common_reference
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet_smul
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet_smul
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet_add
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet_add
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_fst
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_fst
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_cofactor
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_cofactor
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_tangent_sub
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_tangent_sub
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_tangent_proportional
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_tangent_proportional
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_tangent_equal
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.determinant_tangent_equal
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.pencil_tangent_equal
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.pencil_tangent_equal
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.pencil_determinant_equal
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.pencil_determinant_equal

-- Determinant identities over a commutative ring for the graph pencil.
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.det4_fst
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.det4_fst
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.det4_snd
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.det4_snd
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.det4_eq_of_trace_difference
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.det4_eq_of_trace_difference
#check @Brent.Paper2.Nonlinear.DiagonalDeterminantJet.pencil_det4_eq
#print axioms Brent.Paper2.Nonlinear.DiagonalDeterminantJet.pencil_det4_eq

-- Entrywise identity of the canonical matrix jet.
example {R I J : Type*} [CommRing R] (A B : Matrix I J R) :
    Brent.Paper2.Nonlinear.DiagonalDeterminantJet.matrixJet A B =
      (fun i j => (⟨A i j, B i j⟩ : DualNumber R)) := rfl
#check @Brent.Paper2.Nonlinear.LocalizedPolynomialTransport.eval₂_of_generic_eq
#print axioms Brent.Paper2.Nonlinear.LocalizedPolynomialTransport.eval₂_of_generic_eq
#check @Brent.Paper2.Nonlinear.RankSpecialization.kernel_of_specialized_minor
#print axioms Brent.Paper2.Nonlinear.RankSpecialization.kernel_of_specialized_minor
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootJet
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootJet
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.constantJet
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.constantJet
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot_sum
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot_sum
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot_prod
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot_prod
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot_equation
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootDot_equation
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootJet_sum
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootJet_sum
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootJet_prod
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.rootJet_prod
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.scalarJetInv
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.scalarJetInv
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.scalarJetInv_mul
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.scalarJetInv_mul
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.jetFst
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.jetFst
#check @Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.jetFst_apply
#print axioms Brent.Paper2.Nonlinear.OrderedRootDualAlgebra.jetFst_apply

-- Structural sorting preserves the archived polynomial coefficient order.
#check @Brent.Paper2.Archive.StructuralMergeSort.mergeWithFuel_eq
#print axioms Brent.Paper2.Archive.StructuralMergeSort.mergeWithFuel_eq
#check @Brent.Paper2.Archive.StructuralMergeSort.merge_eq
#print axioms Brent.Paper2.Archive.StructuralMergeSort.merge_eq
#check @Brent.Paper2.Archive.StructuralMergeSort.sortWithFuel_eq
#print axioms Brent.Paper2.Archive.StructuralMergeSort.sortWithFuel_eq
#check @Brent.Paper2.Archive.StructuralMergeSort.sort_eq_mergeSort
#print axioms Brent.Paper2.Archive.StructuralMergeSort.sort_eq_mergeSort
#check @Brent.Paper2.Archive.StructuralMergeSort.perm
#print axioms Brent.Paper2.Archive.StructuralMergeSort.perm
#check @Brent.Paper2.Archive.SparseRat.sortTerms_eq_mergeSort
#print axioms Brent.Paper2.Archive.SparseRat.sortTerms_eq_mergeSort

-- Original ambient polynomial, incidence and exterior chart data.
#check @Brent.Paper2.Archive.AmbientChart.denote_c
#print axioms Brent.Paper2.Archive.AmbientChart.denote_c
#check @Brent.Paper2.Archive.AmbientChart.denote_add
#print axioms Brent.Paper2.Archive.AmbientChart.denote_add
#check @Brent.Paper2.Archive.AmbientChart.denote_sub
#print axioms Brent.Paper2.Archive.AmbientChart.denote_sub
#check @Brent.Paper2.Archive.AmbientChart.denote_negP
#print axioms Brent.Paper2.Archive.AmbientChart.denote_negP
#check @Brent.Paper2.Archive.AmbientChart.denote_mulP
#print axioms Brent.Paper2.Archive.AmbientChart.denote_mulP
#check @Brent.Paper2.Archive.AmbientChart.denote_powP
#print axioms Brent.Paper2.Archive.AmbientChart.denote_powP
#check @Brent.Paper2.Archive.AmbientChart.denote_nat
#print axioms Brent.Paper2.Archive.AmbientChart.denote_nat
#check @Brent.Paper2.Archive.AmbientChart.eq_of_check
#print axioms Brent.Paper2.Archive.AmbientChart.eq_of_check
#check @Brent.Paper2.Archive.AmbientChart.incidence_checks
#print axioms Brent.Paper2.Archive.AmbientChart.incidence_checks
#check @Brent.Paper2.Archive.AmbientChart.incidence_identity
#print axioms Brent.Paper2.Archive.AmbientChart.incidence_identity
#check @Brent.Paper2.Archive.AmbientChart.outDen_mark
#print axioms Brent.Paper2.Archive.AmbientChart.outDen_mark
#check @Brent.Paper2.Archive.AmbientChart.label_partition
#print axioms Brent.Paper2.Archive.AmbientChart.label_partition
#check @Brent.Paper2.Archive.AmbientChart.exterior_injective
#print axioms Brent.Paper2.Archive.AmbientChart.exterior_injective
#check @Brent.Paper2.Archive.AmbientChart.core_injective
#print axioms Brent.Paper2.Archive.AmbientChart.core_injective

-- Exact archived embedding pivots and their denominator identities.
#check @Brent.Paper2.Archive.AmbientChart.pivot_injective
#print axioms Brent.Paper2.Archive.AmbientChart.pivot_injective
#check @Brent.Paper2.Archive.AmbientChart.embDen_mark
#print axioms Brent.Paper2.Archive.AmbientChart.embDen_mark
#check @Brent.Paper2.Archive.AmbientChart.pivot_checks
#print axioms Brent.Paper2.Archive.AmbientChart.pivot_checks
#check @Brent.Paper2.Archive.AmbientChart.pivot_identity
#print axioms Brent.Paper2.Archive.AmbientChart.pivot_identity
