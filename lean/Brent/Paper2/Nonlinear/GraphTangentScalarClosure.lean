import Brent.Paper2.Nonlinear.TangentPackedBoundary
import Brent.Paper2.Nonlinear.TangentSourceNaturality
import Brent.Paper2.Nonlinear.MarkedDonorCyclicBasis
import Brent.Paper2.Nonlinear.ActualOddGraphConstant
import Brent.Paper2.Nonlinear.CubicObstructionFinal

/-! Original marked odd closure from the graph constant vector.
The companion contraction makes the remaining tangent expression
linear in the opposite root. Its two reference channels determine
the two source coefficients, which descend through the original
injective graph-field map. No odd derivative or quartic factor
hypothesis occurs in this route. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphTangentScalarClosure

open PhysicalSource CubicBalance ActualCrossReduction ActualDonorDivision
open TangentSourceResiduals
open RankGraph GraphRankLocal (L) GraphRankPhysical (physicalBase)
open MarkedDescentNaturality DonorCyclicBasis
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _

theorem graph_cyclic_unit (o : Fin 2) :
    IsUnit (referenceCyclic (physicalBase o)) := by
  have h := CyclicAlternatingForms.matrix_unit_map (baseFieldMap o)
    (referenceCyclic RankSource.base) MarkedDonorCyclicBasis.generic_cyclic_unit
  rw [referenceCyclic_map] at h
  exact h

/-- Both source coefficients vanish on the original graph component
using its already established constant odd vector. -/
theorem graph_residuals_zero (o : Fin 2) :
    constantResidual (physicalBase o)=0 ∧ linearResidual (physicalBase o)=0 := by
  let b := physicalBase o
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have href : (Lrow b 1).det≠0 := by
    rw [Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (GraphAxis.physical_graph_receiver o)
      (GraphAxis.physical_graph_omega o)
  have hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0)
      (referenceSeed b.physical)) := graph_cyclic_unit o
  have hz : FinalRemainder.packed b (FirstJetPath.diagonalInput b)
      (graphRoot o) (graphOther o)=0 :=
    ActualGraphOddClosure.actual_constant_vector_zero o
  exact TangentPackedBoundary.residuals_zero_of_packed op
    (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
    href (OddGraphPhysicalUnits.graph_eta_den_nonzero o)
    (GraphPivot.graph_ccd_nonzero o) (referenceSeed b.physical) hv hz

/-- The two coefficients are source expressions, so zero descends
without specializing an independent generic root. -/
theorem generic_residuals_zero (o : Fin 2) :
    constantResidual RankSource.base=0 ∧ linearResidual RankSource.base=0 := by
  have h := graph_residuals_zero o
  exact TangentSourceNaturality.residuals_descend (baseFieldMap o) RankSource.base
    h.1 h.2

theorem actual_cleared_tangent_zero (o : Fin 2) :
    TangentPolynomialCertificate.clearedCertificate
      OddRankSource.base OddRankSource.firstRoot OddRankSource.secondRoot 0 0=0 := by
  let b := OddRankSource.base
  let l := OddRankSource.firstRoot
  let m := OddRankSource.secondRoot
  let op := OrderedCoverPhysicalUnits.actual_openChart 0 0
  have hp : rulingRatio b*ruling b (gauge b) 0=ruling b (gauge b) 1 :=
    div_mul_cancel₀ _ op.p0
  have hs : l+m= -cg b.physical-
      (OrderedCoverPhysicalUnits.orderedInput 0 0).u*ruling b (gauge b) 1 := op.sum
  have ht : l*m=(OrderedCoverPhysicalUnits.orderedInput 0 0).u*
      ruling b (gauge b) 0-b.A := op.prod
  have hroot : l+m+rulingRatio b*l*m= -cg b.physical-b.A*rulingRatio b := by
    linear_combination hs+(rulingRatio b)*ht+
      (OrderedCoverPhysicalUnits.orderedInput 0 0).u*hp
  have hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0)
      (referenceSeed b.physical)) := MarkedDonorCyclicBasis.generic_cyclic_unit
  have hz := generic_residuals_zero o
  exact TangentSourceResiduals.cleared_zero_of_residuals b op.graph l m
    (OrderedCoverPhysicalUnits.donor_reference 0)
    OddGraphPhysicalUnits.genericLrow_nonzero op.r
    OddGraphPhysicalUnits.generic_eta_den_nonzero op.shiftL op.shiftR
    (referenceSeed b.physical) hv hroot hz.1 hz.2

/-- The original scalar tangent vanishes in the marked generic source
with its original ordered companion unchanged. -/
theorem actual_tangent_zero (o : Fin 2) :
    TangentIdentity.certificate OddRankSource.base
      OddRankSource.firstRoot OddRankSource.secondRoot 0 0=0 :=
  (Brent.Paper2.Nonlinear.TangentPolynomialCertificate.marked_zero_iff).mp
    (actual_cleared_tangent_zero o)

theorem actual_odd_zeros (o : Fin 2) : MarkedDescentChart.OddZeros :=
  Brent.Paper2.Nonlinear.TangentIdentity.marked_odd_of_certificate
    (ActualGraphCrossClosure.actual_cross_zeros o)
    CubicObstruction.actual_cubic_ruling_closure (actual_tangent_zero o)

theorem actual_odd_commute (o : Fin 2) : Commute MarkedOdd.B MarkedOdd.C :=
  MarkedDescentFinal.descend_commute 2 3
    (MarkedDescentFinal.original_commutes
      (ActualGraphCrossClosure.actual_cross_zeros o) (actual_odd_zeros o)).2

end
end Brent.Paper2.Nonlinear.Receiving.GraphTangentScalarClosure
