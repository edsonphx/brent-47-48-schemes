import Brent.Paper2.Nonlinear.ActualGraphOddClosure
import Brent.Paper2.Nonlinear.OddQuarticCoefficientDescent
import Brent.Paper2.Nonlinear.OddPivotJet
import Brent.Paper2.Nonlinear.BoundaryClosureIntegration

/-! Close the actual marked odd commutator from the full physical graph
jet. The pure quadratic pivot correction is identically zero; both
values and both derivatives of K2 therefore vanish at the actual roots.
Its degree-four factorization descends by characteristic-zero field
injectivity to the original ordered source before marked descent. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualMarkedOddClosure
open PhysicalSource PhysicalReference ActualDonorCancellation
open ActualOddRulingDegree ActualAffineInverse ActualOddJetTransport
open FirstJetPath OddJetCoefficients OddJetAxisBinding OddInterior
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open MarkedDescentNaturality
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

/-- The determinant's two pure quadratic coefficients vanish as
entire jets, so no derivative of a pivot correction is discarded. -/
theorem actual_cubic_quadratics :
    (cubicJet b p l m).cc=0 ∧ (cubicJet b p l m).dd=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact OddPivot.cubicJet_quadratics b op.graph.physical
    (GraphAxis.physical_graph_donor o) (ActualRulingRatio.cgDen_ne b op.graph)
    op.r p l m op.gramL op.gramR

/-- Recover both original unreduced quadratic axes, with all eight
rows and columns. Physical parity supplied the complementary entries. -/
theorem actual_quadratic_jets_zero :
    physicalQuadratic b p l m=0 ∧ physicalQuadratic b p m l=0 := by
  have hz : graphCoefficients b p l m=0 := by
    rw [CrossComplement.graph_ratio o]
    exact ActualGraphOddClosure.actual_full_coefficients_zero o
  have hq := actual_cubic_quadratics o
  constructor
  · ext i j
    have h := congrArg (fun C => C (0 : Fin 2) (2 : Fin 7) i j) hz
    change (actualReduced b p l m 0 i j).cc=0 at h
    change (oddCoeffJet b p l m 0 i j).cc-
      ((oddCoeffJet b p l m 0 i j).ccd*pivotInv (cubicJet b p l m))*
        (cubicJet b p l m).cc=0 at h
    rw [hq.1,mul_zero,sub_zero,raw_left_cc] at h
    exact h
  · ext i j
    have h := congrArg (fun C => C (1 : Fin 2) (4 : Fin 7) i j) hz
    change (actualReduced b p l m 1 i j).dd=0 at h
    change (oddCoeffJet b p l m 1 i j).dd-
      ((oddCoeffJet b p l m 1 i j).ccd*pivotInv (cubicJet b p l m))*
        (cubicJet b p l m).dd=0 at h
    rw [hq.2,mul_zero,sub_zero,raw_right_dd] at h
    exact h

/-- The exact normalization identity sends both zero physical axes
to the complete K2 jets. Neither root velocity nor clearing factor
is treated as constant. -/
theorem actual_K2_jets_zero :
    matrixJet (k2Poly b p) l (MovingRulingRootJets.velocity p l m)=0 ∧
    matrixJet (k2Poly b p) m (MovingRulingRootJets.velocity p m l)=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hs := GraphAxis.physical_graph_sum o
  have hp := GraphAxis.physical_graph_prod o
  have hd := GraphAxis.physical_graph_donor o
  have href : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (GraphAxis.physical_graph_receiver o)
      (GraphAxis.physical_graph_omega o)
  have hratio : Ea b+p*Ec b=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  have he := OddGraphPhysicalUnits.graph_eta_den_nonzero o
  have hq := actual_quadratic_jets_zero o
  constructor
  · have h := physical_k2_jet b op.graph p l m op.distinct hs hp hd op.Qunit
      href op.r he hratio op.mobius op.refL op.gramL
    dsimp only at h
    rw [hq.1,mul_zero,smul_zero] at h
    exact h
  · have h := physical_k2_jet b op.graph p m l op.distinct.symm
      (by simpa only [add_comm] using hs) (by simpa only [mul_comm] using hp)
      hd op.Qunit href op.r he hratio op.mobius op.refR op.gramR
    dsimp only at h
    rw [hq.2,mul_zero,smul_zero] at h
    exact h

/-- The actual quartic K2 has double zeros at both distinct graph
roots. The degree bound then gives Q squared times one matrix. -/
theorem actual_graph_factor :
    ∃ C : M8 (K:=L o),∀ x,K2 b p x=qscalar b x^2 • C := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hs := GraphAxis.physical_graph_sum o
  have hp := GraphAxis.physical_graph_prod o
  have hj := actual_K2_jets_zero o
  obtain ⟨h0,hd0⟩ := (MovingQuadraticNumeratorDerivative.moving_k2_zero_iff b p l m op.distinct hs hp
    op.mobius).mp hj.1
  obtain ⟨h1,hd1⟩ := (MovingQuadraticNumeratorDerivative.moving_k2_zero_iff b p m l op.distinct.symm
    (by simpa only [add_comm] using hs) (by simpa only [mul_comm] using hp)
    op.mobius).mp hj.2
  apply quadratic_factor b p l m op.distinct
    (GraphRankPhysical.physical_root_left o) (GraphRankPhysical.physical_root_right o)
    h0 h1
  · intro i j
    rw [MovingQuadraticNumeratorDerivative.k2_derivative_explicit,hd0,Matrix.zero_apply]
  · intro i j
    rw [MovingQuadraticNumeratorDerivative.k2_derivative_explicit,hd1,Matrix.zero_apply]

include o

/-- The factor is reconstructed by its fourth finite difference in
the original source field and descends through the injective graph
extension without a source-coordinate unit premise. -/
theorem actual_generic_factor :
    ∃ C : M8 (K:=RankSource.K),∀ x,
      K2 base (rulingRatio base) x=qscalar base x^2 • C := by
  apply OddQuadraticFieldDescent.factor_descend_by_coefficients (baseFieldMap o) base
    (rulingRatio base)
  rw [ratio_map]
  exact actual_graph_factor o

theorem actual_quadratic_ruling : OddClosure.QuadraticRulingClosure :=
  OddPivot.quadraticClosure_of_factor (actual_generic_factor o)

/-- Every original reduced odd coefficient vanishes over the marked
generic field, with no remaining physical closure premise. -/
theorem actual_odd_zeros : MarkedDescentChart.OddZeros :=
  BoundaryClosureIdentities.oddZeros_of_cross_and_rulings
    (ActualGraphCrossClosure.actual_cross_zeros o)
    CubicObstruction.actual_cubic_ruling_closure (actual_quadratic_ruling o)

/-- The actual final marked odd commutator, descended with the
unchanged receiving reference and the original physical coefficients. -/
theorem actual_odd_commute : Commute MarkedOdd.B MarkedOdd.C :=
  MarkedDescentFinal.descend_commute 2 3
    (MarkedDescentFinal.original_commutes
      (ActualGraphCrossClosure.actual_cross_zeros o) (actual_odd_zeros o)).2

theorem actual_marked_row_zero :
    Residual.RelativeSpectralCoordinates.rowData
      (MarkedCyclicClosure.defect 3) 0=0 := by
  have hz : MarkedCyclicClosure.defect 3=0 :=
    sub_eq_zero.mpr (actual_odd_commute o).eq
  rw [hz]
  rfl

end
end Brent.Paper2.Nonlinear.Receiving.ActualMarkedOddClosure
