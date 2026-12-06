import Brent.Paper2.Nonlinear.GraphOddDerivativeClosure
import Brent.Paper2.Nonlinear.OddPivotJet

/-! The complete odd jet forces the original pole-cleared quartic
numerator to have both selected graph roots as double roots.  The
pure quadratic determinant correction is cancelled as a full jet,
before recovering the unreduced physical coefficient. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddDoubleRoots
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualAffineInverse FirstJetPath OddJetClearing OddJetCoefficients
open OddJetAxisBinding OddInterior
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open CrossComplement (graph_ratio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem actual_cubic_quadratics :
    (cubicJet b p l m).cc=0 ∧ (cubicJet b p l m).dd=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact OddPivot.cubicJet_quadratics b op.graph.physical
    (GraphAxis.physical_graph_donor o)
    (ActualRulingRatio.cgDen_ne b op.graph) op.r p l m op.gramL op.gramR

/-- Both unreduced quadratic commutator coefficients vanish in the
dual-number ring, including all off-block entries. -/
theorem actual_physical_quadratics :
    physicalQuadratic b p l m=0 ∧ physicalQuadratic b p m l=0 := by
  have hc : graphCoefficients b p l m=0 := by
    rw [graph_ratio o]
    exact GraphOddDerivativeClosure.actual_graph_coefficients o
  obtain ⟨hql,hqr⟩ := actual_cubic_quadratics o
  constructor
  · ext i j
    have hz := congrArg (fun C => C 0 2 i j) hc
    change (actualReduced b p l m 0 i j).cc=0 at hz
    change (oddCoeffJet b p l m 0 i j).cc-
      ((oddCoeffJet b p l m 0 i j).ccd*pivotInv (cubicJet b p l m))*
        (cubicJet b p l m).cc=0 at hz
    simpa only [hql,mul_zero,sub_zero,raw_left_cc] using hz
  · ext i j
    have hz := congrArg (fun C => C 1 4 i j) hc
    change (actualReduced b p l m 1 i j).dd=0 at hz
    change (oddCoeffJet b p l m 1 i j).dd-
      ((oddCoeffJet b p l m 1 i j).ccd*pivotInv (cubicJet b p l m))*
        (cubicJet b p l m).dd=0 at hz
    simpa only [hqr,mul_zero,sub_zero,raw_right_dd] using hz

/-- The original quartic numerator has zero full jet at both roots. -/
theorem actual_quartic_jets :
    matrixJet (k2Poly b p) l (MovingRulingRootJets.velocity p l m)=0 ∧
      matrixJet (k2Poly b p) m (MovingRulingRootJets.velocity p m l)=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hs := GraphAxis.physical_graph_sum o
  have hp := GraphAxis.physical_graph_prod o
  have href : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (GraphAxis.physical_graph_receiver o)
      (GraphAxis.physical_graph_omega o)
  have hratio : Ea b+p*Ec b=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  have hleft := physical_k2_jet b op.graph p l m op.distinct hs hp
    (GraphAxis.physical_graph_donor o) op.Qunit href op.r
    (OddGraphPhysicalUnits.graph_eta_den_nonzero o) hratio op.mobius op.refL op.gramL
  have hright := physical_k2_jet b op.graph p m l op.distinct.symm
    (by simpa only [add_comm] using hs) (by simpa only [mul_comm] using hp)
    (GraphAxis.physical_graph_donor o) op.Qunit href op.r
    (OddGraphPhysicalUnits.graph_eta_den_nonzero o) hratio op.mobius op.refR op.gramR
  obtain ⟨hl,hm⟩ := actual_physical_quadratics o
  constructor
  · simpa only [hl,mul_zero,smul_zero] using hleft
  · simpa only [hm,mul_zero,smul_zero] using hright

theorem actual_quartic_values_and_derivatives :
    K2 b p l=0 ∧ K2 b p m=0 ∧
      (∀ i j,(k2Poly b p i j).derivative.eval l=0) ∧
      (∀ i j,(k2Poly b p i j).derivative.eval m=0) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hs := GraphAxis.physical_graph_sum o
  have hp := GraphAxis.physical_graph_prod o
  obtain ⟨hjl,hjm⟩ := actual_quartic_jets o
  obtain ⟨hl,hdl⟩ := (MovingQuadraticNumeratorDerivative.moving_k2_zero_iff b p l m op.distinct
    hs hp op.mobius).mp hjl
  obtain ⟨hm,hdm⟩ := (MovingQuadraticNumeratorDerivative.moving_k2_zero_iff b p m l op.distinct.symm
    (by simpa only [add_comm] using hs) (by simpa only [mul_comm] using hp)
    op.mobius).mp hjm
  refine ⟨hl,hm,?_,?_⟩
  · intro i j
    rw [MovingQuadraticNumeratorDerivative.k2_derivative_explicit,hdl,Matrix.zero_apply]
  · intro i j
    rw [MovingQuadraticNumeratorDerivative.k2_derivative_explicit,hdm,Matrix.zero_apply]

/-- Exact characteristic-zero factorization of the actual graph
quartic; the selected roots are those of the original ordered cover. -/
theorem actual_quadratic_factor :
    ∃ C : M8 (K:=L o),∀ x,K2 b p x=qscalar b x^2 • C := by
  obtain ⟨hl,hm,hdl,hdm⟩ := actual_quartic_values_and_derivatives o
  exact quadratic_factor b p l m (GraphRankLocal.distinct o)
    (GraphRankPhysical.physical_root_left o)
    (GraphRankPhysical.physical_root_right o) hl hm hdl hdm

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddDoubleRoots
