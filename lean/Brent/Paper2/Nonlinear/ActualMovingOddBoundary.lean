import Brent.Paper2.Nonlinear.MovingGraphCrossClosure
import Brent.Paper2.Nonlinear.MovingDiagonalOdd
import Brent.Paper2.Nonlinear.OddBoundaryJetClosure
import Brent.Paper2.Nonlinear.GraphConstantBinding

/-! The actual finite boundary supplies both odd commutators over its
whole quadratic algebra. The constant projection is the original
physical boundary closure, and the full jet supplies its tangent rows. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualMovingOddBoundary
open PhysicalSource FirstJetPath CrossBoundary
open OddJetCoefficients OddInterior MovingGraphCrossClosure
open PfaffianReferenceJetTransport
open RankGraph GraphRankLocal (L) GraphRankPhysical (physicalBase)
open GraphBoundaryIdentities BoundaryJet OddBoundaryJet
open CrossPolynomialOperator (H J other)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem actual_moving_cross (ch h : Fin 2) :
    CommutatorIdentities.cross (actualH o (other ch)) (actualJ o ch)
      (movingN o h)=0 := by
  have hz := (actual_boundary_equations o).2.2.2
  change CubicReduction.eval (CubicReduction.mapCoeff (liftCoeffs o)
    (cubicJet b p l m)) (actualFirst o) (actualSecond o)=0 at hz
  rw [← CrossComplement.graph_ratio o] at hz
  have hc := actual_cross_on_cubic o (liftCoeffs o) (actualFirst o)
    (actualSecond o) hz h
  fin_cases ch
  · simpa only [actualH,actualJ,movedH,movedJ,referenceJet,actualCoord,
      movingN,other,Fin.isValue,if_pos rfl,show (1 : Fin 2)≠0 by decide,
      if_false,← CrossComplement.graph_ratio o] using hc.1
  · simpa only [actualH,actualJ,movedH,movedJ,referenceJet,actualCoord,
      movingN,other,Fin.isValue,if_pos rfl,show (1 : Fin 2)≠0 by decide,
      if_false,← CrossComplement.graph_ratio o] using hc.2

theorem actual_moving_odd (ch : Fin 2) :
    oddAt o (actualFirst o) (actualSecond o) ch=0 :=
  moving_odd_of_one_cross_channel o 0 (actual_moving_cross o 0) ch

theorem jetAffine_value {A : Type*} [CommRing A] (f : L o →+* A)
    (B : Fin 3 → Jet8 (L o)) (c d : DualNumber A) :
    (jetAffine (BoundaryJet.dualMap f) B c d).map BoundaryJet.valueHom=
      ActualCrossQuotient.liftAffine f (fun k => (B k).map jetFst) c.fst d.fst := by
  have he (k : Fin 3) : ((B k).map (BoundaryJet.dualMap f)).map BoundaryJet.valueHom=
      ((B k).map jetFst).map f := by
    ext i j
    rfl
  simp only [jetAffine,ActualCrossQuotient.liftAffine,Matrix.map_add,
    Matrix.map_smul,he]
  rfl

/-- The finite boundary closes in characteristic zero before taking
any derivative or applying the 448-column rank certificate. -/
theorem actual_boundary_closure : GraphConstant.GraphBoundaryClosure o := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  intro ch
  have hn (h : Fin 2) (k : Fin 3) :
      (physicalOddAffine b p l m h k).map jetFst=
        ActualNumerators.oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m h k :=
    OddDerivative.odd_affine_value b p l m 0 b.A⁻¹ op.distinct op.Qunit h k
  have hj (k : Fin 3) :
      (inverseAffineJet b p l m ch k).map jetFst=FinalRemainder.inverseSlots b l m ch k :=
    OddDerivative.inverse_slots_value b op.graph.physical p l m
      (GraphAxis.physical_graph_donor o) (ActualRulingRatio.cgDen_ne b op.graph)
      op.r op.refL op.refR op.gramL op.gramR ch k
  have hz := congrArg (fun M : Matrix (Fin 8) (Fin 8) (BJ o) =>
    M.map BoundaryJet.valueHom) (actual_moving_odd o ch)
  simp only [oddAt,CommutatorIdentities.odd,Matrix.map_sub,Matrix.map_mul] at hz
  rw [jetAffine_value,jetAffine_value,jetAffine_value,
    (actual_boundary_equations o).1,(actual_boundary_equations o).2.1] at hz
  simp only [hn,hj] at hz
  exact hz

theorem actual_cubic_pure :
    (sourceCubic o).ccc=0 ∧ (sourceCubic o).ddd=0 := by
  unfold sourceCubic
  rw [← CrossComplement.graph_ratio o,cubicJet_moving]
  exact DerivativeDescent.graph_moving_cubic_pure_zero o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹)

theorem actual_baseline : baselineCommutes o := by
  unfold baselineCommutes
  intro ch
  rw [← CrossComplement.graph_ratio o]
  exact MovingDiagonalOdd.actual_baseline o ch

theorem derivative_rows
    (hconstant : ∀ t,(graphPacked b p l m t).fst=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (GraphRankElimination.boundaryQuadratic o)
      (GraphRankElimination.boundaryNumerator o (GraphRankElimination.oddDerivative o) i)=0 :=
  boundary_rows_of_one_cross_channel o 0 (actual_moving_cross o 0)
    (actual_cubic_pure o).1 (actual_cubic_pure o).2 (actual_baseline o) hconstant

end
end Brent.Paper2.Nonlinear.Receiving.ActualMovingOddBoundary
