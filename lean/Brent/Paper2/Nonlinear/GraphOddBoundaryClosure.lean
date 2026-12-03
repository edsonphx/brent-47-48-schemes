import Brent.Paper2.Nonlinear.GraphMovingCrossClosure
import Brent.Paper2.Nonlinear.GraphOddDiagonalRows
import Brent.Paper2.Nonlinear.OddBoundaryJetClosure
import Brent.Paper2.Nonlinear.PfaffianReferenceJetTransport

/-! The two full moving cross equations imply scalar proportionality
of the actual odd numerators on the whole finite boundary algebra.
Consequently both full odd commutators and all 64 moving boundary
rows vanish, without an independent boundary compatibility premise. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddBoundaryClosure
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open CrossComplement (graph_ratio)
open BoundaryJet OddBoundaryJet
open CrossPolynomialOperator
open OddInterior OddJetCoefficients
open OddClosure (evalIndex evalIndex_decode)
open GraphRankElimination
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
local notation "b" => physicalBase o
local notation "p" => rulingRatio b
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "c" => actualFirst o
local notation "d" => actualSecond o

def boundaryEval : SingleAxisJet.JP (L o) →+* BJ o :=
  MvPolynomial.eval₂Hom (liftCoeffs o) ![c,d]

@[simp] theorem boundaryEval_C (x : DualNumber (L o)) :
    boundaryEval o (MvPolynomial.C x)=liftCoeffs o x := by
  simp [boundaryEval]

@[simp] theorem boundaryEval_X_left : boundaryEval o (MvPolynomial.X 0)=c := by
  simp [boundaryEval]

@[simp] theorem boundaryEval_X_right : boundaryEval o (MvPolynomial.X 1)=d := by
  simp [boundaryEval]

theorem actual_boundary_cubic :
    boundaryEval o (polyCubic (JetSpectral.movingData b p l m))=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [SingleAxisJet.moving_cubic_polynomial_binding b op.graph.physical
    op.donor op.Qunit op.intertwiner p l m op.distinct
    (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o)
    op.gramL op.gramR]
  have hz := (actual_boundary_equations o).2.2.2
  rw [sourceCubic,← graph_ratio o,MovingOddCubicBinding.cubic_jet_binding] at hz
  simpa only [DerivativeClosure.coefficientPoly,CubicReduction.eval,
    CubicReduction.mapCoeff,map_add,map_mul,map_pow,boundaryEval_C,
    boundaryEval_X_left,boundaryEval_X_right] using hz

theorem actual_boundary_reference (ch : Fin 2) :
    referenceJet o ch=
      if ch=0 then (JetSpectral.movingData b p l m).left
      else (JetSpectral.movingData b p l m).right := by
  rw [referenceJet,← graph_ratio o]
  fin_cases ch
  · exact PfaffianReferenceJetTransport.actual_graph_reference_left o
  · exact PfaffianReferenceJetTransport.actual_graph_reference_right o

theorem actual_boundary_numerator (h : Fin 2) :
    (DerivativeClosure.polynomialOdd b p l m h).map (boundaryEval o)=movingN o h := by
  rw [movingN,← graph_ratio o,
    ← OddJetSlotBinding.moving_affine_binding b p l m (GraphRankLocal.distinct o)]
  ext i j
  simp only [DerivativeClosure.polynomialOdd,ringAffine,jetAffine,
    Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_mul,boundaryEval_C,boundaryEval_X_left,boundaryEval_X_right]

/-- No moving cross premise remains on the true boundary algebra. -/
theorem actual_boundary_cross (h : Fin 2) :
    CommutatorIdentities.cross (actualH o 1) (actualJ o 0) (movingN o h)=0 := by
  have hz := (GraphMovingCrossClosure.actual_mapped_crosses o
    (boundaryEval o) (actual_boundary_cubic o) h).1
  have hf : (boundaryEval o).comp
      (MvPolynomial.C : DualNumber (L o) →+* SingleAxisJet.JP (L o))=liftCoeffs o := by
    ext x
    exact boundaryEval_C o x
  rw [CrossPolynomialOperator.map_map_data,hf,boundaryEval_X_left,
    boundaryEval_X_right,actual_boundary_numerator] at hz
  simpa only [actualH,actualJ,actualCoord,movedH,movedJ,
    actual_boundary_reference,show (1 : Fin 2)≠0 by decide,if_false,if_true,
    show (0 : Fin 2)=0 from rfl] using hz

/-- Both complete odd matrix identities on the moving finite boundary. -/
theorem actual_boundary_odd (ch : Fin 2) : oddAt o c d ch=0 := by
  apply moving_odd_of_one_cross_channel o 0
  intro h
  simpa only [other,if_pos rfl] using actual_boundary_cross o h

theorem actual_boundary_baseline : baselineCommutes o := by
  intro ch
  have hz := GraphDiagonalOdd.actual_archive_baseline_odd o ch
  rw [graph_ratio o] at hz
  exact sub_eq_zero.mp hz

/-- All 64 full moving boundary rows, with the original packed
coefficient vector and boundary normalization. -/
theorem actual_boundary_jet_rows (i : Fin 64) : movingRow o c d i=0 := by
  rw [← evalIndex_decode i,
    movingRow_physical o c d (GraphOddDiagonalRows.actual_cubic_support o).1
      (GraphOddDiagonalRows.actual_cubic_support o).2
      (actual_boundary_baseline o) (actual_boundary_equations o).2.2.2,
    actual_boundary_odd]
  rfl

/-- The boundary rows of the constant odd vector are an exact
constant projection of the proved full moving equations. -/
theorem actual_constant_boundary_rows (i : Fin 64) :
    AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (GraphConstant.oddConstant o) i)=0 := by
  have hz := congrArg (valueHom (A:=BA o)) (actual_boundary_jet_rows o i)
  rw [movingRow,map_sum,map_zero] at hz
  have hrow (j : Fin 448) :
      valueHom (liftCoeffs o (packed o j)*OddJetCoefficient.evalRow c d i j false)=
      GraphBoundaryIdentities.ofGraph o (GraphConstant.oddConstant o j)*
        OddJetCoefficient.evalRow (GraphBoundaryIdentities.graphZ o)
          (GraphBoundaryIdentities.graphSecond o) i j false := by
    have hv := congrFun (GraphConstant.odd_jet_constant_binding o
      (GraphAxis.physical_graph_chart o 0 b.A⁻¹)) j
    have hr := OddJetCoefficient.map_evalRow (valueHom (A:=BA o)) c d i j false
    simp only [map_mul,hr]
    change GraphBoundaryIdentities.ofGraph o (packed o j).fst*
      OddJetCoefficient.evalRow c.fst d.fst i j false=_
    rw [show (packed o j).fst=GraphConstant.oddConstant o j from hv,
      (actual_boundary_equations o).1,(actual_boundary_equations o).2.1]
  rw [GraphBoundaryIdentities.boundary_eval]
  simpa only [hrow] using hz

/-- Only the independent constant-vector zero is needed when taking
these already proved boundary equations to first order. -/
theorem derivative_boundary_rows
    (hconstant : ∀ j,(packed o j).fst=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 :=
  finite_boundary_derivative_rows o c d
    (actual_boundary_equations o).1 (actual_boundary_equations o).2.1
    hconstant (actual_boundary_jet_rows o)

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddBoundaryClosure
