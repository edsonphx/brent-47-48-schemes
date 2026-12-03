import Brent.Paper2.Nonlinear.PhysicalCrossJetRecovery
import Brent.Paper2.Nonlinear.RegularReferenceSandwich
import Brent.Paper2.Nonlinear.GraphConstantCross

/-! Actual raw cross vanishing at the moving physical diagonal. The
common physical normalizer is changed to each original affine reference
by explicit inverse identities in the dual ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingDiagonalCross
open PhysicalSource FirstJetPath CrossBoundary GraphClosure DiagonalClosure
open PhysicalCrossJetRecovery NormalizedCrossJetMatrices
open JetSpectral
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section

section Inverse
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def matrixInverse (A : Jet8 K) : Jet8 K :=
  MovingRootInverseJets.inverseJet (A.map jetFst) (fun i j => (A i j).snd)

theorem matrixInverse_left (A : Jet8 K) (ha : (A.map jetFst).det≠0) :
    matrixInverse A*A=1 := by
  have hA : A=dj (A.map jetFst) (fun i j => (A i j).snd) := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext <;> rfl
  calc
    _ = MovingRootInverseJets.inverseJet (A.map jetFst) (fun i j => (A i j).snd)*
        dj (A.map jetFst) (fun i j => (A i j).snd) :=
      congrArg (fun M => matrixInverse A*M) hA
    _ = 1 := by rw [JetSpectral.inverseJet_left _ _ ha,JetSpectral.dj_one]

end Inverse

local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

/-- The affine scalar is retained and need not be inverted. -/
theorem actual_pencil_sandwich (x y : DualNumber (L o)) (J : Jet8 (L o))
    (q e : DualNumber (L o)) (h : Fin 2)
    (hu : ((physicalPencil o x).map jetFst).det≠0)
    (hj : physicalPencil o x*J=q • (1 : Jet8 (L o))) :
    CommutatorIdentities.cross (physicalPencil o y) J
      (e • physicalOddReceivingJet b h)=0 := by
  let P := vertexEven b 1
  let U := actualReferenceInverse o
  let H := physicalPencil o x
  let I := matrixInverse H
  have hi : I*H=1 := matrixInverse_left H hu
  have hv : (P*I)*(H*U)=1 := by
    calc
      _ = P*(I*H)*U := by simp only [mul_assoc]
      _ = 1 := by rw [hi,mul_one]; exact actual_inverse_right o
  have hc (z : DualNumber (L o)) :
      Commute (physicalPencil o z*U) ((e • physicalOddReceivingJet b h)*U) := by
    rw [Matrix.smul_mul]
    show (physicalPencil o z*U)*(e • (physicalOddReceivingJet b h*U))=
      (e • (physicalOddReceivingJet b h*U))*(physicalPencil o z*U)
    simp only [Matrix.mul_smul,Matrix.smul_mul,(actual_pencil_cross o z h).eq]
  have hz := RegularReferenceSandwich.sandwich_of_common_reference
    P U H (P*I) J (physicalPencil o y) (e • physicalOddReceivingJet b h) q
    (actual_inverse_left o) hv hj (actual_pencils_commute o x y) (hc x) (hc y)
  exact sub_eq_zero.mpr hz

theorem actual_left_pencil :
    CrossPolynomialOperator.H (movingRef b l (rootDot p l m))
      (diagonalChartJet b l m)=physicalPencil o (rootJet p l m) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact diagonal_even_pencil b op.graph.physical l m op.distinct
    (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o)
    (GraphAxis.physical_graph_donor o) op.Qunit op.p0 op.gramL

theorem actual_right_pencil :
    CrossPolynomialOperator.H (movingRef b m (rootDot p m l))
      (diagonalChartJet b m l)=physicalPencil o (rootJet p m l) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact diagonal_even_pencil b op.graph.physical m l op.distinct.symm
    (by simpa only [add_comm] using GraphAxis.physical_graph_sum o)
    (by simpa only [mul_comm] using GraphAxis.physical_graph_prod o)
    (GraphAxis.physical_graph_donor o) op.Qunit op.p0 op.gramR

theorem actual_pencil_units :
    ((physicalPencil o (rootJet p l m)).map jetFst).det≠0 ∧
      ((physicalPencil o (rootJet p m l)).map jetFst).det≠0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hL : (physicalPencil o (rootJet p l m)).map jetFst=GraphZeros.pencil b l := by
    rw [← actual_left_pencil]
    change (movingR b l (rootDot p l m)+
      diagonalChartJet b l m • movingU b l (rootDot p l m)).map jetFst=_
    simp only [Matrix.map_add,Matrix.map_smul,movingR_fst,movingU_fst,
      jetFst_apply,diagonalChartJet_fst]
    simpa only [GraphZeros.coord,div_eq_mul_inv,mul_comm] using
      GraphZeros.diagonal_chart_even op
  have hM : (physicalPencil o (rootJet p m l)).map jetFst=GraphZeros.pencil b m := by
    rw [← actual_right_pencil]
    change (movingR b m (rootDot p m l)+
      diagonalChartJet b m l • movingU b m (rootDot p m l)).map jetFst=_
    simp only [Matrix.map_add,Matrix.map_smul,movingR_fst,movingU_fst,
      jetFst_apply,diagonalChartJet_fst]
    simpa only [GraphZeros.coord,div_eq_mul_inv,mul_comm] using
      GraphZeros.diagonal_chart_even op.swapped
  rw [hL,hM]
  exact GraphConstant.graph_pencils_nonzero o op

theorem actual_left_cross (h : Fin 2) :
    CommutatorIdentities.cross
      (ringAffine (movingEvenAffine b p m l true)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingInverseAffine b p l m false)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingOddAffine b p l m h)
        (diagonalChartJet b l m) (diagonalChartJet b m l))=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  let c := diagonalChartJet b l m
  let d := diagonalChartJet b m l
  let J := ringAffine (movingInverseAffine b p l m false) c d
  let q := CrossPolynomialOperator.q (movingRef b l (rootDot p l m)) c
  have hp := (moving_inverse_pair b op.graph.physical l (rootDot p l m) c
    (GraphAxis.physical_graph_donor o) (ActualRulingRatio.cgDen_ne b op.graph)
    op.r op.refL op.gramL).1
  have hprod : physicalPencil o (rootJet p l m)*J=q • (1 : Jet8 (L o)) := by
    rw [← actual_left_pencil]
    simpa [J,CrossPolynomialOperator.J,movingRef,ringAffine,movingInverseAffine] using hp
  have hz := actual_pencil_sandwich o (rootJet p l m) (rootJet p m l) J q
    (epsQO b (slope b p)) h (actual_pencil_units o).1 hprod
  rw [diagonal_even_affine_right b op.graph.physical l m op.distinct
      (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o)
      (GraphAxis.physical_graph_donor o) op.Qunit op.p0 op.gramR,
    diagonal_odd_numerator_physical b op.graph l m op.distinct
      (GraphAxis.physical_graph_prod o) h]
  exact hz

theorem actual_right_cross (h : Fin 2) :
    CommutatorIdentities.cross
      (ringAffine (movingEvenAffine b p l m false)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingInverseAffine b p m l true)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingOddAffine b p l m h)
        (diagonalChartJet b l m) (diagonalChartJet b m l))=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  let c := diagonalChartJet b l m
  let d := diagonalChartJet b m l
  let J := ringAffine (movingInverseAffine b p m l true) c d
  let q := CrossPolynomialOperator.q (movingRef b m (rootDot p m l)) d
  have hp := (moving_inverse_pair b op.graph.physical m (rootDot p m l) d
    (GraphAxis.physical_graph_donor o) (ActualRulingRatio.cgDen_ne b op.graph)
    op.r op.refR op.gramR).1
  have hprod : physicalPencil o (rootJet p m l)*J=q • (1 : Jet8 (L o)) := by
    rw [← actual_right_pencil]
    simpa [J,CrossPolynomialOperator.J,movingRef,ringAffine,movingInverseAffine] using hp
  have hz := actual_pencil_sandwich o (rootJet p m l) (rootJet p l m) J q
    (epsQO b (slope b p)) h (actual_pencil_units o).2 hprod
  rw [diagonal_even_affine_left b op.graph.physical l m op.distinct
      (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o)
      (GraphAxis.physical_graph_donor o) op.Qunit op.p0 op.gramL,
    diagonal_odd_numerator_physical b op.graph l m op.distinct
      (GraphAxis.physical_graph_prod o) h]
  exact hz

/-- The original raw numerator vanishes as a dual number in either
ordered chart. This includes its derivative and its constant term. -/
theorem actual_raw_diagonal_zero (h s : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (movingRaw b p l m h s i j)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  fin_cases s
  · rw [← CrossDerivative.raw_left_eval b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      p l m op.refL h _ _ i j,actual_left_cross]
    rfl
  · rw [← CrossDerivative.raw_right_eval b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      p l m op.refR h _ _ i j,actual_right_cross]
    rfl

end
end Brent.Paper2.Nonlinear.Receiving.MovingDiagonalCross
