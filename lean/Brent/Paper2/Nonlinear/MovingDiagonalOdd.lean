import Brent.Paper2.Nonlinear.NormalizedOddJetMatrices
import Brent.Paper2.Nonlinear.MovingDiagonalCross
import Brent.Paper2.Nonlinear.PfaffianReferenceJetTransport
import Brent.Paper2.Nonlinear.MovingOddBaseline

/-! Actual odd commutation on the moving physical diagonal. Both
normalization changes are exact identities in the dual-number ring;
the original constant affine term is removed with its derivative. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingDiagonalOdd
open PhysicalSource FirstJetPath CrossBoundary GraphClosure DiagonalClosure
open PhysicalCrossJetRecovery NormalizedCrossJetMatrices MovingDiagonalCross
open PfaffianReferenceJetTransport OddJetCoefficients
open JetSpectral RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem actual_vertex_odd_commute (h k : Fin 2) :
    Commute (vertexOdd b h*actualReferenceInverse o)
      (vertexOdd b k*actualReferenceInverse o) := by
  fin_cases h <;> fin_cases k
  · rfl
  · exact NormalizedOddJetMatrices.actual_normalized_odd o
  · exact (NormalizedOddJetMatrices.actual_normalized_odd o).symm
  · rfl

theorem actual_physical_odd_commute (h k : Fin 2) :
    Commute (physicalOddReceivingJet b h*actualReferenceInverse o)
      (physicalOddReceivingJet b k*actualReferenceInverse o) := by
  rw [physical_odd_recover _ (GraphAxis.physical_graph_open o),
    physical_odd_recover _ (GraphAxis.physical_graph_open o),pairMix_right,pairMix_right]
  exact pairMix_commute _ _ _ _ (actual_vertex_odd_commute o) h k

/-- The common odd scalar is retained; its inverse is unnecessary. -/
theorem actual_pencil_sandwich (x : DualNumber (L o)) (J : Jet8 (L o))
    (q e : DualNumber (L o))
    (hu : ((physicalPencil o x).map jetFst).det≠0)
    (hj : physicalPencil o x*J=q • (1 : Jet8 (L o))) :
    CommutatorIdentities.odd (e • physicalOddReceivingJet b 0)
      (e • physicalOddReceivingJet b 1) J=0 := by
  let P := vertexEven b 1
  let U := actualReferenceInverse o
  let H := physicalPencil o x
  let I := matrixInverse H
  have hi : I*H=1 := matrixInverse_left H hu
  have hv : (P*I)*(H*U)=1 := by
    calc
      _ = P*(I*H)*U := by simp only [mul_assoc]
      _ = 1 := by rw [hi,mul_one]; exact actual_inverse_right o
  have hc (h : Fin 2) :
      Commute (H*U) ((e • physicalOddReceivingJet b h)*U) := by
    rw [Matrix.smul_mul]
    show (H*U)*(e • (physicalOddReceivingJet b h*U))=
      (e • (physicalOddReceivingJet b h*U))*(H*U)
    simp only [Matrix.mul_smul,Matrix.smul_mul,(actual_pencil_cross o x h).eq]
  have hab : Commute ((e • physicalOddReceivingJet b 0)*U)
      ((e • physicalOddReceivingJet b 1)*U) := by
    show _*_= _*_
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      (actual_physical_odd_commute o 0 1).eq]
  exact sub_eq_zero.mpr (RegularReferenceSandwich.sandwich_of_common_reference
    P U H (P*I) J (e • physicalOddReceivingJet b 0)
    (e • physicalOddReceivingJet b 1) q
    (actual_inverse_left o) hv hj (hc 0) (hc 1) hab)

theorem actual_left_odd :
    CommutatorIdentities.odd
      (ringAffine (movingOddAffine b p l m 0)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingOddAffine b p l m 1)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingInverseAffine b p l m false)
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
    rw [← MovingDiagonalCross.actual_left_pencil]
    simpa [J,CrossPolynomialOperator.J,movingRef,ringAffine,movingInverseAffine] using hp
  rw [diagonal_odd_numerator_physical b op.graph l m op.distinct
      (GraphAxis.physical_graph_prod o) 0,
    diagonal_odd_numerator_physical b op.graph l m op.distinct
      (GraphAxis.physical_graph_prod o) 1]
  exact actual_pencil_sandwich o (rootJet p l m) J q
    (epsQO b (slope b p)) (actual_pencil_units o).1 hprod

theorem actual_right_odd :
    CommutatorIdentities.odd
      (ringAffine (movingOddAffine b p l m 0)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingOddAffine b p l m 1)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (movingInverseAffine b p m l true)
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
    rw [← MovingDiagonalCross.actual_right_pencil]
    simpa [J,CrossPolynomialOperator.J,movingRef,ringAffine,movingInverseAffine] using hp
  rw [diagonal_odd_numerator_physical b op.graph l m op.distinct
      (GraphAxis.physical_graph_prod o) 0,
    diagonal_odd_numerator_physical b op.graph l m op.distinct
      (GraphAxis.physical_graph_prod o) 1]
  exact actual_pencil_sandwich o (rootJet p m l) J q
    (epsQO b (slope b p)) (actual_pencil_units o).2 hprod

theorem actual_packed_odd (ch : Fin 2) :
    CommutatorIdentities.odd
      (ringAffine (physicalOddAffine b p l m 0)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (physicalOddAffine b p l m 1)
        (diagonalChartJet b l m) (diagonalChartJet b m l))
      (ringAffine (inverseAffineJet b p l m ch)
        (diagonalChartJet b l m) (diagonalChartJet b m l))=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [← OddJetSlotBinding.moving_affine_binding b p l m op.distinct 0,
    ← OddJetSlotBinding.moving_affine_binding b p l m op.distinct 1,
    actual_inverse_affine]
  fin_cases ch
  · exact actual_left_odd o
  · exact actual_right_odd o

theorem actual_baseline (ch : Fin 2) :
    physicalOddAffine b p l m 0 0*inverseAffineJet b p l m ch 0*
        physicalOddAffine b p l m 1 0=
      physicalOddAffine b p l m 1 0*inverseAffineJet b p l m ch 0*
        physicalOddAffine b p l m 0 0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [actual_inverse_affine]
  fin_cases ch
  · exact MovingOddBaseline.constant_products b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      l (rootDot p l m) op.refL 2 3
  · exact MovingOddBaseline.constant_products b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      m (rootDot p m l) op.refR 2 3

/-- Every original raw odd coefficient vanishes on the actual
moving diagonal, including its first derivative. -/
theorem actual_raw_diagonal_zero (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (oddCoeffJet b p l m ch i j)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=0 := by
  have he := comm_expand (physicalOddAffine b p l m 0)
    (inverseAffineJet b p l m ch) (physicalOddAffine b p l m 1)
    (diagonalChartJet b l m) (diagonalChartJet b m l) i j
  have hb := sub_eq_zero.mpr (actual_baseline o ch)
  rw [hb,Matrix.zero_apply,zero_add] at he
  have hz := congrArg (fun M : Jet8 (L o) => M i j) (actual_packed_odd o ch)
  exact he.symm.trans hz

theorem actual_reduced_diagonal_zero (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (actualReduced b p l m ch i j)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=0 := by
  unfold actualReduced reduceJet
  rw [← CubicReduction.on_cubic _ _ _ _ _
    (by rw [cubicJet_moving]; exact GraphEvenPencilBalance.actual_diagonal_cubic_zero o)]
  exact actual_raw_diagonal_zero o ch i j

end
end Brent.Paper2.Nonlinear.Receiving.MovingDiagonalOdd
