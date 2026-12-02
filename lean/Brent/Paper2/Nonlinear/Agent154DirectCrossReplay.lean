import Brent.Paper2.Nonlinear.Agent140DirectCross
import Brent.Paper2.Nonlinear.Agent146FourEntryClosure

/-! Exact coefficient-level parity of the first physical raw cross.
The two diagonal blocks vanish in the polynomial ring itself, before
the determinant cubic is imposed. This removes their polynomial
division obligations with explicit zero quotients. The off-diagonal
entries are not asserted to vanish. -/
namespace Brent.Paper2.Nonlinear.Agent154DirectCrossReplay
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput block4 pencil)
open ActualReceiverAffine (N cubic)
open ActualReceiverRemainder (M PM)
open ActualReceiverBlockCertificate (blockAdj blockNumerator)
open Agent130MarkedRows (P4 pencilBlock)
open CubicBalance (even even_add even_sub even_mul even_smul
  donor_even receiver_even even_Q)
noncomputable section

private theorem even_A0 :
    even (ReceiverAffine.A movingBase actualInput.u actualInput.a 0) := by
  have hS : even (ReceiverAffine.evenS movingBase actualInput.u actualInput.a) :=
    Agent130MarkedRows.left_even
  have hQ := even_Q movingBase RelativeActualPair.donor_det_nonzero
  simp only [ReceiverAffine.A, if_pos rfl]
  exact even_add (even_mul hS (receiver_even _ 0 (by decide)))
    (even_mul hQ (even_add (even_smul _ (donor_even _ 0 (by decide)))
      (even_smul _ (donor_even _ 1 (by decide)))))

private theorem even_C0 :
    even (ReceiverAffine.C movingBase actualInput.u actualInput.a 0) := by
  simp only [ReceiverAffine.C, if_pos rfl]
  exact even_mul (even_Q movingBase RelativeActualPair.donor_det_nonzero)
    (even_smul _ (donor_even _ 1 (by decide)))

/-- Even slice zero has no off-diagonal polynomial coefficients. -/
theorem even_pencil_zero (g h : Fin 2) (hne : g ≠ h) :
    pencilBlock (N 0) g h = 0 := by
  ext i j
  have ha := congrFun (congrFun
    (CubicBalance.off_zero _ even_A0 g h hne) i) j
  have hc := congrFun (congrFun
    (CubicBalance.off_zero _ even_C0 g h hne) i) j
  change Polynomial.C (CubicBalance.blockAt
      (ReceiverAffine.A movingBase actualInput.u actualInput.a 0) g h i j) +
    Polynomial.C (CubicBalance.blockAt
      (ReceiverAffine.C movingBase actualInput.u actualInput.a 0) g h i j) *
      Polynomial.X = 0
  change CubicBalance.blockAt
    (ReceiverAffine.A movingBase actualInput.u actualInput.a 0) g h i j = 0 at ha
  change CubicBalance.blockAt
    (ReceiverAffine.C movingBase actualInput.u actualInput.a 0) g h i j = 0 at hc
  rw [ha, hc, map_zero, zero_mul, zero_add]

private theorem block_mul (U V : PM) (g h : Fin 2) :
    pencilBlock (U*V) g h =
      pencilBlock U g 0*pencilBlock V 0 h +
      pencilBlock U g 1*pencilBlock V 1 h := by
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [pencilBlock, Matrix.mul_apply, Matrix.add_apply,
      Fin.sum_univ_succ, Fin.ofNat] <;> ring

private theorem cofactor_off (U : PM) (g h : Fin 2) (hne : g ≠ h) :
    pencilBlock (blockAdj U) g h = 0 := by
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [pencilBlock, blockAdj, Fin.ofNat] at hne ⊢

private theorem cofactor_diag (U : PM) (g : Fin 2) :
    pencilBlock (blockAdj U) g g = (block4 U g).adjugate := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

private theorem odd_pencil_zero (g : Fin 2) :
    pencilBlock (N 2) g g = 0 :=
  Agent146FourEntryClosure.odd_pencil_diag_exact 0 g

/-- The first raw cross has identically zero diagonal blocks,
without evaluating at the selected root or using compatibility. -/
theorem raw_diagonal_zero (g : Fin 2) :
    pencilBlock (blockNumerator 2 0) g g = 0 := by
  change pencilBlock (N 2 * blockAdj (N 1) * N 0) g g -
    pencilBlock (N 0 * blockAdj (N 1) * N 2) g g = 0
  fin_cases g
  · rw [block_mul (N 2 * blockAdj (N 1)) (N 0) 0 0,
      block_mul (N 0 * blockAdj (N 1)) (N 2) 0 0,
      block_mul (N 2) (blockAdj (N 1)) 0 0,
      block_mul (N 0) (blockAdj (N 1)) 0 1]
    simp only [odd_pencil_zero, even_pencil_zero 1 0 (by decide),
      even_pencil_zero 0 1 (by decide), cofactor_off _ 1 0 (by decide),
      cofactor_off _ 0 1 (by decide), zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  · rw [block_mul (N 2 * blockAdj (N 1)) (N 0) 1 1,
      block_mul (N 0 * blockAdj (N 1)) (N 2) 1 1,
      block_mul (N 2) (blockAdj (N 1)) 1 1,
      block_mul (N 0) (blockAdj (N 1)) 1 0]
    simp only [odd_pencil_zero, even_pencil_zero 0 1 (by decide),
      even_pencil_zero 1 0 (by decide), cofactor_off _ 0 1 (by decide),
      cofactor_off _ 1 0 (by decide), zero_mul, mul_zero, zero_add, add_zero, sub_zero]

/-- Explicit zero quotient for each of the 32 same-grade scalar
entries of the original degree-five raw polynomial. -/
theorem raw_diagonal_division (g : Fin 2) (i j : Fin 4) :
    cubic ∣ pencilBlock (blockNumerator 2 0) g g i j := by
  refine ⟨0, ?_⟩
  rw [raw_diagonal_zero, mul_zero] <;> rfl

/-- Explicit four-dimensional block products for the surviving
upper cross. No eight-dimensional cofactor is needed. -/
theorem raw_upper_exact :
    pencilBlock (blockNumerator 2 0) 0 1 =
      pencilBlock (N 2) 0 1 * (block4 (N 1) 1).adjugate *
        pencilBlock (N 0) 1 1 -
      pencilBlock (N 0) 0 0 * (block4 (N 1) 0).adjugate *
        pencilBlock (N 2) 0 1 := by
  change pencilBlock (N 2 * blockAdj (N 1) * N 0) 0 1 -
    pencilBlock (N 0 * blockAdj (N 1) * N 2) 0 1 = _
  rw [block_mul (N 2 * blockAdj (N 1)) (N 0) 0 1,
    block_mul (N 0 * blockAdj (N 1)) (N 2) 0 1,
    block_mul (N 2) (blockAdj (N 1)) 0 1,
    block_mul (N 0) (blockAdj (N 1)) 0 0]
  simp only [odd_pencil_zero, even_pencil_zero 0 1 (by decide),
    cofactor_off _ 1 0 (by decide), cofactor_diag, zero_mul,
    mul_zero, zero_add, add_zero]

theorem raw_lower_exact :
    pencilBlock (blockNumerator 2 0) 1 0 =
      pencilBlock (N 2) 1 0 * (block4 (N 1) 0).adjugate *
        pencilBlock (N 0) 0 0 -
      pencilBlock (N 0) 1 1 * (block4 (N 1) 1).adjugate *
        pencilBlock (N 2) 1 0 := by
  change pencilBlock (N 2 * blockAdj (N 1) * N 0) 1 0 -
    pencilBlock (N 0 * blockAdj (N 1) * N 2) 1 0 = _
  rw [block_mul (N 2 * blockAdj (N 1)) (N 0) 1 0,
    block_mul (N 0 * blockAdj (N 1)) (N 2) 1 0,
    block_mul (N 2) (blockAdj (N 1)) 1 0,
    block_mul (N 0) (blockAdj (N 1)) 1 1]
  simp only [odd_pencil_zero, even_pencil_zero 1 0 (by decide),
    cofactor_off _ 0 1 (by decide), cofactor_diag, zero_mul,
    mul_zero, zero_add, add_zero]

end
end Brent.Paper2.Nonlinear.Agent154DirectCrossReplay
