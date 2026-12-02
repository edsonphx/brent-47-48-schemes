import Brent.Paper2.Nonlinear.ActualCubic

/-! Root exchange in the actual determinant cubic. Swapping the two
reference roots and the two chart coordinates negates the entire
4-by-4 pencil in each parity block. Its determinant is unchanged.
In particular only one pure-cube cancellation needs to be proved. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicRootExchange
open PhysicalSource CubicBalance ActualCubic
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_swap_pure (A B C : M4 (K:=K)) :
    (coeff (-A) (-C) (-B)).ccc=(coeff A B C).ddd := by
  simp [coeff,rowDet,SmallDet.det4,SmallDet.det3,Matrix.neg_apply,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem chartConstant_swap (b : GraphBase K) (l m : K) :
    chartConstant b m l= -chartConstant b l m := by
  unfold chartConstant
  abel

theorem chart_swap (b : GraphBase K) (l m c d : K) :
    chart b m l d c= -chart b l m c d := by
  unfold chart
  rw [chartConstant_swap]
  simp only [smul_neg]
  abel

theorem block_neg (A : M8 (K:=K)) (g : Fin 2) :
    block (-A) g= -block A g := rfl

theorem chartCoeff_swap_pure (b : GraphBase K) (l m : K) :
    (chartCoeff b m l).ccc=(chartCoeff b l m).ddd := by
  have h (g : Fin 2) :=
    coeff_swap_pure (block (chartConstant b l m) g)
      (block (-PhysicalReference.refU b l) g)
      (block (PhysicalReference.refU b m) g)
  simp only [block_neg,neg_neg] at h
  simp only [chartCoeff,difference,chartConstant_swap,block_neg]
  rw [h 0,h 1]

/-- The opposite pure cubic is eliminated by the same pure-c
identity on the exchanged ordered roots, without any new rank test. -/
theorem chartCoeff_ddd_of_swapped_ccc (b : GraphBase K) (l m : K)
    (h : (chartCoeff b m l).ccc=0) :
    (chartCoeff b l m).ddd=0 :=
  (chartCoeff_swap_pure b l m).symm.trans h

end Brent.Paper2.Nonlinear.Receiving.CubicRootExchange
