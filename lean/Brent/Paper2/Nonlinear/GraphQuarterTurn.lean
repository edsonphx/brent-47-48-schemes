import Brent.Paper2.Nonlinear.GraphGaugeCore
import Mathlib.Tactic.FinCases

/-! The original quarter-turn matrix and its exact inverse. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem J_square (b : GraphBase K) :
    (gauge b).J*(gauge b).J=(-b.A) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gauge,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,
      Fin.sum_univ_two,smul_eq_mul]

def Jinv (b : GraphBase K) : M2 (K:=K) := !![0,1;-b.A⁻¹,0]

theorem J_right (b : GraphBase K) (ha : b.A≠0) :
    (gauge b).J*Jinv b=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jinv,gauge,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,ha]

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
