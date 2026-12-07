import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.SkewDet
import Mathlib.Tactic.LinearCombination

/-! The original Pfaffian and mixed scalar forms on a four-by-four matrix. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def entries (M : M4 (K:=K)) : Fin 6 → K :=
  ![M 0 1,M 0 2,M 0 3,M 1 2,M 1 3,M 2 3]

def pf (M : M4 (K:=K)) : K := SkewProduct.pf (entries M)
def mixed (M N : M4 (K:=K)) : K :=
  M 0 1*N 2 3+N 0 1*M 2 3-M 0 2*N 1 3-N 0 2*M 1 3+
    M 0 3*N 1 2+N 0 3*M 1 2

theorem skew_of_transpose (M : M4 (K:=K)) (h : M.transpose= -M) :
    M=SkewProduct.skew (entries M) := by
  ext i j
  have he := congrArg (fun X : M4 (K := K) => X j i) h
  fin_cases i <;> fin_cases j <;>
    simp [entries,SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply] at he ⊢ <;>
    first | rfl | linear_combination he | linear_combination he / 2

end Brent.Paper2.Nonlinear.SourceAlternating
