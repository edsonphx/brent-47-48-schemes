import Brent.Paper2.Nonlinear.PairingOpen

/-! Expand only the diagonal graph correction in an alternating
source product.  The pure matrix product remains a single term for
the independently certified sparse source factorization. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxHeartbeats 0

theorem shifted_alternating_entry (b : Base K) (M N : M4 (K:=K))
    (e f : Fin 4 → K) (i j : Fin 4) :
    ((M-diag e).transpose*omega b*(N-diag f)) i j=
      (M.transpose*omega b*N) i j+(omega b*M) j i*f j-
        e i*(omega b*N) i j+e i*omega b i j*f j := by
  fin_cases i <;> fin_cases j <;>
    simp [diag,omega,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,
      Fin.sum_univ_succ] <;> ring

end Brent.Paper2.Nonlinear.PhysicalSource
