import Brent.Paper2.Nonlinear.PairingOpen

/-! Exact diagonal cancellations for the physical alternating pairing.
The zero diagonal of the alternating quadratic product is canceled before
the source rational functions are expanded. No source unit is required. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxHeartbeats 0

theorem alternating_diagonal_expression (b : Base K) (A : M4 (K := K))
    (e f : Fin 4 → K) (i : Fin 4) :
    ((A-diag e).transpose*omega b*(A-diag f)) i i =
      (f i-e i)*(omega b*A) i i := by
  fin_cases i <;>
    simp [diag,omega,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.sub_apply,Fin.sum_univ_succ] <;> ring

theorem omega_H0_diagonal (b : Base K) (i : Fin 4) :
    (omega b*H b 0) i i=0 := by
  fin_cases i <;>
    simp [H,Hpoly,H0,omega,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem omega_H1_diagonal (b : Base K) (i : Fin 4) :
    (omega b*H b 1) i i=0 := by
  fin_cases i <;>
    simp [H,Hpoly,H1,omega,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

/-- All four diagonal entries of the first physical source pairing
vanish on each side separately, before any denominator cancellation. -/
theorem pairing0_diagonal (b : Base K) (i : Fin 4) :
    lhs b 0 i i=rhs b 0 i i := by
  have h0 : ((H b 0-diag (E b 0)).transpose*omega b*
      (H b 0-diag (Eprime b 0))) i i=0 := by
    rw [alternating_diagonal_expression,omega_H0_diagonal,mul_zero]
  have h1 : ((H b 1-diag (E b 1)).transpose*omega b*
      (H b 1-diag (Eprime b 1))) i i=0 := by
    rw [alternating_diagonal_expression,omega_H1_diagonal,mul_zero]
  change ((H b 0-diag (E b 0)).transpose*omega b*
    ((-b.A⁻¹) • (H b 0-diag (Eprime b 0)))) i i =
    ((H b 1-diag (E b 1)).transpose*omega b*
      ((1 : K) • (H b 1-diag (Eprime b 1)))) i i
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply,h0,h1]
  simp

end Brent.Paper2.Nonlinear.PhysicalSource
