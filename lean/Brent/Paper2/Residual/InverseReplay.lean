import Brent.Paper2.Residual.GaussianInverseProgram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

/-! Untrusted Gaussian inverse generator plus a trusted algebraic
checker. No assumption on the generator is used: its product with
the input is checked entrywise. Works for any prime, unlike the
special packed F2/F3 checker. -/
namespace Brent.Paper2.Residual.InverseReplay

theorem det_nonzero {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F)
    (h : inverse M*M=1) : M.det≠0 := by
  intro hz
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hdet
  exact zero_ne_one hdet

end Brent.Paper2.Residual.InverseReplay
