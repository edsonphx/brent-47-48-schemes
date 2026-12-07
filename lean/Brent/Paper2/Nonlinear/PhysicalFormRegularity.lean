import Brent.Paper2.Nonlinear.PhysicalSource
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-! Regularity consequences of the original physical alternating form.
These follow from its sparse rows before any source or receiving
normalization, and do not impose additional chart hypotheses. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource

variable {K : Type*} [Field K]

/-- The second row of the original alternating form vanishes at `r = 0`.
A regular form therefore already excludes that source divisor. -/
theorem r_nonzero_of_omega (b : Base K) (h : (Om b).det ≠ 0) : b.r ≠ 0 := by
  intro hr
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 8)
  intro j
  fin_cases j <;> simp [Om,graded,omega,hr,Fin.ofNat]

end Brent.Paper2.Nonlinear.PhysicalSource
