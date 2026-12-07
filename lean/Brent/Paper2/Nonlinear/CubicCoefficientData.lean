import Mathlib.Algebra.Ring.Defs

/-! The original nine coefficients of the receiving determinant cubic. -/
namespace Brent.Paper2.Nonlinear.CubicReduction

structure Coeff (R : Type*) where
  c : R
  d : R
  cc : R
  cd : R
  dd : R
  ccc : R
  ccd : R
  cdd : R
  ddd : R

end Brent.Paper2.Nonlinear.CubicReduction
