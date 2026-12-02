import Brent.Paper2.Residual.DerivativeWordFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Separate the four source weights from the common residual factors.
This lets every omitted source coordinate reuse the same small matrix
products while preserving the original derivative equations. -/
namespace Brent.Paper2.Residual.DerivativeWordFactors
set_option Elab.async false
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def weightedLeftFactor (X Z Q T P B : Matrix I I R)
    (w0 w1 w2 w3 : R) : Fin 4 → Matrix I I R :=
  ![w1 • Q+w2 • T+w3 • P-w0 • B,
    w1 • 1-w2 • X-w0 • P,
    w3 • X-w1 • Z-w0 • T,
    w2 • Z-w3 • 1-w0 • Q]

theorem leftFactor_weights (a b c X Z : Matrix I I R) (w0 w1 w2 w3 : R) :
    leftFactor a b c X Z (w1 • 1-w0 • a) (w2 • 1-w0 • b) (w3 • 1-w0 • c) =
      weightedLeftFactor X Z (Z*b-c) (X*c-Z*a) (a-X*b)
        ((Z*b-c)*a+(X*c-Z*a)*b+(a-X*b)*c) w0 w1 w2 w3 := by
  funext h
  fin_cases h <;>
    simp [leftFactor, weightedLeftFactor, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub] <;>
    abel

end Brent.Paper2.Residual.DerivativeWordFactors
