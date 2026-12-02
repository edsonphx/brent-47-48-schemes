import Brent.Paper2.Residual.GaussianInverseCorrectness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The original Gaussian inverse getter equals any independently certified
left inverse. This equality follows only after total correctness of the
original ordered elimination program. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]

theorem inverse_eq_of_left_inverse {n : Nat}
    (M B : Matrix (Fin n) (Fin n) F) (hBM : B * M = 1) :
    InverseReplay.inverse M = B :=
  Matrix.left_inv_eq_left_inv (inverse_mul_of_left_inverse M B hBM) hBM

end Brent.Paper2.Residual.GaussianEliminationStages
