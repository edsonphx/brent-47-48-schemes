import Brent.LinearAlgebra.BorderedMatrix

/-!
# Nonzero bordered determinants over commutative rings

An explicit left inverse makes the determinant of the original block
cancellable. A nonzero Schur scalar therefore suffices even when the
coefficient ring has zero divisors.
-/

namespace Brent.LinearAlgebra.BorderedMatrix

variable {R ι : Type*} [CommRing R]
variable [Fintype ι] [DecidableEq ι]

theorem determinant_ne_zero_of_schur_ne_zero
    (A L : Matrix ι ι R) (b : Matrix ι (Fin 1) R)
    (c : Matrix (Fin 1) ι R) (d : R) (hLA : L * A = 1)
    (hs : d - (c * L * b) 0 0 ≠ 0) :
    (Matrix.fromBlocks A b c (fun _ _ => d)).det ≠ 0 := by
  have hdet : L.det * A.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hLA
  intro hzero
  rw [determinant_of_left_inverse A L b c d hLA] at hzero
  have hscalar := congrArg (fun x : R => L.det * x) hzero
  dsimp only at hscalar
  rw [← mul_assoc, hdet, one_mul, mul_zero] at hscalar
  exact hs hscalar

end Brent.LinearAlgebra.BorderedMatrix
