import Brent.Paper2.Residual.CertifiedInverse

/-! Singularity detection for the original total certified inverse.
A nonzero minor of a product using that inverse already forces the
original input matrix to be nonsingular. -/
namespace Brent.Paper2.Residual.InverseReplay

variable {K : Type*} [Field K] [DecidableEq K] {n m : Nat}

/-- On a singular matrix the checked fast path cannot succeed, and
the original adjugate fallback is exactly zero. -/
theorem certified_eq_zero_of_det_eq_zero
    (A : Matrix (Fin n) (Fin n) K) (h : A.det = 0) :
    certified A = 0 := by
  dsimp only [certified]
  split
  · rename_i hp
    have he : cachedInverse A * A = 1 := Matrix.ext hp
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at hd
    exact (zero_ne_one hd).elim
  · simp [adjInverse, h]

/-- An invertible nonempty minor of a product with the actual checked
inverse forces its input determinant to be nonzero. No inverse unit
assumption is needed. -/
theorem det_nonzero_of_submatrix_mul_certified
    (A B : Matrix (Fin n) (Fin n) K)
    (rows cols : Fin (m + 1) → Fin n)
    (h : ((A * certified B).submatrix rows cols).det ≠ 0) :
    B.det ≠ 0 := by
  intro hz
  rw [certified_eq_zero_of_det_eq_zero B hz, mul_zero] at h
  exact h (by simp)

end Brent.Paper2.Residual.InverseReplay
