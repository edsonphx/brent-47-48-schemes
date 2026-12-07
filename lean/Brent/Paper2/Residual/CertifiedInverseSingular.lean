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
  rw [Matrix.submatrix_zero] at h
  exact h (Matrix.det_zero ⟨0⟩)

/-- The executable fast path changes no mathematical value, including
on singular matrices. -/
theorem certified_eq_adjugate (A : M (K:=K) (n:=n)) :
    certified A=adjInverse A := by
  by_cases h : A.det=0
  · rw [certified_eq_zero_of_det_eq_zero A h]
    simp only [adjInverse,h,inv_zero,zero_smul]
  · exact certified_of_left A (adjInverse A) (adjInverse_left A h)

/-- Scalar extension of the original total inverse requires no
reference-determinant premise. -/
theorem map_certified_total {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (A : M (K:=K) (n:=n)) :
    (certified A).map f=certified (A.map f) := by
  by_cases h : A.det=0
  · have ht : (A.map f).det=0 := by
      rw [← RingHom.mapMatrix_apply,← RingHom.map_det,h,map_zero]
    rw [certified_eq_zero_of_det_eq_zero A h,certified_eq_zero_of_det_eq_zero (A.map f) ht]
    ext i j
    exact map_zero f
  · exact map_certified f A h

end Brent.Paper2.Residual.InverseReplay
