import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Determinant certificates that need no inverse computation in the kernel.
A supplied left inverse proves a nonzero determinant, and one bordered solve
plus a nonzero Schur scalar extends this to the bordered matrix. -/
namespace Brent.Paper2.Residual.MatrixCertificate

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- A supplied left inverse certifies a nonzero determinant. -/
theorem det_ne_zero_of_left_inverse (A L : Matrix m m K) (h : L * A = 1) :
    A.det ≠ 0 := by
  intro hz
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- A solution for the added column reduces the bordered determinant to one scalar. -/
theorem bordered_det_ne_zero
    (A : Matrix m m K) (b x : Matrix m (Fin 1) K)
    (c : Matrix (Fin 1) m K) (d : Matrix (Fin 1) (Fin 1) K)
    (hA : A.det ≠ 0) (hx : A * x = b) (hs : (d - c * x) 0 0 ≠ 0) :
    (Matrix.fromBlocks A b c d).det ≠ 0 := by
  let E : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) K := Matrix.fromBlocks 1 (-x) 0 1
  have he : Matrix.fromBlocks A b c d * E = Matrix.fromBlocks A 0 c (d - c * x) := by
    simp [E, Matrix.fromBlocks_multiply, Matrix.mul_neg, hx, sub_eq_add_neg, add_comm]
  have hdet : (Matrix.fromBlocks A b c d * E).det ≠ 0 := by
    rw [he, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    exact mul_ne_zero hA hs
  intro hzero
  exact hdet (by rw [Matrix.det_mul, hzero, zero_mul])

/-- The bordered certificate also applies to the original `Fin (n + 1)` indexing. -/
theorem fin_border_det_ne_zero {n : Nat} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Matrix (Fin n) (Fin 1) K)
    (htop : B.submatrix Fin.castSucc Fin.castSucc = A)
    (hA : A.det ≠ 0)
    (hx : A * x = B.submatrix Fin.castSucc (fun _ : Fin 1 => Fin.last n))
    (hs : B (Fin.last n) (Fin.last n) -
      (B.submatrix (fun _ : Fin 1 => Fin.last n) Fin.castSucc * x) 0 0 ≠ 0) :
    B.det ≠ 0 := by
  let b : Matrix (Fin n) (Fin 1) K := B.submatrix Fin.castSucc (fun _ => Fin.last n)
  let c : Matrix (Fin 1) (Fin n) K := B.submatrix (fun _ => Fin.last n) Fin.castSucc
  let d : Matrix (Fin 1) (Fin 1) K := fun _ _ => B (Fin.last n) (Fin.last n)
  have hblock : B.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A b c d := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrFun (congrFun htop i) j
      | inr j =>
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
    | inr i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      cases j with
      | inl j => rfl
      | inr j =>
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
  have h := bordered_det_ne_zero A b x c d hA hx hs
  rw [← hblock, Matrix.det_submatrix_equiv_self] at h
  exact h

end Brent.Paper2.Residual.MatrixCertificate
