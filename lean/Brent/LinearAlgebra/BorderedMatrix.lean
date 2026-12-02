import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bordered determinants from a left inverse

An explicit left inverse yields the determinant formula for a scalar border.
Simultaneous reindexing preserves that formula, and finite row and column
supports reduce the scalar pairing to the relevant matrix entries.
-/

namespace Brent.LinearAlgebra.BorderedMatrix

open scoped BigOperators

variable {R ι κ : Type*} [CommRing R]
variable [Fintype ι] [DecidableEq ι]

theorem determinant_of_left_inverse
    (A L : Matrix ι ι R) (b : Matrix ι (Fin 1) R)
    (c : Matrix (Fin 1) ι R) (d : R) (hLA : L * A = 1) :
    (Matrix.fromBlocks A b c (fun _ _ => d)).det =
      A.det * (d - (c * L * b) 0 0) := by
  letI : Invertible A := invertibleOfLeftInverse A L hLA
  have hInv : ⅟A = L := invOf_eq_left_inv hLA
  rw [Matrix.det_fromBlocks₁₁, hInv, Matrix.det_fin_one]
  rfl

theorem determinant_reindex_of_left_inverse
    [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ R) (e : ι ⊕ Fin 1 ≃ κ)
    (A L : Matrix ι ι R) (b : Matrix ι (Fin 1) R)
    (c : Matrix (Fin 1) ι R) (d : R) (hLA : L * A = 1)
    (hM : M.submatrix e e = Matrix.fromBlocks A b c (fun _ _ => d)) :
    M.det = A.det * (d - (c * L * b) 0 0) := by
  calc
    M.det = (M.submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e M).symm
    _ = (Matrix.fromBlocks A b c (fun _ _ => d)).det := congrArg Matrix.det hM
    _ = A.det * (d - (c * L * b) 0 0) :=
      determinant_of_left_inverse A L b c d hLA

theorem pairing_eq_sum_of_support
    (L : Matrix ι ι R) (b : Matrix ι (Fin 1) R)
    (c : Matrix (Fin 1) ι R) (s t : Finset ι)
    (hc : ∀ i, i ∉ s → c 0 i = 0)
    (hb : ∀ j, j ∉ t → b j 0 = 0) :
    (c * L * b) 0 0 =
      ∑ i ∈ s, ∑ j ∈ t, c 0 i * L i j * b j 0 := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  calc
    (∑ i, c 0 i * ∑ j, L i j * b j 0) =
        ∑ i ∈ s, c 0 i * ∑ j, L i j * b j 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      rw [hc i hi, zero_mul]
    _ = ∑ i ∈ s, ∑ j ∈ t, c 0 i * L i j * b j 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      calc
        (∑ j, c 0 i * (L i j * b j 0)) =
            ∑ j ∈ t, c 0 i * (L i j * b j 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ t)
          intro j _ hj
          rw [hb j hj, mul_zero, mul_zero]
        _ = ∑ j ∈ t, c 0 i * L i j * b j 0 := by
          apply Finset.sum_congr rfl
          intro j _
          exact (mul_assoc _ _ _).symm

theorem determinant_ne_zero_of_left_inverse [IsDomain R]
    (A L : Matrix ι ι R) (b : Matrix ι (Fin 1) R)
    (c : Matrix (Fin 1) ι R) (d : R) (hLA : L * A = 1)
    (hs : d - (c * L * b) 0 0 ≠ 0) :
    (Matrix.fromBlocks A b c (fun _ _ => d)).det ≠ 0 := by
  have hA : A.det ≠ 0 := by
    intro hz
    have hdet := congrArg Matrix.det hLA
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  rw [determinant_of_left_inverse A L b c d hLA]
  exact mul_ne_zero hA hs

end Brent.LinearAlgebra.BorderedMatrix
