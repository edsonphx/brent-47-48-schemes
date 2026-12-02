import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A nonzero determinant supplies the next pivot after completed identity
columns. This is independent of a concrete elimination program or dimension. -/
namespace Brent.LinearAlgebra.IdentityPrefixPivot

open scoped BigOperators

variable {R : Type*} [CommRing R] {n : Nat}

theorem exists_nonzero_of_identity_prefix
    (M : Matrix (Fin n) (Fin n) R) (k : Fin n)
    (hdet : M.det ≠ 0)
    (hprefix : ∀ i j : Fin n, j.val < k.val →
      M i j = (1 : Matrix (Fin n) (Fin n) R) i j) :
    ∃ r : Fin n, k.val ≤ r.val ∧ M r k ≠ 0 := by
  classical
  by_contra hnone
  have hzero (i : Fin n) (hi : k.val ≤ i.val) : M i k = 0 := by
    by_contra hne
    exact hnone ⟨i, hi, hne⟩
  let c : Fin n → R := fun j => if j.val < k.val then M j k else 0
  have hsum (i : Fin n) : (∑ j : Fin n, c j * M i j) = M i k := by
    calc
      (∑ j : Fin n, c j * M i j) = c i * M i i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          by_cases hj : j.val < k.val
          · rw [hprefix i j hj]
            simp [Matrix.one_apply, Ne.symm hji]
          · rw [show c j = 0 from if_neg hj, zero_mul]
        · simp
      _ = M i k := by
        by_cases hi : i.val < k.val
        · rw [show c i = M i k from if_pos hi, hprefix i i hi]
          simp
        · have hz := hzero i (Nat.le_of_not_gt hi)
          rw [show c i = 0 from if_neg hi, zero_mul, hz]
  have hcol : (fun i => ∑ j : Fin n, c j * M i j) = (fun i => M i k) :=
    funext hsum
  have hupdate : M.updateCol k (fun i => ∑ j : Fin n, c j * M i j) = M := by
    rw [hcol, Matrix.updateCol_eq_self]
  have hd := Matrix.det_updateCol_sum M k c
  simp only [smul_eq_mul] at hd
  rw [hupdate] at hd
  exact hdet (by simpa [c] using hd)

end Brent.LinearAlgebra.IdentityPrefixPivot
