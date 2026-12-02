import Brent.LinearAlgebra.MatrixRowOperations

/-! Matrix identities for the exact swap, normalization, and simultaneous row
subtractions used by Gaussian elimination. These definitions describe row
operations; the array program is bound to them in a separate refinement. -/
namespace Brent.LinearAlgebra.GaussianPivot

variable {F : Type*} [Field F]
variable {n : Nat} {ι κ : Type*}

/-- Swap rows `k` and `r`, and divide the new pivot row by `p`. -/
def prepare (p : F) (k r : Fin n) (A : Matrix (Fin n) ι F) :
    Matrix (Fin n) ι F :=
  fun i j => if i = k then p⁻¹ * A r j else if i = r then A k j else A i j

/-- Subtract the indicated multiple of one frozen row from every row. -/
def subtractRows (k : Fin n) (c : Fin n → F) (A : Matrix (Fin n) ι F) :
    Matrix (Fin n) ι F := fun i j => A i j - c i * A k j

/-- The pivot row is excluded from the simultaneous elimination. -/
def columnCoefficients (k : Fin n) (A : Matrix (Fin n) (Fin n) F) : Fin n → F :=
  fun i => if i = k then 0 else A i k

theorem prepare_mul [Fintype ι] (p : F) (k r : Fin n)
    (A : Matrix (Fin n) ι F) (B : Matrix ι κ F) :
    prepare p k r A * B = prepare p k r (A * B) := by
  funext i j
  by_cases hik : i = k
  · simp [prepare, Matrix.mul_apply, hik, Finset.mul_sum, mul_assoc]
  · by_cases hir : i = r
    · subst i
      simp [prepare, Matrix.mul_apply, hik]
    · simp [prepare, Matrix.mul_apply, hik, hir]

theorem subtractRows_mul [Fintype ι] (k : Fin n) (c : Fin n → F)
    (A : Matrix (Fin n) ι F) (B : Matrix ι κ F) :
    subtractRows k c A * B = subtractRows k c (A * B) :=
  MatrixRowOperations.row_subtractions_mul A B c k

theorem prepare_eq_updateRow (p : F) (k r : Fin n)
    (A : Matrix (Fin n) ι F) :
    prepare p k r A =
      (A.submatrix (Equiv.swap k r) id).updateRow k (p⁻¹ • A r) := by
  funext i j
  by_cases hik : i = k
  · simp [prepare, Matrix.updateRow_apply, hik]
  · by_cases hir : i = r
    · simp [prepare, Matrix.updateRow_apply, Matrix.submatrix_apply, hik, hir]
    · simp [prepare, Matrix.updateRow_apply, Matrix.submatrix_apply,
        Equiv.swap_apply_of_ne_of_ne hik hir, hik, hir]

theorem det_prepare_ne_zero (p : F) (k r : Fin n)
    (A : Matrix (Fin n) (Fin n) F) (hp : p ≠ 0) (hA : A.det ≠ 0) :
    (prepare p k r A).det ≠ 0 := by
  let S := A.submatrix (Equiv.swap k r) id
  have hrow : S k = A r := by
    funext j
    simp [S, Matrix.submatrix_apply]
  have hback : S.submatrix (Equiv.swap k r) id = A := by
    funext i j
    simp [S, Matrix.submatrix_apply]
  have hS : S.det ≠ 0 := by
    intro hz
    have h := Matrix.det_permute (Equiv.swap k r) S
    rw [hback, hz, mul_zero] at h
    exact hA h
  rw [prepare_eq_updateRow]
  change (S.updateRow k (p⁻¹ • A r)).det ≠ 0
  rw [Matrix.det_updateRow_smul, ← hrow, Matrix.updateRow_eq_self]
  exact mul_ne_zero (inv_ne_zero hp) hS

theorem det_subtractRows (k : Fin n) (c : Fin n → F)
    (A : Matrix (Fin n) (Fin n) F) (hk : c k = 0) :
    (subtractRows k c A).det = A.det :=
  MatrixRowOperations.det_row_subtractions A c k hk

theorem prepare_preserves_prefix (k r : Fin n)
    (A : Matrix (Fin n) (Fin n) F) (hkr : k.val ≤ r.val)
    (hprefix : ∀ i j : Fin n, j.val < k.val →
      A i j = (1 : Matrix (Fin n) (Fin n) F) i j) :
    ∀ i j : Fin n, j.val < k.val →
      prepare (A r k) k r A i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
  intro i j hj
  have hjk : j ≠ k := fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h)
  have hjr : j ≠ r := by
    intro h
    have hrk : r.val < k.val := by simpa only [h] using hj
    exact (Nat.not_lt_of_ge hkr) hrk
  by_cases hik : i = k
  · subst i
    rw [prepare, if_pos rfl, hprefix r j hj]
    simp [Matrix.one_apply, Ne.symm hjr, Ne.symm hjk]
  · by_cases hir : i = r
    · subst i
      rw [prepare, if_neg hik, if_pos rfl, hprefix k j hj]
      simp [Matrix.one_apply, Ne.symm hjr, Ne.symm hjk]
    · simpa only [prepare, if_neg hik, if_neg hir] using hprefix i j hj

theorem prepare_pivot (k r : Fin n) (A : Matrix (Fin n) (Fin n) F)
    (hp : A r k ≠ 0) : prepare (A r k) k r A k k = 1 := by
  simp [prepare, hp]

/-- Clearing a normalized pivot column extends the identity prefix by one. -/
theorem subtractRows_extends_prefix (k : Fin n)
    (A : Matrix (Fin n) (Fin n) F) (hp : A k k = 1)
    (hprefix : ∀ i j : Fin n, j.val < k.val →
      A i j = (1 : Matrix (Fin n) (Fin n) F) i j) :
    ∀ i j : Fin n, j.val < k.val + 1 →
      subtractRows k (columnCoefficients k A) A i j =
        (1 : Matrix (Fin n) (Fin n) F) i j := by
  intro i j hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
  · have hkj : k ≠ j := fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h).symm
    have hzero : A k j = 0 := by
      rw [hprefix k j hj]
      simp [Matrix.one_apply, hkj]
    simpa only [subtractRows, hzero, mul_zero, sub_zero] using hprefix i j hj
  · have hjk : j = k := Fin.ext hj
    subst j
    by_cases hik : i = k
    · subst i
      simp [subtractRows, columnCoefficients, hp, Matrix.one_apply]
    · simp [subtractRows, columnCoefficients, hik, hp, Matrix.one_apply]

end Brent.LinearAlgebra.GaussianPivot
