import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Row operations preserve right multiplication, with the original scalar
factor order. Simultaneous subtraction preserves the determinant when the
pivot row itself is unchanged. -/
namespace Brent.LinearAlgebra.MatrixRowOperations

open scoped Matrix

variable {R m n p : Type*}

section Ring
variable [Ring R] [Fintype n]

theorem row_subtractions_mul (A : Matrix m n R) (B : Matrix n p R)
    (c : m → R) (k : m) :
    Matrix.of (fun i j => A i j - c i * A k j) * B =
      Matrix.of (fun i j => (A * B) i j - c i * (A * B) k j) := by
  funext i
  change (A i - c i • A k) ᵥ* B = A i ᵥ* B - c i • (A k ᵥ* B)
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul]

theorem row_scaling_mul [DecidableEq m]
    (A : Matrix m n R) (B : Matrix n p R) (k : m) (s : R) :
    A.updateRow k (s • A k) * B =
      (A * B).updateRow k (s • (A * B) k) := by
  rw [Matrix.updateRow_mul, Matrix.smul_vecMul]
  rfl

end Ring

section CommRing
variable [CommRing R] [Fintype m] [DecidableEq m]

theorem det_row_subtractions (M : Matrix m m R) (c : m → R) (k : m)
    (hk : c k = 0) :
    (Matrix.of (fun i j => M i j - c i * M k j)).det = M.det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => -c i) k
  · simp [hk]
  · intro i j
    simp only [Matrix.of_apply, sub_eq_add_neg, neg_mul]

end CommRing
end Brent.LinearAlgebra.MatrixRowOperations
