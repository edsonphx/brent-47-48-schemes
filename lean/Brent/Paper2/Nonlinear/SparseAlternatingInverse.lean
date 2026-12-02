import Brent.Paper2.Nonlinear.PfaffianAdjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An explicit inverse for a diagonal congruence of a four-dimensional
alternating matrix. Only six scalar entries and the diagonal weights occur.
The denominator is the Pfaffian, not the determinant. -/
namespace Brent.Paper2.Nonlinear.SparseAlternatingInverse

open SkewProduct
variable {K : Type*} [Field K]
local notation "M" => Matrix (Fin 4) (Fin 4) K

def diagonalInverse (d : Fin 4 → K) : M :=
  Matrix.diagonal (fun i => (d i)⁻¹)

theorem diagonal_left (d : Fin 4 → K) (hd : ∀ i, d i ≠ 0) :
    diagonalInverse d * Matrix.diagonal d = 1 := by
  rw [diagonalInverse, Matrix.diagonal_mul_diagonal]
  simp [hd]

theorem diagonal_right (d : Fin 4 → K) (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal d * diagonalInverse d = 1 := by
  rw [diagonalInverse, Matrix.diagonal_mul_diagonal]
  simp [hd]

def numerator (d : Fin 4 → K) (a : Fin 6 → K) : M :=
  diagonalInverse d * PfaffianAdjugate.adj a * diagonalInverse d

theorem numerator_left (d : Fin 4 → K) (a : Fin 6 → K)
    (hd : ∀ i, d i ≠ 0) :
    numerator d a * (Matrix.diagonal d * skew a * Matrix.diagonal d) =
      pf a • (1 : M) := by
  calc
    _ = diagonalInverse d * (PfaffianAdjugate.adj a *
        (diagonalInverse d * Matrix.diagonal d) * skew a) *
        Matrix.diagonal d := by simp only [numerator, mul_assoc]
    _ = _ := by
      rw [diagonal_left d hd, mul_one, PfaffianAdjugate.right,
        Matrix.mul_smul, mul_one, Matrix.smul_mul, diagonal_left d hd]

theorem numerator_right (d : Fin 4 → K) (a : Fin 6 → K)
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d * skew a * Matrix.diagonal d) * numerator d a =
      pf a • (1 : M) := by
  calc
    _ = Matrix.diagonal d * (skew a *
        (Matrix.diagonal d * diagonalInverse d) * PfaffianAdjugate.adj a) *
        diagonalInverse d := by simp only [numerator, mul_assoc]
    _ = _ := by
      rw [diagonal_right d hd, mul_one, PfaffianAdjugate.left,
        Matrix.mul_smul, mul_one, Matrix.smul_mul, diagonal_right d hd]

def inverse (w : K) (d : Fin 4 → K) (a : Fin 6 → K) : M :=
  (w * pf a)⁻¹ • numerator d a

theorem inverse_left (w : K) (d : Fin 4 → K) (a : Fin 6 → K)
    (hw : w ≠ 0) (hd : ∀ i, d i ≠ 0) (ha : pf a ≠ 0) :
    inverse w d a * (w • (Matrix.diagonal d * skew a * Matrix.diagonal d)) =
      1 := by
  rw [inverse, Matrix.smul_mul, Matrix.mul_smul,
    numerator_left d a hd, smul_smul, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hw ha), one_smul]

theorem inverse_right (w : K) (d : Fin 4 → K) (a : Fin 6 → K)
    (hw : w ≠ 0) (hd : ∀ i, d i ≠ 0) (ha : pf a ≠ 0) :
    (w • (Matrix.diagonal d * skew a * Matrix.diagonal d)) * inverse w d a =
      1 :=
  Matrix.mul_eq_one_comm.mp (inverse_left w d a hw hd ha)

end Brent.Paper2.Nonlinear.SparseAlternatingInverse
