import Brent.Paper2.Spectral.CompactTargetZeroFrame

/-! Sparse polynomial product certificates. The common right source frame is
transported through each certificate without re-expanding physical entries. -/
namespace Brent.Paper2.Spectral.CanonicalTargets.CompactZero
open Nonlinear.PhysicalSource (H0 H1 Hpoly)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem K0_left (A T s r : K) :
    K0 A T s r * leftFrame A T s r *
        Matrix.diagonal (referenceCoefficients A T) =
      (D A T s r) • (leftFrame A T s r * Matrix.diagonal (coefficients A T 1)) := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    simp [K0, D, leftFrame, referenceCoefficients, coefficients,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem K0_product (A T s r : K) :
    K0 A T s r * (H0 (base A T s r) + H1 (base A T s r)) =
      (D A T s r) • H1 (base A T s r) := by
  calc
    _ = (8 : K)⁻¹ •
        ((K0 A T s r * leftFrame A T s r *
          Matrix.diagonal (referenceCoefficients A T)) * rightFrame A T s r) := by
      rw [reference_frame]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (8 : K)⁻¹ •
        (((D A T s r) • (leftFrame A T s r * Matrix.diagonal (coefficients A T 1))) *
          rightFrame A T s r) := by rw [K0_left]
    _ = _ := by
      rw [H1_frame]
      simp only [Matrix.smul_mul, smul_smul, mul_comm]

theorem K1_left (A T s r : K) :
    K1 A T s r * leftFrame A T (-s) (-r) *
        Matrix.diagonal (referenceCoefficients A T) =
      (-D A T s r) • (leftFrame A T s r * Matrix.diagonal (coefficients A T 2)) := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    simp [K1, D, leftFrame, referenceCoefficients, coefficients,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem K1_product (A T s r : K) :
    K1 A T s r * (H0 (base A T (-s) (-r)) + H1 (base A T (-s) (-r))) =
      (-D A T s r) • Hpoly (base A T s r) 2 := by
  calc
    _ = (8 : K)⁻¹ •
        ((K1 A T s r * leftFrame A T (-s) (-r) *
          Matrix.diagonal (referenceCoefficients A T)) * rightFrame A T (-s) (-r)) := by
      rw [reference_frame]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (8 : K)⁻¹ •
        (((-D A T s r) • (leftFrame A T s r * Matrix.diagonal (coefficients A T 2))) *
          rightFrame A T (-s) (-r)) := by rw [K1_left]
    _ = _ := by
      rw [H2_frame]
      simp only [Matrix.smul_mul, smul_smul, mul_comm]

theorem K2_left (A T s r : K) :
    K2 A T s r * leftFrame A T (-s) (-r) *
        Matrix.diagonal (referenceCoefficients A T) =
      (-D A T s r) • (leftFrame A T s r * Matrix.diagonal (coefficients A T 3)) := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    simp [K2, D, leftFrame, referenceCoefficients, coefficients,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem K2_product (A T s r : K) :
    K2 A T s r * (H0 (base A T (-s) (-r)) + H1 (base A T (-s) (-r))) =
      (-D A T s r) • Hpoly (base A T s r) 3 := by
  calc
    _ = (8 : K)⁻¹ •
        ((K2 A T s r * leftFrame A T (-s) (-r) *
          Matrix.diagonal (referenceCoefficients A T)) * rightFrame A T (-s) (-r)) := by
      rw [reference_frame]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (8 : K)⁻¹ •
        (((-D A T s r) • (leftFrame A T s r * Matrix.diagonal (coefficients A T 3))) *
          rightFrame A T (-s) (-r)) := by rw [K2_left]
    _ = _ := by
      rw [H3_frame]
      simp only [Matrix.smul_mul, smul_smul, mul_comm]

end Brent.Paper2.Spectral.CanonicalTargets.CompactZero
