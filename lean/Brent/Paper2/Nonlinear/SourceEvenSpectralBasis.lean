import Brent.Paper2.Nonlinear.SourceEvenSpectrum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-! Exact spectral-coordinate certificates for the original even source.

The homogeneous coordinate determinant is a product of the six original
source gaps. Their exact factorizations cancel to one small expression,
independent of the source mixing coordinates. The same matrix binds to
the all-ones Krylov row of the original normalized physical diagonal.
No modular sample or separate cyclicity assumption is used.
-/
namespace Brent.Paper2.Nonlinear.PhysicalSource

open scoped BigOperators Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- Homogeneous cubic coordinates of the original two even source rows. -/
def evenSpectralCoordinates (b : Base K) : M4 (K := K) :=
  Matrix.projVandermonde (E b 0) (E b 1)

theorem evenSpectralCoordinates_det_gaps (b : Base K) :
    (evenSpectralCoordinates b).det =
      evenDiagonalGap b 0 1 * evenDiagonalGap b 0 2 *
        evenDiagonalGap b 0 3 * evenDiagonalGap b 1 2 *
        evenDiagonalGap b 1 3 * evenDiagonalGap b 2 3 := by
  rw [evenSpectralCoordinates, Matrix.det_projVandermonde]
  simp only [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ,
    Fin.prod_univ_zero, Finset.prod_empty, mul_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl, evenDiagonalGap]
  ring

/-- The determinant certificate after canceling the visible physical
units. It remains valid when an individual source diagonal entry is zero. -/
theorem evenSpectralCoordinates_det_cleared (b : Base K) (u : UnitOpen b) :
    (16^6 * b.T^3 * (b.A+1)^5 * (b.z+2)^6) *
        (evenSpectralCoordinates b).det =
      b.A * k b * b.z^6 * (b.T+1)^2 * (b.A-b.T)^2 := by
  have h01 := evenDiagonalGap_01 b u
  have h02 := evenDiagonalGap_02 b u
  have h03 := evenDiagonalGap_03 b u
  have h12 := evenDiagonalGap_12 b u
  have h13 := evenDiagonalGap_13 b u
  have h23 := evenDiagonalGap_23 b u
  have h := congrArg₂ (fun x y : K => x*y)
    (congrArg₂ (fun x y : K => x*y)
      (congrArg₂ (fun x y : K => x*y)
        (congrArg₂ (fun x y : K => x*y)
          (congrArg₂ (fun x y : K => x*y) h01 h02) h03) h12) h13) h23
  have hc : G b * b.w * (b.w+b.z) * (k b)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero u.G u.w) u.wz)
      (pow_ne_zero 2 u.k)
  apply mul_left_cancel₀ hc
  rw [evenSpectralCoordinates_det_gaps]
  linear_combination h

/-- Closed form for the original homogeneous spectral determinant. -/
theorem evenSpectralCoordinates_det (b : Base K) (u : UnitOpen b) :
    (evenSpectralCoordinates b).det =
      (b.A * k b * b.z^6 * (b.T+1)^2 * (b.A-b.T)^2) /
        (16^6 * b.T^3 * (b.A+1)^5 * (b.z+2)^6) := by
  have hd : (16^6 * b.T^3 * (b.A+1)^5 * (b.z+2)^6 : K) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 6 (by norm_num)) (pow_ne_zero 3 u.T))
      (pow_ne_zero 5 u.A1)) (pow_ne_zero 6 u.z2)
  apply (eq_div_iff hd).mpr
  simpa only [mul_comm] using evenSpectralCoordinates_det_cleared b u

/-- Homogeneous spectral coordinates require only these two extra
factors, even when the chosen affine normalizing row has a zero entry. -/
theorem evenSpectralCoordinates_det_nonzero_iff (b : Base K) (u : UnitOpen b) :
    (evenSpectralCoordinates b).det ≠ 0 ↔ b.T+1 ≠ 0 ∧ b.A-b.T ≠ 0 := by
  rw [evenSpectralCoordinates_det b u]
  have hk : k b ≠ 0 := u.k
  simp [div_ne_zero_iff, mul_ne_zero_iff, u.A, u.T, u.A1, u.z, u.z2, hk]

theorem evenSpectralCoordinates_isUnit (b : Base K) (u : UnitOpen b)
    (hT : b.T+1 ≠ 0) (hAT : b.A-b.T ≠ 0) : IsUnit (evenSpectralCoordinates b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ((evenSpectralCoordinates_det_nonzero_iff b u).mpr ⟨hT,hAT⟩))

/-- The unchanged normalized even physical diagonal. -/
def evenSourceDiagonal (b : Base K) : M4 (K := K) :=
  Matrix.diagonal (fun i => E b 0 i / E b 1 i)

/-- The four iterates of the all-ones row under the physical diagonal. -/
def evenSourceKrylov (b : Base K) : M4 (K := K) :=
  fun i j => ((fun _ : Fin 4 => (1 : K)) ᵥ* (evenSourceDiagonal b)^i.val) j

theorem evenSourceKrylov_vandermonde (b : Base K) :
    evenSourceKrylov b =
      (Matrix.vandermonde (fun i => E b 0 i / E b 1 i)).transpose := by
  ext i j
  simp [evenSourceKrylov, evenSourceDiagonal, Matrix.diagonal_pow,
    Matrix.vecMul_diagonal, Matrix.transpose_apply]

/-- No independent Krylov determinant or residue certificate is needed:
the existing source and normalizing-row units imply exact cyclicity. -/
theorem evenSourceKrylov_det_nonzero (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) :
    (evenSourceKrylov b).det ≠ 0 := by
  rw [evenSourceKrylov_vandermonde, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (evenDiagonalRatio_injective b u hE)

theorem evenSourceKrylov_isUnit (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) : IsUnit (evenSourceKrylov b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (evenSourceKrylov_det_nonzero b u hE))

/-- The homogeneous source certificate and the Krylov certificate differ
by the visible cube of each original normalizing coordinate. -/
theorem evenSpectralCoordinates_krylov (b : Base K)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) :
    evenSpectralCoordinates b =
      Matrix.diagonal (fun i => (E b 1 i)^3) * (evenSourceKrylov b).transpose := by
  rw [evenSourceKrylov_vandermonde, Matrix.transpose_transpose]
  ext i j
  simp only [evenSpectralCoordinates,
    Matrix.projVandermonde_apply_of_ne_zero (hE i),
    Matrix.diagonal_mul, Matrix.vandermonde_apply, div_pow]
  ring

theorem evenSpectralCoordinates_det_krylov (b : Base K)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) :
    (evenSpectralCoordinates b).det =
      (∏ i : Fin 4, (E b 1 i)^3) * (evenSourceKrylov b).det := by
  rw [evenSpectralCoordinates_krylov b hE, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose]

/-- Explicit coefficients in the four-power basis of the physical diagonal. -/
noncomputable def evenSourceCoefficients (b : Base K) (v : Fin 4 → K) : Fin 4 → K :=
  v ᵥ* (evenSourceKrylov b)⁻¹

theorem evenSourceCoefficients_recover (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) (v : Fin 4 → K) :
    evenSourceCoefficients b v ᵥ* evenSourceKrylov b = v := by
  rw [evenSourceCoefficients, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (evenSourceKrylov_det_nonzero b u hE)),
    Matrix.vecMul_one]

/-- Every diagonal matrix is reconstructed in the actual four-power
basis, using the certified inverse spectral-coordinate matrix. -/
theorem evenSourceDiagonal_polynomial (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) (v : Fin 4 → K) :
    Matrix.diagonal v =
      ∑ i : Fin 4, evenSourceCoefficients b v i • (evenSourceDiagonal b)^i.val := by
  ext i j
  by_cases hij : i=j
  · subst j
    have h := congrFun (evenSourceCoefficients_recover b u hE v) i
    rw [evenSourceKrylov_vandermonde] at h
    simpa [evenSourceDiagonal, Matrix.diagonal_pow, Matrix.vecMul, dotProduct,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h.symm
  · simp [evenSourceDiagonal, Matrix.diagonal_pow, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, hij]

/-- The full centralizer has the explicit physical four-power basis.
The spectral gaps and its coefficient inverse are established above. -/
theorem evenSourceCentralizer_polynomial (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i ≠ 0) (M : M4 (K := K))
    (hM : Commute (evenSourceDiagonal b) M) :
    M = ∑ i : Fin 4, evenSourceCoefficients b (fun j => M j j) i •
      (evenSourceDiagonal b)^i.val := by
  have hdiag : M = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have h := congrFun (congrFun hM.eq i) j
      simp only [evenSourceDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      have hz : (E b 0 i / E b 1 i - E b 0 j / E b 1 j) * M i j = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hz).resolve_left
        (sub_ne_zero.mpr (fun he => hij (evenDiagonalRatio_injective b u hE he)))
  exact hdiag.trans (evenSourceDiagonal_polynomial b u hE (fun i => M i i))

end Brent.Paper2.Nonlinear.PhysicalSource
