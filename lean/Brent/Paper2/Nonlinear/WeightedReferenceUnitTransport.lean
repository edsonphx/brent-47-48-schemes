import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Weighted reference transport with an invertible reference.

The scalar weight may be arbitrary, including a zero divisor. The
proved unit property of the reference matrix supplies cancellation.
This applies over the dual numbers used for the original physical jets.
-/
namespace Brent.Paper2.Nonlinear.WeightedReferenceUnitTransport

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A matrix commuting with a unit reference also commutes with a
weighted right inverse of that reference, for any scalar weight. -/
theorem commute_weighted_inverse (A B J : Matrix ι ι R) (q : R)
    (hB : IsUnit B) (hAB : Commute A B)
    (hBJ : B * J = q • (1 : Matrix ι ι R)) :
    Commute A J := by
  show A * J = J * A
  apply hB.mul_left_cancel
  calc
    B * (A * J) = (B * A) * J := by rw [mul_assoc]
    _ = (A * B) * J := by rw [hAB.eq]
    _ = A * (B * J) := by rw [mul_assoc]
    _ = q • A := by rw [hBJ, Matrix.mul_smul, mul_one]
    _ = (B * J) * A := by rw [hBJ, Matrix.smul_mul, one_mul]
    _ = B * (J * A) := by rw [mul_assoc]

/-- Rebase a normalized commuting triple through a weighted inverse
of an invertible moving reference. No regularity or invertibility is
required of the scalar weight. -/
theorem rebase_weighted_triple (A B C D Di J : Matrix ι ι R) (q : R)
    (hD : Di * D = 1) (hB : IsUnit B)
    (hBJ : B * J = q • (1 : Matrix ι ι R))
    (_hJB : J * B = q • (1 : Matrix ι ι R))
    (hAB : Commute (A * Di) (B * Di))
    (hAC : Commute (A * Di) (C * Di))
    (hBC : Commute (B * Di) (C * Di)) :
    A * J * C = C * J * A := by
  have hDr : D * Di = 1 := mul_eq_one_comm.mp hD
  have hDi : IsUnit Di := ⟨⟨Di, D, hD, hDr⟩, rfl⟩
  have hBJ' : (B * Di) * (D * J) = q • (1 : Matrix ι ι R) := by
    calc
      _ = B * (Di * D) * J := by simp only [mul_assoc]
      _ = _ := by rw [hD, mul_one, hBJ]
  have ha := commute_weighted_inverse (A * Di) (B * Di) (D * J) q
    (hB.mul hDi) hAB hBJ'
  have hc := commute_weighted_inverse (C * Di) (B * Di) (D * J) q
    (hB.mul hDi) hBC.symm hBJ'
  have hrecover (M : Matrix ι ι R) : (M * Di) * D = M := by
    rw [mul_assoc, hD, mul_one]
  have hprod (M N : Matrix ι ι R) :
      M * J * N = (M * Di) * (D * J) * (N * Di) * D := by
    calc
      _ = ((M * Di) * D) * J * ((N * Di) * D) := by rw [hrecover, hrecover]
      _ = _ := by simp only [mul_assoc]
  rw [hprod A C, hprod C A]
  calc
    _ = (D * J) * ((A * Di) * (C * Di)) * D := by
      rw [ha.eq]
      simp only [mul_assoc]
    _ = (D * J) * ((C * Di) * (A * Di)) * D := by rw [hAC.eq]
    _ = ((D * J) * (C * Di)) * (A * Di) * D := by simp only [mul_assoc]
    _ = _ := by rw [← hc.eq]

end Brent.Paper2.Nonlinear.WeightedReferenceUnitTransport
