import Brent.Paper2.Spectral.BlockDilation

/-! Normalization of the perturbed physical total by a unit reference.
The equality is exact in the local ring, not just modulo h². -/
namespace Brent.Paper2.Residual.NormalizedTotal

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
abbrev Mat (I R : Type*) := Matrix I I R

theorem normalized_difference (h : R) (a Y₀ Y E₀ E : Mat I R)
    (U : (Mat I R)ˣ) (hY : Y=a*Y₀)
    (hU : (U : Mat I R)=Y₀+h • E₀) :
    (Y+h • E)*(↑U⁻¹ : Mat I R)=
      a+h • ((E-a*E₀)*(↑U⁻¹ : Mat I R)) := by
  have he : Y+h • E=a*(U : Mat I R)+h • (E-a*E₀) := by
    rw [hY,hU]
    simp only [Matrix.mul_add,Matrix.mul_smul,smul_sub]
    abel
  rw [he,Matrix.add_mul,Matrix.smul_mul,mul_assoc]
  simp

/-- The common total is the top-left block of the commuting dilation. -/
theorem total_binding {A : Type*} [Ring A]
    (Y₀ R₀ S₀ R S : A) (U : Aˣ)
    (hU : (U : A)=Y₀) (h₀ : R₀+S₀=Y₀)
    (F G : A) (hF : F*R₀=R) (hG : G*S₀=S) :
    Spectral.total (R₀*(↑U⁻¹ : A)) F G =
      (R+S)*(↑U⁻¹ : A) := by
  have hs : 1-R₀*(↑U⁻¹ : A)=S₀*(↑U⁻¹ : A) := by
    have hh : (R₀+S₀)*(↑U⁻¹ : A)=1 := by
      rw [h₀,← hU]
      simp
    rw [add_mul] at hh
    calc
      _ = (R₀*(↑U⁻¹ : A)+S₀*(↑U⁻¹ : A))-R₀*(↑U⁻¹ : A) := by rw [hh]
      _ = _ := by abel
  unfold Spectral.total
  rw [hs,← mul_assoc,← mul_assoc,hF,hG,add_mul]

end Brent.Paper2.Residual.NormalizedTotal
