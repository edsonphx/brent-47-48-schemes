import Brent.Paper2.Residual.CommutatorVariation

/-! Ordinary and moving-donor pullback equations. The latter cancel
a nonzero scalar by entrywise cancellation over the domain. -/
namespace Brent.Paper2.Residual.Pullback
open Spectral NormalizedTotal
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem ordinary (h : R) (X Z N E f₂ D : Mat I R) (C : (Mat I R)ˣ)
    (h1 : bracket X Z*(C : Mat I R)=h • N)
    (h2 : f₂+bracket X Z*D= -(h • E)) :
    bracket X Z=h • (N*(↑C⁻¹ : Mat I R)) ∧
      f₂=h • (-E-(N*(↑C⁻¹ : Mat I R))*D) := by
  have hf : bracket X Z=h • (N*(↑C⁻¹ : Mat I R)) := by
    calc
      _ = (bracket X Z*(C : Mat I R))*(↑C⁻¹ : Mat I R) := by simp [mul_assoc]
      _ = _ := by rw [h1,Matrix.smul_mul]
  refine ⟨hf,?_⟩
  calc
    f₂ = (f₂+bracket X Z*D)-bracket X Z*D := by abel
    _ = _ := by rw [h2,hf,Matrix.smul_mul,smul_sub,smul_neg]

theorem scalar_cancel [IsDomain R] (h : R) (hh : h≠0)
    (A B : Mat I R) (he : h • A=h • B) : A=B := by
  ext i j
  apply mul_left_cancel₀ hh
  simpa [Matrix.smul_apply,smul_eq_mul] using
    congrArg (fun M : Mat I R => M i j) he

theorem moving [IsDomain R] (h : R) (hh : h≠0)
    (X Z N E f₂ D : Mat I R) (Cbar : (Mat I R)ˣ)
    (h1 : bracket X Z*(h • (Cbar : Mat I R))=h • N)
    (h2 : f₂+bracket X Z*D= -(h • E)) :
    bracket X Z=N*(↑Cbar⁻¹ : Mat I R) ∧
      f₂= -(N*(↑Cbar⁻¹ : Mat I R))*D-h • E := by
  have hf0 : bracket X Z*(Cbar : Mat I R)=N := by
    apply scalar_cancel h hh
    simpa only [Matrix.mul_smul] using h1
  have hf : bracket X Z=N*(↑Cbar⁻¹ : Mat I R) := by
    calc
      _ = (bracket X Z*(Cbar : Mat I R))*(↑Cbar⁻¹ : Mat I R) := by simp [mul_assoc]
      _ = _ := by rw [hf0]
  refine ⟨hf,?_⟩
  calc
    f₂ = (f₂+bracket X Z*D)-bracket X Z*D := by abel
    _ = _ := by rw [h2,hf,neg_mul]; abel

end Brent.Paper2.Residual.Pullback
