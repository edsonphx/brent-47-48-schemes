import Brent.Paper2.Spectral.BlockDilation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Ordered recovery of commuting pencils once a simple spectral basis has
been constructed. The existence of that basis on the actual etale marked
chart is a separate local-geometric obligation. -/
namespace Brent.Paper2.Spectral
open scoped BigOperators

section Recovery
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem offDiagonal_zero (λ : ι → R) (M : Matrix ι ι R)
    (hsep : ∀ i j, i ≠ j → IsUnit (λ i-λ j))
    (hcomm : Commute (Matrix.diagonal λ) M) :
    ∀ i j, i ≠ j → M i j = 0 := by
  intro i j hij
  have h := congrArg (fun A : Matrix ι ι R => A i j) hcomm.eq
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal] at h
  have hz : (λ i-λ j)*M i j = 0 := by
    calc
      _ = λ i*M i j-M i j*λ j := by ring
      _ = 0 := sub_eq_zero.mpr h
  obtain ⟨u,hu⟩ := hsep i j hij
  rw [← hu] at hz
  have h' := congrArg (fun a : R => (↑u⁻¹ : R)*a) hz
  simpa [← mul_assoc] using h'

theorem diagonal_of_commutation (λ : ι → R) (M : Matrix ι ι R)
    (hsep : ∀ i j, i ≠ j → IsUnit (λ i-λ j))
    (hcomm : Commute (Matrix.diagonal λ) M) :
    M = Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases h : i=j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ h,offDiagonal_zero λ M hsep hcomm i j h]

/-- Conjugating a normalized slice by the ordered generator eigenbasis
produces a diagonal matrix. -/
theorem conjugate_diagonal (P : (Matrix ι ι R)ˣ) (G A : Matrix ι ι R)
    (λ : ι → R) (hsep : ∀ i j, i ≠ j → IsUnit (λ i-λ j))
    (hG : (↑P⁻¹ : Matrix ι ι R)*G*(P : Matrix ι ι R)=Matrix.diagonal λ)
    (hA : Commute G A) :
    let D := (↑P⁻¹ : Matrix ι ι R)*A*(P : Matrix ι ι R)
    D = Matrix.diagonal (fun i => D i i) := by
  apply diagonal_of_commutation λ _ hsep
  rw [← hG]
  show _ = _
  calc
    _ = (↑P⁻¹ : Matrix ι ι R)*G*
        ((P : Matrix ι ι R)*(↑P⁻¹ : Matrix ι ι R))*A*(P : Matrix ι ι R) := by noncomm_ring
    _ = (↑P⁻¹ : Matrix ι ι R)*(G*A)*(P : Matrix ι ι R) := by simp [mul_assoc]
    _ = (↑P⁻¹ : Matrix ι ι R)*(A*G)*(P : Matrix ι ι R) := by rw [hA.eq]
    _ = (↑P⁻¹ : Matrix ι ι R)*A*
        ((P : Matrix ι ι R)*(↑P⁻¹ : Matrix ι ι R))*G*(P : Matrix ι ι R) := by simp [mul_assoc]
    _ = _ := by noncomm_ring

/-- Explicit outer-product expansion, retaining the order of all terms. -/
theorem diagonal_factor_expansion (P Q : Matrix ι ι R) (w : ι → R) (a b : ι) :
    (P*Matrix.diagonal w*Q) a b = ∑ j, w j * P a j * Q j b := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  ring

/-- A common unit right frame and a diagonalizing eigenbasis recover all
rank-one factors of the compatible pencil, without a numerical eigensolver. -/
theorem recover_slice (P Ref : (Matrix ι ι R)ˣ) (G S : Matrix ι ι R)
    (λ : ι → R) (hsep : ∀ i j, i ≠ j → IsUnit (λ i-λ j))
    (hG : (↑P⁻¹ : Matrix ι ι R)*G*(P : Matrix ι ι R) = Matrix.diagonal λ)
    (hS : Commute G (S*(↑Ref⁻¹ : Matrix ι ι R))) (a b : ι) :
    let D := (↑P⁻¹ : Matrix ι ι R)*(S*(↑Ref⁻¹ : Matrix ι ι R))*(P : Matrix ι ι R)
    S a b = ∑ j, D j j * (P : Matrix ι ι R) a j *
      ((↑P⁻¹ : Matrix ι ι R)*(Ref : Matrix ι ι R)) j b := by
  let D := (↑P⁻¹ : Matrix ι ι R)*(S*(↑Ref⁻¹ : Matrix ι ι R))*(P : Matrix ι ι R)
  have hd : D = Matrix.diagonal (fun i => D i i) :=
    conjugate_diagonal P G _ λ hsep hG hS
  have hS' : S = (P : Matrix ι ι R)*D*((↑P⁻¹ : Matrix ι ι R)*(Ref : Matrix ι ι R)) := by
    dsimp [D]
    symm
    calc
      _ = ((P : Matrix ι ι R)*(↑P⁻¹ : Matrix ι ι R))*S*
        (↑Ref⁻¹ : Matrix ι ι R)*((P : Matrix ι ι R)*(↑P⁻¹ : Matrix ι ι R))*
        (Ref : Matrix ι ι R) := by noncomm_ring
      _ = S := by simp [mul_assoc]
  conv_lhs => rw [hS',hd]
  exact diagonal_factor_expansion _ _ _ a b

end Recovery
end Brent.Paper2.Spectral
