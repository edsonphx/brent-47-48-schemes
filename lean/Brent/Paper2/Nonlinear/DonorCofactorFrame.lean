import Brent.Paper2.Nonlinear.DonorSourceFrame

/-! Factor the original donor cofactor words through the common source frame.
The cleared identity preserves every determinant factor and uses no unit
hypothesis. The final implication states its scalar cancellation explicitly. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorFrame

section Ring
variable {R : Type*} [CommRing R]

theorem cofactor_product
    (A B C S T : Matrix (Fin 4) (Fin 4) R) :
    (A*S)*(B*S).adjugate*(C*T)=S.det • (A*B.adjugate*C*T) := by
  rw [Matrix.adjugate_mul_distrib]
  calc
    _ = A*(S*S.adjugate)*B.adjugate*C*T := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_adjugate]
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

theorem scaled_cofactor_word (a : R) (X Y Z : Matrix (Fin 4) (Fin 4) R) :
    (a • X)*(a • Y).adjugate*(a • Z)=a^5 • (X*Y.adjugate*Z) := by
  rw [Matrix.adjugate_smul]
  change (a • X)*(a^3 • Y.adjugate)*(a • Z)=_
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

end Ring

open PhysicalSource DonorPolynomial DonorSourceFrame
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]

def reducedWord (b : Base K) (h k : Fin 4) : M4 (K := K) :=
  reduced b h*(reduced (next b h) 1).adjugate*reduced (next b h) k

theorem next_commute (b : Base K) (h k : Fin 4) :
    next (next b h) k=next (next b k) h := by
  by_cases hh : h.val<2 <;> by_cases hk : k.val<2 <;>
    simp [next,hh,hk,PhysicalSource.flip]

/-- The full source-area square remains visible in the word factorization.
No source coordinate, graph coordinate, or reference determinant is cancelled. -/
theorem word_factor (b : Base K) (h k : Fin 4) :
    (sourceScale b)^5 • word b h k=
      ((sourceScale b)^2*(sourceFactor b)^2) •
        (reducedWord b h k*right (next (next b h) k)) := by
  have hh := coefficient_factor b h
  have h1 := coefficient_factor (next b h) 1
  have hk := coefficient_factor (next b h) k
  have hn : next (next b h) 1=next b h := rfl
  rw [sourceScale_next,hn] at h1
  rw [sourceScale_next] at hk
  rw [word,adj4_eq]
  calc
    _ = (sourceScale b • P b h)*
        (sourceScale b • P (next b h) 1).adjugate*
          (sourceScale b • P (next b h) k) :=
      (scaled_cofactor_word (sourceScale b) _ _ _).symm
    _ = (reduced b h*right (next b h))*
        (reduced (next b h) 1*right (next b h)).adjugate*
          (reduced (next b h) k*right (next (next b h) k)) := by
      rw [hh,h1,hk]
    _ = (right (next b h)).det •
        (reducedWord b h k*right (next (next b h) k)) := by
      exact cofactor_product _ _ _ _ _
    _ = _ := by rw [right_det_next]

/-- A reduced word certificate transfers to the unchanged original word
on the existing nonzero A,T source chart. -/
theorem word_eq_of_reduced (b : Base K) (h k : Fin 4)
    (hs : sourceScale b≠0)
    (hc : reducedWord b h k=reducedWord b k h) :
    word b h k=word b k h := by
  have hp := word_factor b h k
  rw [hc,next_commute b h k] at hp
  have he := hp.trans (word_factor b k h).symm
  ext i j
  have hv := congrArg (fun M : M4 => M i j) he
  simp only [Matrix.smul_apply,smul_eq_mul] at hv
  exact mul_left_cancel₀ (pow_ne_zero 5 hs) hv

end Brent.Paper2.Nonlinear.DonorCofactorFrame
