import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! Root projectors in a ring with ordered simple roots. No field
division is used. The splitting/annihilation identity is a separate
input, to be discharged by a lifted characteristic polynomial. -/
namespace Brent.Paper2.Spectral.RootPolynomial
open scoped BigOperators
open Polynomial

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

noncomputable def split (λ : I → R) : Polynomial R :=
  ∏ j : I, (X-C (λ j))

noncomputable def omitted (λ : I → R) (i : I) : Polynomial R :=
  ∏ j ∈ Finset.univ.erase i, (X-C (λ j))

theorem omitted_factor (λ : I → R) (i : I) :
    (X-C (λ i))*omitted λ i = split λ := by
  unfold omitted split
  rw [mul_comm]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem omitted_eval (λ : I → R) (i k : I) :
    (omitted λ i).eval (λ k) =
      ∏ j ∈ Finset.univ.erase i, (λ k-λ j) := by
  change (Polynomial.evalRingHom (λ k)) (omitted λ i) = _
  rw [omitted,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

theorem omitted_eval_other (λ : I → R) (i k : I) (h : k ≠ i) :
    (omitted λ i).eval (λ k) = 0 := by
  rw [omitted_eval]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩)
  exact sub_self _

/-- The denominator needed by a Lagrange projector is a unit if
each ordered root difference is a unit. -/
theorem omitted_eval_isUnit (λ : I → R)
    (h : ∀ i j, i ≠ j → IsUnit (λ i-λ j)) (i : I) :
    IsUnit ((omitted λ i).eval (λ i)) := by
  rw [omitted_eval]
  classical
  apply IsUnit.prod
  intro j hj
  exact h i j (Ne.symm (Finset.mem_erase.mp hj).1)

noncomputable def normalized (λ : I → R) (i : I) (d : Rˣ) : Polynomial R :=
  C (↑d⁻¹ : R) * omitted λ i

theorem normalized_eval (λ : I → R) (i k : I) (d : Rˣ)
    (hd : (d : R) = (omitted λ i).eval (λ i)) :
    (normalized λ i d).eval (λ k) = if k=i then 1 else 0 := by
  simp only [normalized,Polynomial.eval_mul,Polynomial.eval_C]
  by_cases h : k=i
  · subst k
    rw [← hd,if_pos rfl]
    simp
  · rw [omitted_eval_other λ i k h,mul_zero,if_neg h]

theorem normalized_factor (λ : I → R) (i : I) (d : Rˣ) :
    (X-C (λ i))*normalized λ i d = C (↑d⁻¹ : R)*split λ := by
  unfold normalized
  calc
    _ = C (↑d⁻¹ : R)*((X-C (λ i))*omitted λ i) := by ring
    _ = _ := by rw [omitted_factor]

section Operator
variable {A : Type*} [Ring A] [Algebra R A]

noncomputable def operatorProjector (G : A) (λ : I → R)
    (i : I) (d : Rˣ) : A := Polynomial.aeval G (normalized λ i d)

/-- The constructed projector has the selected eigenvalue as soon
as the ordered split polynomial annihilates the generator. -/
theorem operator_eigen (G : A) (λ : I → R) (i : I) (d : Rˣ)
    (hAnn : Polynomial.aeval G (split λ) = 0) :
    G*operatorProjector G λ i d =
      algebraMap R A (λ i)*operatorProjector G λ i d := by
  have hh := congrArg (fun p : Polynomial R => Polynomial.aeval G p)
    (normalized_factor λ i d)
  simp only [map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    hAnn,mul_zero] at hh
  rw [sub_mul] at hh
  exact sub_eq_zero.mp hh

end Operator
end Brent.Paper2.Spectral.RootPolynomial
