import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! Root projectors in a ring with ordered simple roots. No field
division is used. The splitting/annihilation identity is a separate
input, to be discharged by a lifted characteristic polynomial. -/
namespace Brent.Paper2.Spectral.RootPolynomial
open scoped BigOperators
open Polynomial

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

noncomputable def split (eigenvalue : I → R) : Polynomial R :=
  ∏ j : I, (X-C (eigenvalue j))

noncomputable def omitted (eigenvalue : I → R) (i : I) : Polynomial R :=
  ∏ j ∈ Finset.univ.erase i, (X-C (eigenvalue j))

theorem omitted_factor (eigenvalue : I → R) (i : I) :
    (X-C (eigenvalue i))*omitted eigenvalue i = split eigenvalue := by
  unfold omitted split
  rw [mul_comm]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem omitted_eval (eigenvalue : I → R) (i k : I) :
    (omitted eigenvalue i).eval (eigenvalue k) =
      ∏ j ∈ Finset.univ.erase i, (eigenvalue k-eigenvalue j) := by
  change (Polynomial.evalRingHom (eigenvalue k)) (omitted eigenvalue i) = _
  rw [omitted,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

theorem omitted_eval_other (eigenvalue : I → R) (i k : I) (h : k ≠ i) :
    (omitted eigenvalue i).eval (eigenvalue k) = 0 := by
  rw [omitted_eval]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩)
  exact sub_self _

/-- The denominator needed by a Lagrange projector is a unit if
each ordered root difference is a unit. -/
theorem omitted_eval_isUnit (eigenvalue : I → R)
    (h : ∀ i j, i ≠ j → IsUnit (eigenvalue i-eigenvalue j)) (i : I) :
    IsUnit ((omitted eigenvalue i).eval (eigenvalue i)) := by
  rw [omitted_eval]
  classical
  apply IsUnit.prod_iff.mpr
  intro j hj
  exact h i j (Ne.symm (Finset.mem_erase.mp hj).1)

noncomputable def normalized (eigenvalue : I → R) (i : I) (d : Rˣ) : Polynomial R :=
  C (↑d⁻¹ : R) * omitted eigenvalue i

theorem normalized_eval (eigenvalue : I → R) (i k : I) (d : Rˣ)
    (hd : (d : R) = (omitted eigenvalue i).eval (eigenvalue i)) :
    (normalized eigenvalue i d).eval (eigenvalue k) = if k=i then 1 else 0 := by
  simp only [normalized,Polynomial.eval_mul,Polynomial.eval_C]
  by_cases h : k=i
  · subst k
    rw [← hd,if_pos rfl]
    simp
  · rw [omitted_eval_other eigenvalue i k h,mul_zero,if_neg h]

theorem normalized_factor (eigenvalue : I → R) (i : I) (d : Rˣ) :
    (X-C (eigenvalue i))*normalized eigenvalue i d = C (↑d⁻¹ : R)*split eigenvalue := by
  unfold normalized
  calc
    _ = C (↑d⁻¹ : R)*((X-C (eigenvalue i))*omitted eigenvalue i) := by ring
    _ = _ := by rw [omitted_factor]

section Operator
variable {A : Type*} [Ring A] [Algebra R A]

noncomputable def operatorProjector (G : A) (eigenvalue : I → R)
    (i : I) (d : Rˣ) : A := Polynomial.aeval G (normalized eigenvalue i d)

/-- The constructed projector has the selected eigenvalue as soon
as the ordered split polynomial annihilates the generator. -/
theorem operator_eigen (G : A) (eigenvalue : I → R) (i : I) (d : Rˣ)
    (hAnn : Polynomial.aeval G (split eigenvalue) = 0) :
    G*operatorProjector G eigenvalue i d =
      algebraMap R A (eigenvalue i)*operatorProjector G eigenvalue i d := by
  have hh := congrArg (fun p : Polynomial R => Polynomial.aeval G p)
    (normalized_factor eigenvalue i d)
  simp only [map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    hAnn,mul_zero] at hh
  rw [sub_mul] at hh
  exact sub_eq_zero.mp hh

end Operator
end Brent.Paper2.Spectral.RootPolynomial
