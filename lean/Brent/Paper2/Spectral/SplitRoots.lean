import Brent.Paper2.Spectral.RootPolynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative

/-! Ordered simple roots force a monic polynomial of the matching
degree to split. This is proved over an arbitrary nontrivial
commutative ring with unit root differences, not by counting points
over a field. -/
namespace Brent.Paper2.Spectral.SplitRoots
open Polynomial RootPolynomial
open scoped BigOperators

variable {R I : Type*} [CommRing R] [Nontrivial R] [Fintype I] [DecidableEq I]

theorem derivative_at_root (eigenvalue : I → R) (i : I) :
    (split eigenvalue).derivative.eval (eigenvalue i)=(omitted eigenvalue i).eval (eigenvalue i) := by
  rw [← omitted_factor eigenvalue i,Polynomial.derivative_mul]
  simp

theorem simple_root (eigenvalue : I → R)
    (h : ∀ i j, i≠j → IsUnit (eigenvalue i-eigenvalue j)) (i : I) :
    IsUnit ((split eigenvalue).derivative.eval (eigenvalue i)) := by
  rw [derivative_at_root]
  exact omitted_eval_isUnit eigenvalue h i

theorem prod_dvd_of_roots (eigenvalue : I → R)
    (hsep : ∀ i j, i≠j → IsUnit (eigenvalue i-eigenvalue j))
    (s : Finset I) (p : Polynomial R)
    (hp : ∀ i ∈ s, p.eval (eigenvalue i)=0) :
    (∏ i ∈ s, (X-C (eigenvalue i))) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr
      (hp i (Finset.mem_insert_self i s))
    have hqr : ∀ j ∈ s, q.eval (eigenvalue j)=0 := by
      intro j hj
      have hij : j≠i := by
        intro h
        subst j
        exact hi hj
      have hz := hp j (Finset.mem_insert_of_mem hj)
      rw [hq,Polynomial.eval_mul,Polynomial.eval_sub,
        Polynomial.eval_X,Polynomial.eval_C] at hz
      let u := (hsep j i hij).unit
      have hu : (u : R)=eigenvalue j-eigenvalue i := (hsep j i hij).unit_spec
      rw [← hu] at hz
      have hz' := congrArg (fun z : R => (↑u⁻¹ : R)*z) hz
      simpa [← mul_assoc] using hz'
    obtain ⟨r,hr⟩ := ih q hqr
    rw [Finset.prod_insert hi]
    refine ⟨r,?_⟩
    rw [hq,hr,mul_assoc]

theorem split_monic (eigenvalue : I → R) : (split eigenvalue).Monic := by
  unfold split
  apply Polynomial.monic_prod_of_monic
  intro i _
  exact Polynomial.monic_X_sub_C _

theorem split_degree (eigenvalue : I → R) :
    (split eigenvalue).natDegree=Fintype.card I := by
  unfold split
  simpa using Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ eigenvalue

theorem eq_split (p : Polynomial R) (eigenvalue : I → R) (hm : p.Monic)
    (hd : p.natDegree=Fintype.card I)
    (hsep : ∀ i j, i≠j → IsUnit (eigenvalue i-eigenvalue j))
    (hr : ∀ i, p.eval (eigenvalue i)=0) : p=split eigenvalue := by
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (split_monic eigenvalue) hm
  · exact prod_dvd_of_roots eigenvalue hsep Finset.univ p (fun i _ => hr i)
  · rw [hd,split_degree]

end Brent.Paper2.Spectral.SplitRoots
