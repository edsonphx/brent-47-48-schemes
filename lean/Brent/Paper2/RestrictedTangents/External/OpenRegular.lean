import Brent.Paper2.Early.RationalFamilies.Coefficient
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! GEOMETRIX: symbolic persistence of rational functions at a marked
rational parameter. Denominators are retained even for totalized field
division. Determinants are handled in the subring of regular functions,
without expanding or evaluating a large determinant. -/
namespace Brent.Paper2.RestrictedTangents.External.OpenRegular
open scoped BigOperators
noncomputable section

def RegularAt (a : Rat) (f : Rat → Rat) : Prop :=
  ∃ p q : Polynomial Rat, q.eval a ≠ 0 ∧
    ∀ t : Rat, q.eval t ≠ 0 → f t = p.eval t / q.eval t

theorem reg_const (a c : Rat) : RegularAt a (fun _ => c) := by
  refine ⟨Polynomial.C c, 1, by simp, ?_⟩
  intro t _
  simp

theorem reg_id (a : Rat) : RegularAt a (fun t => t) := by
  refine ⟨Polynomial.X, 1, by simp, ?_⟩
  intro t _
  simp

theorem reg_add {a : Rat} {f g : Rat → Rat}
    (hf : RegularAt a f) (hg : RegularAt a g) :
    RegularAt a (fun t => f t + g t) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨r,s,hs,hg⟩ := hg
  refine ⟨p*s+r*q,q*s,?_,?_⟩
  · simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs
  · intro t ht
    rw [Polynomial.eval_mul] at ht
    have hqt := (mul_ne_zero_iff.mp ht).1
    have hst := (mul_ne_zero_iff.mp ht).2
    change f t + g t = _
    rw [hf t hqt,hg t hst]
    simp only [Polynomial.eval_add,Polynomial.eval_mul]
    field_simp [hqt,hst] <;> ring

theorem reg_neg {a : Rat} {f : Rat → Rat}
    (hf : RegularAt a f) : RegularAt a (fun t => -f t) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  refine ⟨-p,q,hq,?_⟩
  intro t ht
  change -f t = _
  rw [hf t ht,Polynomial.eval_neg,neg_div]

theorem reg_sub {a : Rat} {f g : Rat → Rat}
    (hf : RegularAt a f) (hg : RegularAt a g) :
    RegularAt a (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using reg_add hf (reg_neg hg)

theorem reg_mul {a : Rat} {f g : Rat → Rat}
    (hf : RegularAt a f) (hg : RegularAt a g) :
    RegularAt a (fun t => f t * g t) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨r,s,hs,hg⟩ := hg
  refine ⟨p*r,q*s,?_,?_⟩
  · simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs
  · intro t ht
    rw [Polynomial.eval_mul] at ht
    have hqt := (mul_ne_zero_iff.mp ht).1
    have hst := (mul_ne_zero_iff.mp ht).2
    change f t * g t = _
    rw [hf t hqt,hg t hst]
    simp only [Polynomial.eval_mul]
    exact div_mul_div_comm _ _ _ _

theorem reg_inv {a : Rat} {f : Rat → Rat}
    (hf : RegularAt a f) (hn : f a ≠ 0) :
    RegularAt a (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  have hp : p.eval a ≠ 0 := by
    intro hz
    apply hn
    rw [hf a hq,hz,zero_div]
  refine ⟨q*q,q*p,?_,?_⟩
  · simpa only [Polynomial.eval_mul] using mul_ne_zero hq hp
  · intro t ht
    rw [Polynomial.eval_mul] at ht
    have hqt := (mul_ne_zero_iff.mp ht).1
    have hpt := (mul_ne_zero_iff.mp ht).2
    change (f t)⁻¹ = _
    rw [hf t hqt]
    simp only [Polynomial.eval_mul]
    field_simp [hqt,hpt] <;> ring

theorem reg_div {a : Rat} {f g : Rat → Rat}
    (hf : RegularAt a f) (hg : RegularAt a g) (hn : g a ≠ 0) :
    RegularAt a (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using reg_mul hf (reg_inv hg hn)

def regularRing (a : Rat) : Subring (Rat → Rat) where
  carrier := {f | RegularAt a f}
  zero_mem' := reg_const a 0
  one_mem' := reg_const a 1
  add_mem' := fun hf hg => reg_add hf hg
  mul_mem' := fun hf hg => reg_mul hf hg
  neg_mem' := fun hf => reg_neg hf

def atParameter (a t : Rat) : regularRing a →+* Rat where
  toFun f := f.1 t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem reg_sum {a : Rat} {ι : Type*} (s : Finset ι)
    (f : ι → Rat → Rat) (hf : ∀ j ∈ s, RegularAt a (f j)) :
    RegularAt a (fun t => ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using reg_const a 0
  | @insert j s hj ih =>
    have h₁ := hf j (Finset.mem_insert_self j s)
    have h₂ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert hj] using reg_add h₁ h₂

/-- A determinant over regular functions is regular, by ring-hom
naturality of determinant. No numerical determinant calculation occurs. -/
theorem reg_det {a : Rat} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Rat → Matrix n n Rat)
    (hA : ∀ i j, RegularAt a (fun t => A t i j)) :
    RegularAt a (fun t => (A t).det) := by
  let M : Matrix n n (regularRing a) := fun i j => ⟨fun t => A t i j,hA i j⟩
  have h : (fun t => (A t).det) = (M.det : Rat → Rat) := by
    funext t
    change (M.map (atParameter a t)).det = atParameter a t M.det
    exact (RingHom.map_det (atParameter a t) M).symm
  rw [h]
  exact M.det.property

theorem reg_nonzero {a : Rat} {f : Rat → Rat}
    (hf : RegularAt a f) (hn : f a ≠ 0) :
    ∃ P : Polynomial Rat, P.eval a ≠ 0 ∧
      ∀ t : Rat, P.eval t ≠ 0 → f t ≠ 0 := by
  obtain ⟨p,q,hq,hf⟩ := hf
  have hp : p.eval a ≠ 0 := by
    intro hz
    apply hn
    rw [hf a hq,hz,zero_div]
  refine ⟨p*q,?_,?_⟩
  · simpa only [Polynomial.eval_mul] using mul_ne_zero hp hq
  · intro t ht
    rw [Polynomial.eval_mul] at ht
    have hpt := (mul_ne_zero_iff.mp ht).1
    have hqt := (mul_ne_zero_iff.mp ht).2
    rw [hf t hqt]
    exact div_ne_zero hpt hqt

theorem reg_nonzero_all {a : Rat} {ι : Type*} [Fintype ι]
    (f : ι → Rat → Rat) (hf : ∀ j, RegularAt a (f j))
    (hn : ∀ j, f j a ≠ 0) :
    ∃ P : Polynomial Rat, P.eval a ≠ 0 ∧
      ∀ t : Rat, P.eval t ≠ 0 → ∀ j, f j t ≠ 0 := by
  classical
  choose p hp hgood using fun j => reg_nonzero (hf j) (hn j)
  let P : Polynomial Rat := ∏ j, p j
  have he (t : Rat) : P.eval t = ∏ j, (p j).eval t := by
    simp only [P,Polynomial.eval_prod]
  refine ⟨P,?_,?_⟩
  · rw [he]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hp j)
  · intro t ht j
    rw [he] at ht
    exact hgood j t (Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ j))

open Brent.Paper2.Early.RationalFamilies in
theorem reg_eval (a : Rat) (q : Coeffs) :
    RegularAt a (fun t => eval t q) := by
  induction q with
  | nil => exact reg_const a 0
  | cons z q ih =>
    exact reg_add (reg_const a (z : Rat)) (reg_mul (reg_id a) ih)

end
end Brent.Paper2.RestrictedTangents.External.OpenRegular

#print axioms Brent.Paper2.RestrictedTangents.External.OpenRegular.reg_det
#print axioms Brent.Paper2.RestrictedTangents.External.OpenRegular.reg_nonzero_all
