import Brent.Paper2.Archive.DonorSparseInteger
import Brent.Paper2.Nonlinear.DonorPackedDigits
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Exact Kronecker soundness for the donor certificate. This file
contains no native evaluation, external checker, or numerical sampling.
The injectivity premise is needed only on the final support. -/

namespace Brent.Paper2.Nonlinear.DonorPackedSoundness
open scoped BigOperators
open Brent.Paper2.Archive
open DonorSparseInteger (Exponent Term Sparse)
-- D denotes the existing sparse arithmetic namespace.


abbrev E := Fin 6 →₀ Nat
abbrev P := MvPolynomial (Fin 6) ℤ
abbrev S := DonorSparseInteger.Sparse

def vector (e : DonorSparseInteger.Exponent) : Fin 6 → Nat :=
  ![e.a,e.b,e.c,e.d,e.e,e.f]

noncomputable def exponent (e : DonorSparseInteger.Exponent) : E :=
  Finsupp.equivFunOnFinite.symm (vector e)

@[simp] theorem exponent_apply (e : DonorSparseInteger.Exponent) (i : Fin 6) :
    exponent e i = vector e i := by
  simp [exponent]

theorem exponent_add (a b : DonorSparseInteger.Exponent) :
    exponent (DonorSparseInteger.addExp a b) = exponent a + exponent b := by
  ext i
  simp only [exponent_apply,Finsupp.add_apply]
  fin_cases i <;> rfl

noncomputable def formalTerm (t : DonorSparseInteger.Term) : P :=
  MvPolynomial.monomial (exponent t.exponent) t.coeff

noncomputable def formal (p : S) : P := (p.map formalTerm).sum

@[simp] theorem formal_nil : formal [] = 0 := rfl
@[simp] theorem formal_cons (t : DonorSparseInteger.Term) (p : S) :
    formal (t::p) = formalTerm t + formal p := rfl

theorem eval_formalTerm {R : Type*} [CommRing R] (x : Fin 6 → R)
    (t : DonorSparseInteger.Term) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (formalTerm t) =
      DonorSparseInteger.evalTerm x t := by
  rw [formalTerm,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
  · simp [DonorSparseInteger.evalTerm,DonorSparseInteger.monomial,vector,Fin.prod_univ_succ] <;> ring
  · intro i
    exact pow_zero _

theorem eval_formal {R : Type*} [CommRing R] (x : Fin 6 → R) (p : S) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (formal p) =
      DonorSparseInteger.denote x p := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [formal_cons,map_add,eval_formalTerm,ih,DonorSparseInteger.denote_cons]

def l1 (p : S) : ℤ := (p.map fun t => |t.coeff|).sum

theorem l1_nonneg (p : S) : 0 ≤ l1 p := by
  induction p with
  | nil => simp [l1]
  | cons t p ih =>
    change 0 ≤ |t.coeff| + l1 p
    exact add_nonneg (abs_nonneg _) ih

theorem coeff_abs_le_l1 (p : S) (d : E) :
    |(formal p).coeff d| ≤ l1 p := by
  induction p with
  | nil => simp [l1]
  | cons t p ih =>
    rw [formal_cons,MvPolynomial.coeff_add]
    have ht : |(formalTerm t).coeff d| ≤ |t.coeff| := by
      simp only [formalTerm,MvPolynomial.coeff_monomial]
      split <;> simp
    exact (abs_add_le _ _).trans (add_le_add ht ih)

theorem support_has_term (p : S) (d : E) (h : d ∈ (formal p).support) :
    ∃ t ∈ p, exponent t.exponent = d := by
  induction p with
  | nil => simp at h
  | cons t p ih =>
    by_cases ht : exponent t.exponent = d
    · exact ⟨t,by simp,ht⟩
    · have hp : d ∈ (formal p).support := by
        rw [MvPolynomial.mem_support_iff,formal_cons,MvPolynomial.coeff_add,
          formalTerm,MvPolynomial.coeff_monomial,if_neg ht,zero_add] at h
        exact MvPolynomial.mem_support_iff.mpr h
      obtain ⟨u,hu,he⟩ := ih hp
      exact ⟨u,by simp [hu],he⟩

/-- In the packed integer, the least occupied exponent has a nonzero
signed digit with absolute value below the radix. It cannot cancel
against a multiple of the radix. This proves zero detection without
evaluating or expanding a polynomial during the proof. -/
theorem zero_of_weighted_sum (p : P) (B : ℤ) (hB : 1 < B)
    (weight : E → Nat)
    (hinj : Set.InjOn weight (↑p.support : Set E))
    (hb : ∀ d ∈ p.support, -B < p.coeff d ∧ p.coeff d < B)
    (hz : (∑ d ∈ p.support, p.coeff d * B ^ weight d) = 0) :
    p = 0 := by
  classical
  by_contra hp
  have hs : p.support.Nonempty := by
    by_contra hn
    have he : p.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hp
    rw [MvPolynomial.as_sum p,he]
    simp
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image p.support weight hs
  let q : ℤ := ∑ e ∈ p.support.erase d,
    p.coeff e * B ^ (weight e - weight d - 1)
  have hrest :
      (∑ e ∈ p.support.erase d, p.coeff e * B ^ weight e) =
        B ^ weight d * (B * q) := by
    unfold q
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hem := Finset.mem_erase.mp he
    have hne : weight e ≠ weight d := by
      intro hh
      exact hem.1 (hinj hem.2 hd hh)
    have hlt : weight d < weight e := lt_of_le_of_ne (hmin e hem.2) (Ne.symm hne)
    have hpow : weight e = weight d + 1 + (weight e - weight d - 1) := by omega
    calc
      p.coeff e * B^weight e = p.coeff e * B^(weight d+1+(weight e-weight d-1)) :=
        congrArg (fun n : Nat => p.coeff e * B^n) hpow
      _ = _ := by simp only [pow_add,pow_one]; ring
  have heq := Finset.sum_erase_add p.support
    (fun e => p.coeff e * B ^ weight e) hd
  rw [hrest,hz] at heq
  have hf : B ^ weight d * (p.coeff d + B*q) = 0 := by
    calc
      _ = B ^ weight d * (B*q) + p.coeff d * B ^ weight d := by ring
      _ = 0 := heq
  have hzero : p.coeff d + B*q = 0 :=
    (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ (by omega))
  exact (MvPolynomial.mem_support_iff.mp hd)
    (DonorPackedDigits.digit_zero B (p.coeff d) q hB
      (hb d hd).1 (hb d hd).2 hzero)

/-- Fixed order z,w,T,A. The widths are 14,6,11,10, respectively.
The lower corner may vary by scalar output. Source-coordinate exponents
are zero in every physical coefficient. -/
def key (d : E) : Nat := 1260*d 0 + 105*d 1 + d 2 + 15*d 3

def InBox (lo hi : Fin 6 → Nat) (d : E) : Prop :=
  ∀ i, lo i ≤ d i ∧ d i ≤ hi i

def WidthOK (lo hi : Fin 6 → Nat) : Prop :=
  hi 0 ≤ lo 0+10 ∧ hi 1 ≤ lo 1+11 ∧ hi 2 ≤ lo 2+14 ∧
    hi 3 ≤ lo 3+6 ∧ hi 4 ≤ lo 4 ∧ hi 5 ≤ lo 5

theorem key_injective_box (lo hi : Fin 6 → Nat) (hw : WidthOK lo hi)
    (d e : E) (hd : InBox lo hi d) (he : InBox lo hi e)
    (hk : key d = key e) : d = e := by
  rcases hw with ⟨h0,h1,h2,h3,h4,h5⟩
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2
  have d3 := hd 3; have d4 := hd 4; have d5 := hd 5
  have e0 := he 0; have e1 := he 1; have e2 := he 2
  have e3 := he 3; have e4 := he 4; have e5 := he 5
  unfold key at hk
  have hA : d 0 = e 0 := by omega
  have hT : d 1 = e 1 := by omega
  have hw' : d 3 = e 3 := by omega
  have hz : d 2 = e 2 := by omega
  ext i
  fin_cases i <;> first | exact hA | exact hT | exact hz | exact hw' | omega

def coordinates (B : ℤ) : Fin 6 → ℤ :=
  ![B^1260,B^105,B,B^15,1,1]

theorem monomial_eval_key (B : ℤ) (d : E) (c : ℤ) :
    MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B)
      (MvPolynomial.monomial d c) = c * B ^ key d := by
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
  · simp [coordinates,Fin.prod_univ_succ,key,pow_add,pow_mul] <;> ring
  · intro i
    exact pow_zero _

theorem zero_of_packed (p : P) (B : ℤ) (hB : 1 < B)
    (lo hi : Fin 6 → Nat) (hw : WidthOK lo hi)
    (hs : ∀ d ∈ p.support, InBox lo hi d)
    (hb : ∀ d ∈ p.support, |p.coeff d| < B)
    (hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B) p = 0) :
    p = 0 := by
  apply zero_of_weighted_sum p B hB key
  · intro a ha b hb' h
    exact key_injective_box lo hi hw a b (hs a ha) (hs b hb') h
  · intro d hd
    exact abs_lt.mp (hb d hd)
  · have he : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B) p =
        ∑ d ∈ p.support, p.coeff d * B^key d := by
      calc
        _ = MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B)
            (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) :=
          congrArg (MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B))
            (MvPolynomial.as_sum p)
        _ = _ := by simp only [map_sum,monomial_eval_key]
    exact he.symm.trans hz

end Brent.Paper2.Nonlinear.DonorPackedSoundness
