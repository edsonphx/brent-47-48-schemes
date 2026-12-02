import Mathlib.Tactic
import Mathlib.Algebra.Field.Basic

/-! Exact quadratic graph arithmetic. All identities take place over a
commutative base ring and remain true after evaluation into any ring
where y^2 = delta. This avoids treating a sampled specialization as an
identity in the six-variable function field. Integrality of the actual
graph and nonvanishing of its denominators require separate certificates. -/
namespace Brent.Paper2.GraphAlgebra

variable {R : Type*} [CommRing R]

structure Pair (R : Type*) where
  even : R
  odd : R

def add (p q : Pair R) : Pair R := ⟨p.even+q.even,p.odd+q.odd⟩

def neg (p : Pair R) : Pair R := ⟨-p.even,-p.odd⟩

def mul (d : R) (p q : Pair R) : Pair R :=
  ⟨p.even*q.even+d*p.odd*q.odd,p.even*q.odd+p.odd*q.even⟩

def conj (p : Pair R) : Pair R := ⟨p.even,-p.odd⟩

def norm (d : R) (p : Pair R) : R := p.even^2-d*p.odd^2

def scale (r : R) (p : Pair R) : Pair R := ⟨r*p.even,r*p.odd⟩

section Evaluation
variable {S : Type*} [CommRing S] (f : R →+* S) (y : S)

def eval (p : Pair R) : S := f p.even+f p.odd*y

@[simp] theorem eval_add (p q : Pair R) :
    eval f y (add p q) = eval f y p+eval f y q := by
  simp [eval,add]
  ring

@[simp] theorem eval_neg (p : Pair R) :
    eval f y (neg p) = -eval f y p := by
  simp [eval,neg,add_comm]

@[simp] theorem eval_scale (r : R) (p : Pair R) :
    eval f y (scale r p) = f r*eval f y p := by
  simp [eval,scale]
  ring

theorem eval_mul (d : R) (hy : y*y=f d) (p q : Pair R) :
    eval f y (mul d p q) = eval f y p*eval f y q := by
  simp only [eval,mul,map_add,map_mul]
  rw [← hy]
  ring

theorem eval_norm (d : R) (hy : y*y=f d) (p : Pair R) :
    eval f y p*eval f y (conj p) = f (norm d p) := by
  simp only [eval,conj,norm,map_sub,map_pow,map_mul,map_neg]
  rw [← hy]
  ring

theorem eval_eq_of_coefficients (p q : Pair R)
    (he : p.even=q.even) (ho : p.odd=q.odd) :
    eval f y p = eval f y q := by
  simp only [eval,he,ho]

/-- Norm-based inverse, valid without explicitly introducing a square root
in the computation of a denominator. -/
theorem inverse_of_norm_unit (d : R) (hy : y*y=f d)
    (p : Pair R) (u : Sˣ) (hu : (u : S)=f (norm d p)) :
    eval f y p*((↑u⁻¹ : S)*eval f y (conj p)) = 1 := by
  calc
    _ = (↑u⁻¹ : S)*(eval f y p*eval f y (conj p)) := by ring
    _ = 1 := by rw [eval_norm f y d hy p,← hu]; simp

end Evaluation

section Field
variable {K : Type*} [Field K]

/-- Equality of two rational expressions is transported by a cleared
cross identity, with nonvanishing checked independently. -/
theorem rational_eq_of_cross (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a*d=c*b) : a/b=c/d := (div_eq_div_iff hb hd).mpr h

/-- Cancellation of a denominator-cleared zero is legitimate only after
the denominator has been certified nonzero in the chosen field. -/
theorem zero_of_cleared (a d : K) (hd : d ≠ 0)
    (h : d*a=0) : a=0 :=
  (mul_eq_zero.mp h).resolve_left hd

end Field

end Brent.Paper2.GraphAlgebra
