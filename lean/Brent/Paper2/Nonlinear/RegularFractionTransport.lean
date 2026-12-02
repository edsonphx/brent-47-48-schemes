import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-! Transport rational identities through a ring in which the required
denominators have unit images. A denominator need not be a unit in the
source ring: only its image in the target is used. This permits fixed
coefficient fractions to be combined with regular moving-root lifts.
The generic embedding detects equalities; a residue never proves a zero.
-/
namespace Brent.Paper2.Nonlinear.RegularFractionTransport

variable {R F S : Type*} [CommRing R] [Field F] [CommRing S]
variable (e : R →+* F) (f : R →+* S)

/-- A common numerator and denominator describe the generic value and
its transported value. Only the target denominator must be a unit. -/
def Compatible (x : F) (y : S) : Prop :=
  ∃ a b : R, IsUnit (f b) ∧ x * e b = e a ∧ y * f b = f a

theorem of_ring (a : R) : Compatible e f (e a) (f a) := by
  refine ⟨a, 1, ?_, ?_, ?_⟩ <;> simp

theorem zero : Compatible e f 0 0 := by
  simpa only [map_zero] using of_ring e f 0

theorem one : Compatible e f 1 1 := by
  simpa only [map_one] using of_ring e f 1

theorem add {x x' : F} {y y' : S}
    (h : Compatible e f x y) (h' : Compatible e f x' y') :
    Compatible e f (x + x') (y + y') := by
  obtain ⟨a, b, hb, hx, hy⟩ := h
  obtain ⟨c, d, hd, hx', hy'⟩ := h'
  refine ⟨a*d+c*b, b*d, ?_, ?_, ?_⟩
  · simpa only [map_mul] using hb.mul hd
  · simp only [map_mul, map_add]
    calc
      (x+x')*(e b*e d) = (x*e b)*e d+(x'*e d)*e b := by ring
      _ = e a*e d+e c*e b := by rw [hx, hx']
  · simp only [map_mul, map_add]
    calc
      (y+y')*(f b*f d) = (y*f b)*f d+(y'*f d)*f b := by ring
      _ = f a*f d+f c*f b := by rw [hy, hy']

theorem neg {x : F} {y : S} (h : Compatible e f x y) :
    Compatible e f (-x) (-y) := by
  obtain ⟨a, b, hb, hx, hy⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simpa only [neg_mul, map_neg] using congrArg Neg.neg hx
  · simpa only [neg_mul, map_neg] using congrArg Neg.neg hy

theorem sub {x x' : F} {y y' : S}
    (h : Compatible e f x y) (h' : Compatible e f x' y') :
    Compatible e f (x-x') (y-y') := by
  simpa only [sub_eq_add_neg] using add e f h (neg e f h')

theorem mul {x x' : F} {y y' : S}
    (h : Compatible e f x y) (h' : Compatible e f x' y') :
    Compatible e f (x*x') (y*y') := by
  obtain ⟨a, b, hb, hx, hy⟩ := h
  obtain ⟨c, d, hd, hx', hy'⟩ := h'
  refine ⟨a*c, b*d, ?_, ?_, ?_⟩
  · simpa only [map_mul] using hb.mul hd
  · simp only [map_mul]
    calc
      (x*x')*(e b*e d) = (x*e b)*(x'*e d) := by ring
      _ = e a*e c := by rw [hx, hx']
  · simp only [map_mul]
    calc
      (y*y')*(f b*f d) = (y*f b)*(y'*f d) := by ring
      _ = f a*f c := by rw [hy, hy']

theorem pow {x : F} {y : S} (h : Compatible e f x y) (n : ℕ) :
    Compatible e f (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one e f
  | succ n ih => simpa only [pow_succ] using mul e f ih h

/-- Generic zero implies target zero, even when the chosen denominator
has zero residue at a separate arithmetic mark. -/
theorem eq_zero (he : Function.Injective e) {y : S}
    (h : Compatible e f 0 y) : y=0 := by
  obtain ⟨a, b, hb, hx, hy⟩ := h
  have ha : a=0 := he (by simpa only [zero_mul, map_zero] using hx.symm)
  apply hb.mul_right_cancel
  simpa only [ha, map_zero, zero_mul] using hy

theorem eq_of_generic_eq (he : Function.Injective e)
    {x x' : F} {y y' : S} (h : Compatible e f x y)
    (h' : Compatible e f x' y') (hxx : x=x') : y=y' := by
  apply sub_eq_zero.mp
  apply eq_zero e f he
  simpa only [hxx, sub_self] using sub e f h h'

/-- Inversion is permitted precisely when the proposed target value
has an inverse. Its image is then determined without a field structure
on the target ring. -/
theorem inverse [Nontrivial S] (he : Function.Injective e)
    {x : F} {y z : S} (h : Compatible e f x y)
    (hy : IsUnit y) (hz : z*y=1) : Compatible e f x⁻¹ z := by
  have hx0 : x≠0 := by
    intro hx
    exact hy.ne_zero (eq_zero e f he (hx ▸ h))
  obtain ⟨a, b, hb, hx, hfy⟩ := h
  have ha : IsUnit (f a) := hfy ▸ hy.mul hb
  refine ⟨b, a, ha, ?_, ?_⟩
  · rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rw [← hfy, ← mul_assoc, hz, one_mul]

theorem sum {I : Type*} (s : Finset I) (x : I → F) (y : I → S)
    (h : ∀ i ∈ s, Compatible e f (x i) (y i)) :
    Compatible e f (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero e f
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add e f (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def MatrixCompatible {I J : Type*} (A : Matrix I J F) (B : Matrix I J S) : Prop :=
  ∀ i j, Compatible e f (A i j) (B i j)

theorem matrix_of_ring {I J : Type*} (A : Matrix I J R) :
    MatrixCompatible e f (A.map e) (A.map f) :=
  fun i j => of_ring e f (A i j)

theorem matrix_mul {I J H : Type*} [Fintype J]
    {A : Matrix I J F} {B : Matrix J H F}
    {A' : Matrix I J S} {B' : Matrix J H S}
    (hA : MatrixCompatible e f A A') (hB : MatrixCompatible e f B B') :
    MatrixCompatible e f (A*B) (A'*B') := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum e f Finset.univ _ _ (fun k _ => mul e f (hA i k) (hB k j))

/-- Exact matrix identities descend through the same denominators,
entry by entry. No characteristic assumption on the target is needed. -/
theorem matrix_eq (he : Function.Injective e) {I J : Type*}
    {A B : Matrix I J F} {A' B' : Matrix I J S}
    (hA : MatrixCompatible e f A A') (hB : MatrixCompatible e f B B')
    (hAB : A=B) : A'=B' := by
  apply Matrix.ext
  intro i j
  exact eq_of_generic_eq e f he (hA i j) (hB i j)
    (congrArg (fun M : Matrix I J F => M i j) hAB)

end Brent.Paper2.Nonlinear.RegularFractionTransport
