import Brent.Paper2.Residual.RationalReduction
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-! Arithmetic transport for the original denominator-safe rational reduction.
The admissible rationals form a subring, and the existing reduction is a ring
homomorphism only on that subring. Matrix products and powers therefore need
denominator checks on their inputs rather than independent output replays. -/
namespace Brent.Paper2.Residual.RationalReduction
open scoped BigOperators

variable {p : Nat} [Fact (Nat.Prime p)]

private theorem natCast_ne_zero_of_dvd {a b : Nat}
    (hab : a ∣ b) (hb : (b : ZMod p) ≠ 0) : (a : ZMod p) ≠ 0 := by
  rcases hab with ⟨c, hc⟩
  intro ha
  apply hb
  rw [hc, Nat.cast_mul, ha, zero_mul]

theorem good_zero : good (p := p) 0 := by simp [good]
theorem good_one : good (p := p) 1 := by simp [good]

theorem good_add {a b : Rat} (ha : good (p := p) a) (hb : good (p := p) b) :
    good (p := p) (a + b) := by
  apply natCast_ne_zero_of_dvd (Rat.add_den_dvd a b)
  simpa only [Nat.cast_mul] using mul_ne_zero ha hb

theorem good_mul {a b : Rat} (ha : good (p := p) a) (hb : good (p := p) b) :
    good (p := p) (a * b) := by
  apply natCast_ne_zero_of_dvd (Rat.mul_den_dvd a b)
  simpa only [Nat.cast_mul] using mul_ne_zero ha hb

theorem good_neg {a : Rat} (ha : good (p := p) a) : good (p := p) (-a) := by
  simpa only [good, Rat.neg_den] using ha

/-- Exactly the original good-denominator predicate, with its ring closure. -/
def goodSubring (p : Nat) [Fact (Nat.Prime p)] : Subring Rat where
  carrier := good (p := p)
  zero_mem' := good_zero
  one_mem' := good_one
  add_mem' := fun ha hb => good_add ha hb
  mul_mem' := fun ha hb => good_mul ha hb
  neg_mem' := fun ha => good_neg ha

theorem red_eq_ratCast (a : Rat) : red (p := p) a = (a : ZMod p) :=
  (Rat.cast_def a).symm

theorem red_zero : red (p := p) 0 = 0 := by
  rw [red_eq_ratCast, Rat.cast_zero]

theorem red_one : red (p := p) 1 = 1 := by
  rw [red_eq_ratCast, Rat.cast_one]

theorem red_add {a b : Rat} (ha : good (p := p) a) (hb : good (p := p) b) :
    red (p := p) (a + b) = red (p := p) a + red (p := p) b := by
  simp only [red_eq_ratCast]
  exact Rat.cast_add_of_ne_zero ha hb

theorem red_mul {a b : Rat} (ha : good (p := p) a) (hb : good (p := p) b) :
    red (p := p) (a * b) = red (p := p) a * red (p := p) b := by
  simp only [red_eq_ratCast]
  exact Rat.cast_mul_of_ne_zero ha hb

/-- The existing reduction is a ring homomorphism on its exact admissible domain. -/
def reductionHom (p : Nat) [Fact (Nat.Prime p)] : goodSubring p →+* ZMod p where
  toFun a := red a.val
  map_zero' := red_zero
  map_one' := red_one
  map_add' a b := red_add a.property b.property
  map_mul' a b := red_mul a.property b.property

theorem good_sum {ι : Type*} (s : Finset ι) (f : ι → Rat)
    (h : ∀ i ∈ s, good (p := p) (f i)) : good (p := p) (∑ i ∈ s, f i) :=
  (goodSubring p).sum_mem h

theorem red_sum {ι : Type*} (s : Finset ι) (f : ι → Rat)
    (h : ∀ i ∈ s, good (p := p) (f i)) :
    red (p := p) (∑ i ∈ s, f i) = ∑ i ∈ s, red (p := p) (f i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty, red_zero]
  | @insert i s hi ih =>
    intro h
    have hi' : good (p := p) (f i) := h i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, good (p := p) (f j) :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      red_add hi' (good_sum s f hs), ih hs]

theorem good_matrix_mul {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ Rat) (B : Matrix κ ν Rat)
    (hA : ∀ i k, good (p := p) (A i k)) (hB : ∀ k j, good (p := p) (B k j)) :
    ∀ i j, good (p := p) ((A * B) i j) := by
  intro i j
  change good (p := p) (∑ k : κ, A i k * B k j)
  exact good_sum Finset.univ _ (fun k _ => good_mul (hA i k) (hB k j))

theorem red_matrix_mul {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ Rat) (B : Matrix κ ν Rat)
    (hA : ∀ i k, good (p := p) (A i k)) (hB : ∀ k j, good (p := p) (B k j)) :
    (A * B).map (red (p := p)) = A.map (red (p := p)) * B.map (red (p := p)) := by
  apply Matrix.ext
  intro i j
  change red (p := p) (∑ k : κ, A i k * B k j) =
    ∑ k : κ, red (p := p) (A i k) * red (p := p) (B k j)
  rw [red_sum Finset.univ _ (fun k _ => good_mul (hA i k) (hB k j))]
  exact Finset.sum_congr rfl (fun k _ => red_mul (hA i k) (hB k j))

theorem good_matrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Rat) (hA : ∀ i j, good (p := p) (A i j)) (n : Nat) :
    ∀ i j, good (p := p) ((A ^ n) i j) := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j
    · simpa only [pow_zero, Matrix.one_apply, if_pos h] using good_one (p := p)
    · simpa only [pow_zero, Matrix.one_apply, if_neg h] using good_zero (p := p)
  | succ n ih =>
    rw [pow_succ]
    exact good_matrix_mul (A ^ n) A ih hA

theorem red_matrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Rat) (hA : ∀ i j, good (p := p) (A i j)) (n : Nat) :
    (A ^ n).map (red (p := p)) = (A.map (red (p := p))) ^ n := by
  induction n with
  | zero =>
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · simp only [pow_zero, Matrix.map_apply, Matrix.one_apply, if_pos h, red_one]
    · simp only [pow_zero, Matrix.map_apply, Matrix.one_apply, if_neg h, red_zero]
  | succ n ih =>
    rw [pow_succ, red_matrix_mul (A ^ n) A (good_matrix_pow A hA n) hA,
      ih, pow_succ]

end Brent.Paper2.Residual.RationalReduction
