import Brent.Tensor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Denominator-cleared, low-memory certificates for the actual rational
Paper 2 families. Coefficients are ordered from constant term upward.
All arithmetic checks are integer list operations; the evaluation lemmas
below transfer them to the original ordered Brent equations. -/
namespace Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

abbrev Coeffs := List ℤ
abbrev Entry := Fin 4 × Fin 4

def eval {K : Type*} [CommRing K] (t : K) : Coeffs → K
  | [] => 0
  | a :: p => (a : K) + t * eval t p

def add : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : ℤ) : Coeffs → Coeffs
  | [] => []
  | b :: q => (a * b) :: scale a q

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => add (scale a (b :: q)) (0 :: mul p (b :: q))

def zeroCoeffs : Coeffs → Bool
  | [] => true
  | a :: p => decide (a = 0) && zeroCoeffs p

section Evaluation
variable {K : Type*} [CommRing K]

theorem eval_add (t : K) (p q : Coeffs) :
    eval t (add p q) = eval t p + eval t q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q =>
      simp only [add, eval, Int.cast_add, ih]
      ring

theorem eval_scale (t : K) (a : ℤ) (q : Coeffs) :
    eval t (scale a q) = (a : K) * eval t q := by
  induction q with
  | nil => simp [scale, eval]
  | cons b q ih =>
    simp only [scale, eval, Int.cast_mul, ih]
    ring

theorem eval_mul (t : K) (p q : Coeffs) :
    eval t (mul p q) = eval t p * eval t q := by
  induction p generalizing q with
  | nil => simp [mul, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [mul, eval]
    | cons b q =>
      simp only [mul, eval_add, eval_scale, eval, Int.cast_zero, ih]
      ring

theorem eval_zero (t : K) (p : Coeffs) (h : zeroCoeffs p = true) :
    eval t p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have h' : a = 0 ∧ zeroCoeffs p = true := by
      simpa [zeroCoeffs] using h
    simp [eval, h'.1, ih h'.2]

/-- Recursion on the summand count, avoiding a materialized 4096 by 2304
matrix. Zero factors are empty coefficient lists. -/
def contract : (n : ℕ) → (Fin n → Coeffs) → (Fin n → Coeffs) →
    (Fin n → Coeffs) → Coeffs
  | 0, _, _, _ => []
  | n + 1, a, b, c =>
    add (mul (mul (a 0) (b 0)) (c 0))
      (contract n (fun s => a s.succ) (fun s => b s.succ) (fun s => c s.succ))

theorem eval_contract (t : K) (n : ℕ) (a b c : Fin n → Coeffs) :
    eval t (contract n a b c) =
      ∑ s : Fin n, eval t (a s) * eval t (b s) * eval t (c s) := by
  induction n with
  | zero => simp [contract, eval]
  | succ n ih => simp [contract, eval_add, eval_mul, Fin.sum_univ_succ, ih]
end Evaluation

/-- Each row is indexed by the original ordered summand and original
row-major matrix entry, with output in non-transposed Brent order. -/
structure Family where
  den : Coeffs
  u : Entry → Fin 48 → Coeffs
  v : Entry → Fin 48 → Coeffs
  w : Entry → Fin 48 → Coeffs

def targetCoeffs (f : Family) (a b c : Entry) : Coeffs :=
  if a.2 = b.1 ∧ a.1 = c.1 ∧ b.2 = c.2 then
    mul (mul f.den f.den) f.den else []

def residual (f : Family) (a b c : Entry) : Coeffs :=
  add (contract 48 (f.u a) (f.v b) (f.w c))
      (scale (-1) (targetCoeffs f a b c))

def check (f : Family) (a b c : Entry) : Bool :=
  zeroCoeffs (residual f a b c)

theorem eval_target {K : Type*} [CommRing K] (t : K) (f : Family) (a b c : Entry) :
    eval t (targetCoeffs f a b c) =
      (eval t f.den)^3 * Brent.matrixMultiplicationEntry K a b c := by
  unfold targetCoeffs
  split_ifs with h
  · simp [eval_mul, Brent.matrixMultiplicationEntry, h, pow_succ]
  · simp [eval, Brent.matrixMultiplicationEntry, h]

/-- Coefficient comparison implies the polynomial identity at every
parameter in every commutative coefficient ring. No interpolation
hypothesis or numerical sampling is used by this implication. -/
theorem numerator_identity {K : Type*} [CommRing K] (t : K) (f : Family)
    (h : ∀ a b c : Entry, check f a b c = true) (a b c : Entry) :
    (∑ s : Fin 48, eval t (f.u a s) * eval t (f.v b s) * eval t (f.w c s)) =
      (eval t f.den)^3 * Brent.matrixMultiplicationEntry K a b c := by
  have hz := eval_zero t (residual f a b c) (h a b c)
  simp only [residual, eval_add, eval_contract, eval_scale, eval_target,
    Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

def point {K : Type*} [Field K] (f : Family) (t : K) :
    Brent.Decomposition K (Fin 4) (Fin 48) where
  u s a := eval t (f.u a s) / eval t f.den
  v s a := eval t (f.v a s) / eval t f.den
  w s a := eval t (f.w a s) / eval t f.den

theorem solves_of_checks {K : Type*} [Field K] (f : Family) (t : K)
    (h : ∀ a b c : Entry, check f a b c = true)
    (hd : eval t f.den ≠ 0) : (point f t).Solves := by
  intro a b c
  calc
    (point f t).entry a b c =
      (∑ s : Fin 48, eval t (f.u a s) * eval t (f.v b s) *
        eval t (f.w c s)) / (eval t f.den)^3 := by
          unfold Brent.Decomposition.entry point
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s hs
          field_simp [hd] <;> ring
    _ = Brent.matrixMultiplicationEntry K a b c := by
      rw [numerator_identity t f h]
      field_simp [hd]

end Brent.Paper2.Early.RationalFamilies
