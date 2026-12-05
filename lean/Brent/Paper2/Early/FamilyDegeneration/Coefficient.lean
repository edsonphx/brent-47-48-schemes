import Brent.Paper2.Early.RationalFamilies.Coefficient
import Mathlib.Tactic

/-! Integer polynomial soundness shared by the rational-family certificates.
No evaluation oracle or native decision procedure is used. -/
namespace Brent.Paper2.Early.FamilyDegeneration
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

def monomial : ℕ → ℤ → Coeffs
  | 0, c => [c]
  | k+1, c => 0 :: monomial k c

theorem eval_monomial {K : Type*} [CommRing K] (t : K) (k : ℕ) (c : ℤ) :
    eval t (monomial k c) = (c : K) * t^k := by
  induction k with
  | zero => simp [monomial, eval]
  | succ k ih =>
    simp only [monomial, eval, Int.cast_zero, zero_add, ih, pow_succ]
    ring

def sub (p q : Coeffs) : Coeffs := add p (scale (-1) q)

theorem eval_sub {K : Type*} [CommRing K] (t : K) (p q : Coeffs) :
    eval t (sub p q) = eval t p - eval t q := by
  simp [sub, eval_add, eval_scale, sub_eq_add_neg]

def equalCheck (p q : Coeffs) : Bool := zeroCoeffs (sub p q)

theorem equal_sound {K : Type*} [CommRing K] (t : K) (p q : Coeffs)
    (h : equalCheck p q = true) : eval t p = eval t q := by
  exact sub_eq_zero.mp (by simpa only [eval_sub] using eval_zero t (sub p q) h)

def sumCoeffs : (n : ℕ) → (Fin n → Coeffs) → Coeffs
  | 0, _ => []
  | n+1, f => add (f 0) (sumCoeffs n (fun i => f i.succ))

theorem eval_sumCoeffs {K : Type*} [CommRing K] (t : K) (n : ℕ) (f : Fin n → Coeffs) :
    eval t (sumCoeffs n f) = ∑ i, eval t (f i) := by
  induction n with
  | zero => simp [sumCoeffs, eval]
  | succ n ih => simp [sumCoeffs, eval_add, Fin.sum_univ_succ, ih]

def factor (f : Family) (m : Fin 3) (a : Entry) (s : Fin 48) : Coeffs :=
  if m = 0 then f.u a s else if m = 1 then f.v a s else f.w a s

def cyclicFactor (f : Family) (m : Fin 3) (i j : Fin 4) (s : Fin 48) : Coeffs :=
  factor f m (if m = 2 then (j,i) else (i,j)) s

def cyclicPoint {K : Type*} [Field K] (f : Family) (t : K)
    (s : Fin 48) (m : Fin 3) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => eval t (cyclicFactor f m i j s) / eval t f.den

theorem cyclicPoint_zero {K : Type*} [Field K] (f : Family) (t : K) (s : Fin 48)
    (i j : Fin 4) : cyclicPoint f t s 0 i j = (point f t).u s (i,j) := rfl
theorem cyclicPoint_one {K : Type*} [Field K] (f : Family) (t : K) (s : Fin 48)
    (i j : Fin 4) : cyclicPoint f t s 1 i j = (point f t).v s (i,j) := rfl
theorem cyclicPoint_two {K : Type*} [Field K] (f : Family) (t : K) (s : Fin 48)
    (i j : Fin 4) : cyclicPoint f t s 2 i j = (point f t).w s (j,i) := rfl

abbrev PMat := Fin 4 → Fin 4 → Coeffs

def pMul (A B : PMat) : PMat :=
  fun i j => sumCoeffs 4 (fun k => mul (A i k) (B k j))

def pTrace (A : PMat) : Coeffs := sumCoeffs 4 (fun i => A i i)

def pEval {K : Type*} [CommRing K] (t : K) (A : PMat) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => eval t (A i j)

theorem pEval_mul {K : Type*} [CommRing K] (t : K) (A B : PMat) :
    pEval t (pMul A B) = pEval t A * pEval t B := by
  ext i j
  simp [pEval, pMul, eval_sumCoeffs, eval_mul, Matrix.mul_apply]

theorem pEval_trace {K : Type*} [CommRing K] (t : K) (A : PMat) :
    eval t (pTrace A) = Matrix.trace (pEval t A) := by
  simp [pTrace, pEval, eval_sumCoeffs, Matrix.trace, Matrix.diag]

def loopNum (f : Family) (s : Fin 48) (m : Fin 3) : PMat :=
  pMul (pMul (fun i j => cyclicFactor f m i j s)
    (fun i j => cyclicFactor f (m+1) i j s))
    (fun i j => cyclicFactor f (m+1+1) i j s)

theorem numerator_matrix {K : Type*} [Field K] (f : Family) (t : K)
    (s : Fin 48) (m : Fin 3) (hd : eval t f.den ≠ 0) :
    pEval t (fun i j => cyclicFactor f m i j s) =
      eval t f.den • cyclicPoint f t s m := by
  ext i j
  simp only [pEval, Matrix.smul_apply, smul_eq_mul, cyclicPoint]
  field_simp

def cycleLoop {K : Type*} [Field K] (f : Family) (t : K) (s : Fin 48) (m : Fin 3) :
    Matrix (Fin 4) (Fin 4) K :=
  cyclicPoint f t s m * cyclicPoint f t s (m+1) * cyclicPoint f t s (m+1+1)

theorem loopNum_eval {K : Type*} [Field K] (f : Family) (t : K)
    (s : Fin 48) (m : Fin 3) (hd : eval t f.den ≠ 0) :
    pEval t (loopNum f s m) = (eval t f.den)^3 • cycleLoop f t s m := by
  simp only [loopNum, pEval_mul, numerator_matrix f t _ _ hd,
    cycleLoop, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

theorem trace_smul' {K : Type*} [Field K] (c : K) (A : Matrix (Fin 4) (Fin 4) K) :
    Matrix.trace (c • A) = c * Matrix.trace A := by
  simp [Matrix.trace, Matrix.diag, Matrix.smul_apply, Finset.mul_sum]

theorem traceNum_eval {K : Type*} [Field K] (f : Family) (t : K)
    (s : Fin 48) (m : Fin 3) (hd : eval t f.den ≠ 0) :
    eval t (pTrace (loopNum f s m)) =
      (eval t f.den)^3 * Matrix.trace (cycleLoop f t s m) := by
  rw [pEval_trace, loopNum_eval f t s m hd, trace_smul']

theorem pairNum_eval {K : Type*} [Field K] (f : Family) (t : K)
    (s r : Fin 48) (m : Fin 3) (hd : eval t f.den ≠ 0) :
    eval t (pTrace (pMul (loopNum f s m) (loopNum f r m))) =
      (eval t f.den)^6 * Matrix.trace (cycleLoop f t s m * cycleLoop f t r m) := by
  rw [pEval_trace, pEval_mul, loopNum_eval f t s m hd, loopNum_eval f t r m hd]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul']
  ring

end Brent.Paper2.Early.FamilyDegeneration
