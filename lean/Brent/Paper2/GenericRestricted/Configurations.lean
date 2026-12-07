import Brent.Paper2.Early.RationalFamilies.Chart1Data
import Brent.Paper2.Early.RationalFamilies.Chart2Data
import Brent.Paper2.Early.RationalFamilies.Chart3Data
import Brent.Paper2.Early.RationalFamilies.Chart4Data
import Brent.Paper2.Jacobian
import Brent.EmbeddingDimension
import Brent.FamilyTangents
import Brent.Census.Minors
import Brent.Paper2.Residual.ModularMinor
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Item 24: the twelve ordered off-diagonal restrictions of the four
stored curves at D(2). All indexing is in the original ordered factors
(verification/families.py and verification/dps48_superposition.py).
The numerator point uses RATIONAL_FAMILIES's common integer denominator, including
the factor-scale 16. No map from Q to F_101 is used. -/
namespace Brent.Paper2.GenericRestricted
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

abbrev V := Variable (Fin 4) (Fin 12)
abbrev E := EquationIndex (Fin 4)

def chart (j : Fin 4) : Family :=
  ![Chart1.family, Chart2.family, Chart3.family, Chart4.family] j

/-- Zero-based versions of the four ordered supports. -/
def support (i : Fin 4) : Fin 12 → Fin 48 :=
  ![![3,16,33,39,8,24,27,34,11,18,21,31],
    ![3,16,33,39,8,24,27,34,14,37,43,47],
    ![3,16,33,39,11,18,21,31,14,37,43,47],
    ![8,24,27,34,11,18,21,31,14,37,43,47]] i

theorem support_injective (i : Fin 4) : Function.Injective (support i) := by
  fin_cases i <;> decide +kernel

def restrict {R : Type*} (i : Fin 4) (p : Decomposition R (Fin 4) (Fin 48)) :
    Decomposition R (Fin 4) (Fin 12) where
  u s a := p.u (support i s) a
  v s a := p.v (support i s) a
  w s a := p.w (support i s) a

def restrictedPoint {K : Type*} [Field K] (i j : Fin 4) (t : K) :
    Decomposition K (Fin 4) (Fin 12) :=
  restrict i (point (chart j) t)

def numerator {R : Type*} [CommRing R] (i j : Fin 4) (t : R) :
    Decomposition R (Fin 4) (Fin 12) where
  u s a := eval t ((chart j).u a (support i s))
  v s a := eval t ((chart j).v a (support i s))
  w s a := eval t ((chart j).w a (support i s))

/-- Transpose of the actual restricted Jacobian. Rows are the 576
moving coordinates; columns are the 4096 original Brent equations. -/
def jac {R : Type*} [CommRing R] (p : Decomposition R (Fin 4) (Fin 12)) :
    Matrix (Fin 576) (Fin 4096) R :=
  fun x e =>
    let v := (variableNumber 12).symm x
    let abc := equationNumber.symm e
    p.jacobianColumn v abc.1 abc.2.1 abc.2.2

def minor {R : Type*} [CommRing R] (i j : Fin 4) (t : R)
    (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096) :
    Matrix (Fin 552) (Fin 552) R :=
  (jac (numerator i j t)).submatrix cols eqs

theorem eval_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (a : Coeffs) :
    f (eval t a) = eval (f t) a := by
  induction a with
  | nil => simp [eval]
  | cons a p ih => simp [eval, ih]

theorem numerator_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : Fin 4) (t : R) :
    (numerator i j t).map f = numerator i j (f t) := by
  simp only [Decomposition.map,numerator,Decomposition.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> funext s a
  · exact eval_map f t ((chart j).u a (support i s))
  · exact eval_map f t ((chart j).v a (support i s))
  · exact eval_map f t ((chart j).w a (support i s))

theorem minor_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : Fin 4) (t : R)
    (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096) :
    (minor i j t cols eqs).map f = minor i j (f t) cols eqs := by
  ext x e
  simp only [minor, Matrix.map_apply, Matrix.submatrix_apply, jac]
  rw [← Decomposition.jacobianColumn_map, numerator_map]

theorem minor_int_ne_zero (i j : Fin 4)
    (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096)
    (h : (minor i j (1 : ZMod 101) cols eqs).det ≠ 0) :
    (minor i j (1 : Int) cols eqs).det ≠ 0 := by
  apply Residual.ModularMinor.det_int_ne_zero_of_modular (p := 101)
  simpa only [minor_map, map_one] using h

theorem minor_charZero_ne_zero_at_one {K : Type*} [Field K] [CharZero K]
    (i j : Fin 4) (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096)
    (h : (minor i j (1 : ZMod 101) cols eqs).det ≠ 0) :
    (minor i j (1 : K) cols eqs).det ≠ 0 := by
  have hz := minor_int_ne_zero i j cols eqs h
  have hm := (Int.castRingHom K).map_det (minor i j (1 : Int) cols eqs)
  rw [minor_map, map_one] at hm
  rw [← hm]
  exact_mod_cast hz

/-- The actual numerator minor is a polynomial, not an interpolated
sample determinant. -/
noncomputable def minorPolynomial {K : Type*} [Field K] (i j : Fin 4)
    (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096) : Polynomial K :=
  (minor i j (Polynomial.X : Polynomial K) cols eqs).det

theorem eval_minorPolynomial {K : Type*} [Field K] (i j : Fin 4)
    (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096) (t : K) :
    (minorPolynomial i j cols eqs).eval t = (minor i j t cols eqs).det := by
  change Polynomial.evalRingHom t (minorPolynomial i j cols eqs) = _
  unfold minorPolynomial
  rw [RingHom.map_det, RingHom.mapMatrix_apply, minor_map]
  simp

theorem minorPolynomial_ne_zero {K : Type*} [Field K] [CharZero K]
    (i j : Fin 4) (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096)
    (h : (minor i j (1 : ZMod 101) cols eqs).det ≠ 0) :
    (minorPolynomial (K := K) i j cols eqs) ≠ 0 := by
  intro hz
  have he := eval_minorPolynomial (K := K) i j cols eqs 1
  rw [hz, Polynomial.eval_zero] at he
  exact minor_charZero_ne_zero_at_one i j cols eqs h he.symm

theorem numerator_rank_ge {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (cols : Fin 552 → Fin 576) (eqs : Fin 552 → Fin 4096)
    (h : (minor i j t cols eqs).det ≠ 0) :
    552 ≤ (jac (numerator i j t)).rank := by
  by_contra hn
  exact h (Census.Minors.det_submatrix_eq_zero _ cols eqs (by omega))

end Brent.Paper2.GenericRestricted
