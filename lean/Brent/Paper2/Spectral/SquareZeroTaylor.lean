import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Exact first-order Taylor identity in an arbitrary commutative ring
for square-zero increments. This is a reusable algebraic ingredient
for lifting simple ordered roots, not a convergence assertion. -/
namespace Brent.Paper2.Spectral.SquareZeroTaylor
open Polynomial

variable {R : Type*} [CommRing R]

theorem pow_succ_taylor (x e : R) (he : e*e=0) (n : Nat) :
    (x+e)^(n+1) = x^(n+1)+(↑(n+1) : R)*x^n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (x+e)^(n+1+1) =
          (x^(n+1)+(↑(n+1) : R)*x^n*e)*(x+e) := by
        rw [pow_succ (x+e) (n+1),ih]
      _ = x^(n+1+1)+(↑(n+1+1) : R)*x^(n+1)*e+
          (↑(n+1) : R)*x^n*(e*e) := by
        simp only [pow_succ,Nat.cast_succ]
        ring
      _ = _ := by simp [he]

theorem pow_taylor (x e : R) (he : e*e=0) (n : Nat) :
    (x+e)^n = x^n+(↑n : R)*x^(n-1)*e := by
  cases n with
  | zero => simp
  | succ n =>
    simpa [Nat.succ_eq_add_one] using pow_succ_taylor x e he n

theorem eval_taylor (p : Polynomial R) (x e : R) (he : e*e=0) :
    p.eval (x+e) = p.eval x + p.derivative.eval x*e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Polynomial.derivative_add,hp,hq]
    ring
  | monomial n a =>
    simp only [Polynomial.eval_monomial,Polynomial.derivative_monomial,
      pow_taylor x e he n]
    ring

end Brent.Paper2.Spectral.SquareZeroTaylor
