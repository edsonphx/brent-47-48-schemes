import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

/-! A simple zero of a polynomial prevents it from being a rational
square, even after arbitrary extension of the coefficient field.
This elementary argument uses reduced fractions and avoids computing
a generic quartic discriminant. -/
namespace Brent.Paper2.Graph

open Polynomial
variable {K : Type*} [Field K]

theorem no_reduced_square (q p r : Polynomial K)
    (hq : q.eval 0 ≠ 0) (hc : IsCoprime p r) :
    p^2 ≠ X*q*r^2 := by
  intro h
  have hp0 : p.eval 0 = 0 := by
    have he := congrArg (Polynomial.eval (0 : K)) h
    simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at he
    exact pow_eq_zero he
  have hpX : X ∣ p := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact hp0
  obtain ⟨b,hb⟩ := hpX
  have hcancel : X*(X*b^2) = X*(q*r^2) := by
    calc
      _ = p^2 := by rw [hb]; ring
      _ = _ := by rw [h]; ring
  have h' := mul_left_cancel₀ (Polynomial.X_ne_zero (R := K)) hcancel
  have hr0 : r.eval 0 = 0 := by
    have he := congrArg (Polynomial.eval (0 : K)) h'
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, zero_mul] at he
    exact pow_eq_zero ((mul_eq_zero.mp he.symm).resolve_left hq)
  obtain ⟨u,v,huv⟩ := hc
  have hz := congrArg (Polynomial.eval (0 : K)) huv
  simp [hp0,hr0] at hz

end Brent.Paper2.Graph
