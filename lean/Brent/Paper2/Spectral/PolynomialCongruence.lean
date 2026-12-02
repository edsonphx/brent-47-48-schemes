import Brent.Paper2.Spectral.HenselStep
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Polynomial evaluation respects ideal congruences. Taylor's
square-zero identity is applied in the quotient, so no convergence
or division by integers is needed. -/
namespace Brent.Paper2.Spectral.PolynomialCongruence
open Polynomial

variable {R : Type*} [CommRing R]

theorem eval_sub_mem (I : Ideal R) (p : Polynomial R) (x y : R)
    (h : x-y ∈ I) : p.eval x-p.eval y ∈ I := by
  let q := Ideal.Quotient.mk I
  have hxy : q x=q y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (p.eval x-p.eval y)=0
  rw [map_sub,← Polynomial.eval_map_apply,← Polynomial.eval_map_apply,hxy,sub_self]

theorem eval_taylor_mod (I : Ideal R) (p : Polynomial R) (x e : R)
    (he : e*e∈I) :
    p.eval (x+e)-(p.eval x+p.derivative.eval x*e)∈I := by
  let q := Ideal.Quotient.mk I
  have he' : q e*q e=0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  have ht := SquareZeroTaylor.eval_taylor (p.map q) (q x) (q e) he'
  rw [Polynomial.derivative_map,Polynomial.eval_map_apply,
    Polynomial.eval_map_apply,← map_add,Polynomial.eval_map_apply] at ht
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (p.eval (x+e)-(p.eval x+p.derivative.eval x*e))=0
  rw [map_sub,map_add,map_mul,ht,sub_self]

/-- A Newton correction improves the residual modulo I whenever its
square vanishes modulo I, whether or not the square vanishes in R. -/
theorem corrected_mem (I : Ideal R) (p : Polynomial R) (x : R)
    (u : Rˣ) (hd : p.derivative.eval x=u)
    (he : HenselStep.correction p x u*HenselStep.correction p x u∈I) :
    p.eval (x+HenselStep.correction p x u)∈I := by
  have h := eval_taylor_mod I p x _ he
  have hz : p.eval x+p.derivative.eval x*HenselStep.correction p x u=0 := by
    rw [hd]
    unfold HenselStep.correction
    calc
      _ = p.eval x-p.eval x*((u : R)*(↑u⁻¹ : R)) := by ring
      _ = 0 := by simp
  rwa [hz,sub_zero] at h

end Brent.Paper2.Spectral.PolynomialCongruence
