import Brent.Paper2.Spectral.PolynomialCongruence
import Brent.Formal.PowerSeriesAdic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! Newton iteration in the existing total-degree filtration. The
constant coefficient of the derivative is kept fixed throughout. -/
namespace Brent.Paper2.Spectral.AdicNewton
open Brent.Formal MvPowerSeries Polynomial

variable {σ k : Type*} [Field k] [Fintype σ]
abbrev Series (σ k : Type*) [CommRing k] := MvPowerSeries σ k

theorem constant_of_mem_pow {n : Nat} (hn : 1≤n) {x : Series σ k}
    (hx : x∈mX σ k^n) : constantCoeff x=0 := by
  have h := lowZero_of_mem_pow n hx 0 (by simp; omega)
  simpa [coeff_zero_eq_constantCoeff_apply] using h

theorem derivative_constant (p : Polynomial (Series σ k)) (x y : Series σ k)
    (h : constantCoeff x=constantCoeff y) :
    constantCoeff (p.derivative.eval x)=constantCoeff (p.derivative.eval y) := by
  rw [← Polynomial.eval_map_apply,← Polynomial.eval_map_apply,h]

theorem derivative_isUnit (p : Polynomial (Series σ k)) (x y : Series σ k)
    (h : constantCoeff x=constantCoeff y)
    (hu : IsUnit (p.derivative.eval y)) : IsUnit (p.derivative.eval x) := by
  apply isUnit_iff_constantCoeff.mpr
  rw [derivative_constant p x y h]
  exact isUnit_iff_constantCoeff.mp hu

structure Approx (p : Polynomial (Series σ k)) (a : Series σ k) (n : Nat) where
  val : Series σ k
  marked : constantCoeff val=constantCoeff a
  residual : p.eval val∈mX σ k^(n+1)

noncomputable def advance (p : Polynomial (Series σ k)) (a : Series σ k)
    (hu : IsUnit (p.derivative.eval a)) (n : Nat) (x : Approx p a n) :
    Approx p a (n+1) := by
  classical
  let h := derivative_isUnit p x.val a x.marked hu
  let u := h.unit
  have heq : (u : Series σ k)=p.derivative.eval x.val := h.unit_spec
  let e := HenselStep.correction p x.val u
  have he : e∈mX σ k^(n+1) :=
    HenselStep.correction_mem _ p x.val u x.residual
  have hs : e*e∈mX σ k^(n+1+1) := by
    have hh := Ideal.mul_mem_mul he he
    rw [← pow_add] at hh
    exact Ideal.pow_le_pow_right (by omega) hh
  refine ⟨x.val+e,?_,?_⟩
  · rw [map_add,constant_of_mem_pow (by omega) he,add_zero,x.marked]
  · exact PolynomialCongruence.corrected_mem _ p x.val u heq.symm hs

/-- The change at step n lies in the (n+1)-st filtration ideal. -/
theorem advance_difference (p : Polynomial (Series σ k)) (a : Series σ k)
    (hu : IsUnit (p.derivative.eval a)) (n : Nat) (x : Approx p a n) :
    (advance p a hu n x).val-x.val∈mX σ k^(n+1) := by
  classical
  change x.val+HenselStep.correction p x.val
    (derivative_isUnit p x.val a x.marked hu).unit-x.val∈mX σ k^(n+1)
  rw [add_sub_cancel_left]
  exact HenselStep.correction_mem _ p x.val _ x.residual

noncomputable def approximations (p : Polynomial (Series σ k)) (a : Series σ k)
    (h0 : p.eval a∈mX σ k) (hu : IsUnit (p.derivative.eval a)) :
    (n : Nat) → Approx p a n
  | 0 => ⟨a,rfl,by simpa using h0⟩
  | n+1 => advance p a hu n (approximations p a h0 hu n)

end Brent.Paper2.Spectral.AdicNewton
