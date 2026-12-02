import Brent.Paper2.Spectral.AdicNewton

/-! All-orders simple-root existence over the actual formal-series
ring, using the coefficientwise completeness already proved in
Brent.Formal.PowerSeriesAdic. -/
namespace Brent.Paper2.Spectral.AdicRoot
open Brent.Formal MvPowerSeries Polynomial AdicNewton

variable {σ k : Type*} [Field k] [Fintype σ]

theorem zero_of_all_powers (x : Series σ k)
    (h : ∀ n, x∈mX σ k^n) : x=0 := by
  apply MvPowerSeries.ext
  intro m
  have hm := lowZero_of_mem_pow (m.degree+1) (h (m.degree+1)) m (by omega)
  simpa using hm

theorem exists_root (p : Polynomial (Series σ k)) (a : Series σ k)
    (h0 : p.eval a∈mX σ k) (hu : IsUnit (p.derivative.eval a)) :
    ∃ x, p.eval x=0 ∧ constantCoeff x=constantCoeff a := by
  let F : Nat → Series σ k := fun n => (approximations p a h0 hu n).val
  have hF : ∀ n, F (n+1)-F n∈mX σ k^n := by
    intro n
    have hh := advance_difference p a hu n (approximations p a h0 hu n)
    exact Ideal.pow_le_pow_right (Nat.le_succ n) hh
  obtain ⟨x,hx⟩ := exists_limit F hF
  refine ⟨x,zero_of_all_powers (p.eval x) ?_,?_⟩
  · intro n
    have hd := PolynomialCongruence.eval_sub_mem (mX σ k^n) p x (F n) (hx n)
    have hr : p.eval (F n)∈mX σ k^n :=
      Ideal.pow_le_pow_right (Nat.le_succ n) (approximations p a h0 hu n).residual
    have hh := add_mem hd hr
    simpa only [sub_add_cancel] using hh
  · have hh := constant_of_mem_pow (n:=1) (by decide) (hx 1)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.trans (approximations p a h0 hu 1).marked

/-- The residual condition follows directly from the marked value
when the polynomial is evaluated at the constant lift. -/
theorem residual_mem_of_constant_zero (p : Polynomial (Series σ k)) (a : Series σ k)
    (h : constantCoeff (p.eval a)=0) : p.eval a∈mX σ k := by
  rw [← pow_one (mX σ k)]
  apply mem_pow_of_lowZero 1
  intro m hm
  have hz : m=0 := by
    apply Finsupp.ext
    intro i
    have hi := Finsupp.le_degree i m
    simp only [Finsupp.zero_apply]
    omega
  rw [hz,coeff_zero_eq_constantCoeff_apply,h]

theorem lift_simple_root (p : Polynomial (Series σ k)) (a : Series σ k)
    (h : constantCoeff (p.eval a)=0)
    (hd : IsUnit (constantCoeff (p.derivative.eval a))) :
    ∃ x, p.eval x=0 ∧ constantCoeff x=constantCoeff a :=
  exists_root p a (residual_mem_of_constant_zero p a h)
    (isUnit_iff_constantCoeff.mpr hd)

end Brent.Paper2.Spectral.AdicRoot
