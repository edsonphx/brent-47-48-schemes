import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! Formal integration in characteristic zero. The derivative and
integration identities are coefficientwise, with no analytic
convergence hypothesis. -/
namespace Brent.Paper2.Ambient.SeriesIntegral
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

noncomputable def integrate (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | m+1 => coeff m f / ((m+1 : Nat) : K)

@[simp] theorem coeff_zero_integrate (f : PowerSeries K) :
    coeff 0 (integrate f)=0 := by simp [integrate,PowerSeries.coeff_mk]

@[simp] theorem coeff_succ_integrate (f : PowerSeries K) (n : Nat) :
    coeff (n+1) (integrate f)=coeff n f/((n+1 : Nat) : K) := by
  simp [integrate,PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_integrate (f : PowerSeries K) :
    constantCoeff (integrate f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_zero_integrate]

theorem derivative_integrate (f : PowerSeries K) :
    (integrate f).derivativeFun=f := by
  ext n
  rw [PowerSeries.coeff_derivativeFun,coeff_succ_integrate]
  have hn : ((n+1 : Nat) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simpa only [Nat.cast_add,Nat.cast_one] using div_mul_cancel₀ (coeff n f) hn

theorem derivative_zero_constant (f : PowerSeries K)
    (h : f.derivativeFun=0) : f=PowerSeries.C (coeff 0 f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hh := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivativeFun,map_zero] at hh
    have hc : coeff (n+1) f=0 :=
      (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
    simpa using hc

theorem derivative_eq_zero_of_constant (f : PowerSeries K)
    (h : f=PowerSeries.C (coeff 0 f)) : f.derivativeFun=0 := by
  conv_lhs => rw [h]
  exact PowerSeries.derivativeFun_C _

end Brent.Paper2.Ambient.SeriesIntegral
