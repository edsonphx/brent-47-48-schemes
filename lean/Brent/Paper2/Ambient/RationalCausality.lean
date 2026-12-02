import Brent.Paper2.Ambient.CausalODE
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Polynomial and rational operations are causal for the coefficient
filtration, including inversion of a marked-unit denominator.
For a nonunit the field-coefficient power series inverse is zero. -/
namespace Brent.Paper2.Ambient.RationalCausality
open PowerSeries

variable {K : Type*} [Field K]

def Close (n : Nat) (x y : PowerSeries K) : Prop :=
  ∀ m, m<n → coeff m x=coeff m y

theorem add_close {n : Nat} {x y u v : PowerSeries K}
    (h : Close n x y) (g : Close n u v) : Close n (x+u) (y+v) := by
  intro m hm
  rw [map_add,map_add,h m hm,g m hm]

theorem neg_close {n : Nat} {x y : PowerSeries K}
    (h : Close n x y) : Close n (-x) (-y) := by
  intro m hm
  rw [map_neg,map_neg,h m hm]

theorem mul_close {n : Nat} {x y u v : PowerSeries K}
    (h : Close n x y) (g : Close n u v) : Close n (x*u) (y*v) := by
  intro m hm
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs := Finset.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega),g ij.2 (by omega)]

theorem inv_close {n : Nat} {x y : PowerSeries K}
    (h : Close n x y) : Close n x⁻¹ y⁻¹ := by
  by_cases hn : n=0
  · intro m hm; omega
  have hc : constantCoeff x=constantCoeff y := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h 0 (by omega)
  by_cases hx : constantCoeff x=0
  · rw [PowerSeries.inv_eq_zero.mpr hx,PowerSeries.inv_eq_zero.mpr (hc.symm.trans hx)]
    intro m hm; rfl
  have hy : constantCoeff y≠0 := fun he => hx (hc.trans he)
  have hdiff : x⁻¹-y⁻¹=x⁻¹*(y-x)*y⁻¹ := by
    calc
      _ = x⁻¹*(y*y⁻¹)-(x⁻¹*x)*y⁻¹ := by
        rw [PowerSeries.mul_inv_cancel y hy,PowerSeries.inv_mul_cancel x hx]
        simp
      _ = _ := by ring
  have hzero : Close n (y-x) 0 := by
    intro m hm
    rw [map_sub,h m hm,sub_self,map_zero]
  have hprod : Close n (x⁻¹*(y-x)*y⁻¹) (x⁻¹*0*y⁻¹) :=
    mul_close (mul_close (fun _ _ => rfl) hzero) (fun _ _ => rfl)
  intro m hm
  have hh := hprod m hm
  rw [← hdiff,mul_zero,zero_mul,map_sub,map_zero,sub_eq_zero] at hh
  exact hh

end Brent.Paper2.Ambient.RationalCausality
