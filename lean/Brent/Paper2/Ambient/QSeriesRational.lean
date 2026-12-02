import Brent.Paper2.Ambient.QSeriesODE
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Polynomial and rational operations are causal for the coefficient
filtration, including inversion of a marked-unit denominator.
The unit inverse is defined over arbitrary commutative rings. -/
namespace Brent.Paper2.Ambient.QSeriesRational
open PowerSeries

variable {K : Type*} [CommRing K]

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


/-- Only the marked-unit open is inverted. A value of zero outside
that open makes the rational vector field total and causal. -/
noncomputable def unitInv (x : PowerSeries K) : PowerSeries K := by
  classical
  exact if h : IsUnit (constantCoeff x) then invOfUnit x h.unit else 0

theorem mul_unitInv (x : PowerSeries K) (h : IsUnit (constantCoeff x)) :
    x*unitInv x=1 := by
  classical
  rw [unitInv,dif_pos h]
  exact mul_invOfUnit _ _ h.unit_spec.symm

theorem unitInv_mul (x : PowerSeries K) (h : IsUnit (constantCoeff x)) :
    unitInv x*x=1 := by rw [mul_comm,mul_unitInv x h]

theorem unitInv_constant (x : PowerSeries K) (h : IsUnit (constantCoeff x)) :
    constantCoeff (unitInv x)=↑h.unit⁻¹ := by
  classical
  rw [unitInv,dif_pos h,constantCoeff_invOfUnit]

theorem inv_close {n : Nat} {x y : PowerSeries K}
    (h : Close n x y) : Close n (unitInv x) (unitInv y) := by
  classical
  by_cases hn : n=0
  · intro m hm; omega
  have hc : constantCoeff x=constantCoeff y := by
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply x).symm.trans
      ((h 0 (by omega)).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply y))
  by_cases hx : IsUnit (constantCoeff x)
  · have hy : IsUnit (constantCoeff y) := hc ▸ hx
    have hdiff : unitInv x-unitInv y=unitInv x*(y-x)*unitInv y := by
      calc
        _ = unitInv x*(y*unitInv y)-(unitInv x*x)*unitInv y := by
          rw [mul_unitInv y hy,unitInv_mul x hx,mul_one,one_mul]
        _ = _ := by ring
    have hzero : Close n (y-x) 0 := by
      intro m hm
      rw [map_sub,h m hm,sub_self,map_zero]
    have hprod : Close n (unitInv x*(y-x)*unitInv y) (unitInv x*0*unitInv y) :=
      mul_close (mul_close (fun _ _ => rfl) hzero) (fun _ _ => rfl)
    intro m hm
    have hh := hprod m hm
    rw [← hdiff,mul_zero,zero_mul,map_sub,map_zero,sub_eq_zero] at hh
    exact hh
  · have hy : ¬IsUnit (constantCoeff y) := hc ▸ hx
    rw [unitInv,dif_neg hx,unitInv,dif_neg hy]
    intro m hm; rfl

end Brent.Paper2.Ambient.QSeriesRational
