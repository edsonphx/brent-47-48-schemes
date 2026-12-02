import Brent.Paper2.Ambient.QSeriesODE
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Uniqueness and invariance for the transport equations. An
identity whose derivative is zero holds at every formal order
once it holds at the mark. This is used for the transported tensor
and inverse mode matrices. -/
namespace Brent.Paper2.Ambient.QSeriesUniqueness
open PowerSeries QSeriesIntegral QSeriesODE

variable {K I : Type*} [CommRing K] [Algebra Rat K]

theorem initial_value_unique (F : State K I → State K I) (hF : Causal F)
    (a : I → K) (x y : State K I)
    (hx0 : ∀ i, coeff 0 (x i)=a i)
    (hy0 : ∀ i, coeff 0 (y i)=a i)
    (hx : ∀ i, (x i).derivativeFun=F x i)
    (hy : ∀ i, (y i).derivativeFun=F y i) : x=y := by
  have h : ∀ n, Agree n x y := by
    intro n
    induction n with
    | zero => intro i m hm; omega
    | succ n ih =>
      intro i m hm
      cases m with
      | zero => rw [hx0,hy0]
      | succ m =>
        have hxy := hF n x y ih i m (by omega)
        rw [← hx i,← hy i,PowerSeries.coeff_derivativeFun,
          PowerSeries.coeff_derivativeFun] at hxy
        apply cancel_nat m
        simpa only [Nat.cast_add, Nat.cast_one] using hxy
  funext i
  ext n
  exact h (n+1) i n (by omega)

theorem invariant_of_zero_derivative (f g : PowerSeries K)
    (h0 : coeff 0 f=coeff 0 g)
    (hD : f.derivativeFun=g.derivativeFun) : f=g := by
  have hh : (f-g).derivativeFun=0 := by
    change (PowerSeries.derivative K) (f-g)=0
    rw [map_sub]
    change f.derivativeFun-g.derivativeFun=0
    rw [hD,sub_self]
  have hc := derivative_zero_constant (f-g) hh
  rw [map_sub,h0,sub_self,map_zero] at hc
  exact sub_eq_zero.mp hc

end Brent.Paper2.Ambient.QSeriesUniqueness
