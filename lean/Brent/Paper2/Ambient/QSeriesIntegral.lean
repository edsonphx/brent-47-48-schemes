import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic

/-! Formal integration over any commutative Q-algebra, without
inverting arbitrary nonunits of the coefficient ring. -/
namespace Brent.Paper2.Ambient.QSeriesIntegral
open PowerSeries
variable {R : Type*} [CommRing R] [Algebra Rat R]

def reciprocal (n : Nat) : R :=
  algebraMap Rat R (((n+1 : Nat) : Rat)⁻¹)

theorem reciprocal_mul (n : Nat) : reciprocal (R:=R) n * ((n+1 : Nat) : R)=1 := by
  unfold reciprocal
  rw [← map_natCast (algebraMap Rat R),← map_mul]
  rw [inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),map_one]

noncomputable def integrate (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | m+1 => coeff m f * reciprocal m

@[simp] theorem coeff_zero_integrate (f : PowerSeries R) :
    coeff 0 (integrate f)=0 := by simp [integrate,PowerSeries.coeff_mk]
@[simp] theorem coeff_succ_integrate (f : PowerSeries R) (n : Nat) :
    coeff (n+1) (integrate f)=coeff n f*reciprocal n := by
  simp [integrate,PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_integrate (f : PowerSeries R) :
    constantCoeff (integrate f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_zero_integrate]

theorem derivative_integrate (f : PowerSeries R) : (integrate f).derivativeFun=f := by
  ext n
  have hr : reciprocal (R:=R) n * ((n : R)+1)=1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using reciprocal_mul (R:=R) n
  rw [PowerSeries.coeff_derivativeFun,coeff_succ_integrate,mul_assoc,hr,mul_one]

theorem cancel_nat {x y : R} (n : Nat) (h : x*((n+1 : Nat) : R)=y*((n+1 : Nat) : R)) :
    x=y := by
  calc
    x = x*(reciprocal n*((n+1 : Nat) : R)) := by rw [reciprocal_mul,mul_one]
    _ = reciprocal n*(x*((n+1 : Nat) : R)) := by ring
    _ = reciprocal n*(y*((n+1 : Nat) : R)) := by rw [h]
    _ = y*(reciprocal n*((n+1 : Nat) : R)) := by ring
    _ = y := by rw [reciprocal_mul,mul_one]

theorem derivative_zero_constant (f : PowerSeries R) (h : f.derivativeFun=0) :
    f=PowerSeries.C (coeff 0 f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hh := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivativeFun,map_zero] at hh
    have hz : coeff (n+1) f=0 := cancel_nat n (by simpa using hh)
    simpa using hz

end Brent.Paper2.Ambient.QSeriesIntegral
