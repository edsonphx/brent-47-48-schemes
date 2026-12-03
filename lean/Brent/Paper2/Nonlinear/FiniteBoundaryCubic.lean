import Brent.Paper2.Nonlinear.FiniteOddBoundary
import Brent.Paper2.Nonlinear.ActualCubic
import Brent.Paper2.Nonlinear.OddRulingOperator

/-! Exact restriction of the receiving cubic to the finite odd boundary.
All coefficients are denominator-cleared; no splitting assumption is made. -/
namespace Brent.Paper2.Nonlinear.Receiving.FiniteBoundaryCubic
open PhysicalSource ActualNumerators ActualOddInfinity ActualCubic
open scoped Polynomial
variable {K : Type*} [Field K]

def B0 (q : CubicReduction.Coeff K) (b : K) : K :=
  -b^2*q.d+b*q.dd

def B1 (q : CubicReduction.Coeff K) (a b : K) : K :=
  b^3*q.c-b^2*a*q.d-b^2*q.cd+2*b*a*q.dd+b*q.cdd

def B2 (q : CubicReduction.Coeff K) (a b : K) : K :=
  b^3*q.cc-b^2*a*q.cd+b*a^2*q.dd-b^2*q.ccd+2*b*a*q.cdd

def boundaryPoly (q : CubicReduction.Coeff K) (a b : K) : Polynomial K :=
  Polynomial.C (B0 q b)+Polynomial.C (B1 q a b)*Polynomial.X+
    Polynomial.C (B2 q a b)*Polynomial.X^2

theorem boundary_coordinate (a b c d : K) (hb : b≠0)
    (h : 1+a*c+b*d=0) : d= -(1+a*c)/b := by
  apply (eq_div_iff hb).2
  linear_combination h

theorem cleared_expansion (q : CubicReduction.Coeff K) (a b c d : K)
    (hb : b≠0) (h : 1+a*c+b*d=0)
    (hc : q.ccc=0) (hd : q.ddd=0) :
    b^3*CubicReduction.eval q c d=
      (boundaryPoly q a b).eval c+
        (b*a*(a*q.cdd-b*q.ccd))*c^3 := by
  rw [boundary_coordinate a b c d hb h]
  simp [CubicReduction.eval,hc,hd,boundaryPoly,B0,B1,B2]
  field_simp [hb]
  <;> ring

theorem cleared_quadratic (q : CubicReduction.Coeff K) (a b c d : K)
    (hb : b≠0) (h : 1+a*c+b*d=0)
    (hc : q.ccc=0) (hd : q.ddd=0)
    (hm : q.ccd*b=q.cdd*a) :
    b^3*CubicReduction.eval q c d=(boundaryPoly q a b).eval c := by
  rw [cleared_expansion q a b c d hb h hc hd]
  have hz : a*q.cdd-b*q.ccd=0 := by linear_combination -hm
  rw [hz,mul_zero,zero_mul,add_zero]

theorem boundary_root_iff (q : CubicReduction.Coeff K) (a b c d : K)
    (hb : b≠0) (h : 1+a*c+b*d=0)
    (hc : q.ccc=0) (hd : q.ddd=0)
    (hm : q.ccd*b=q.cdd*a) :
    (boundaryPoly q a b).eval c=0 ↔ CubicReduction.eval q c d=0 := by
  rw [← cleared_quadratic q a b c d hb h hc hd hm,mul_eq_zero]
  simp [hb]

section Actual
variable [CharZero K] [DecidableEq K]

def actualPoly (s : Source K) (l m : K) : Polynomial K :=
  boundaryPoly (chartCoeff s.base l m) (mixLeft s l m 0) (mixRight s l m 0)

theorem actual_boundary_root (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hb : mixRight s l m 0≠0) (hq : qo s v=0)
    (hc : (chartCoeff s.base l m).ccc=0)
    (hd : (chartCoeff s.base l m).ddd=0)
    (hm : (chartCoeff s.base l m).ccd*mixRight s l m 0=
      (chartCoeff s.base l m).cdd*mixLeft s l m 0)
    (hz : CubicReduction.eval (chartCoeff s.base l m)
      (v.a+v.b*l) (v.a+v.b*m)=0) :
    (actualPoly s l m).eval (v.a+v.b*l)=0 := by
  have h := FiniteOddBoundary.actual_boundary_scalar s v l m hne hs hp
  rw [hq,combined] at h
  exact (boundary_root_iff _ _ _ _ _ hb h.symm hc hd hm).2 hz

end Actual

section Witness
open OddRuling
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

theorem witness_em_unit : em≠0 := by decide

theorem witness_boundary_line : ∀ i : Fin 2,
    1+el*(boundaryPoints i).1+em*(boundaryPoints i).2=0 := by decide

theorem witness_partner (i : Fin 2) :
    (boundaryPoints i).2= -(1+el*(boundaryPoints i).1)/em :=
  boundary_coordinate _ _ _ _ witness_em_unit (witness_boundary_line i)

theorem witness_distinct :
    (boundaryPoints 0).1≠(boundaryPoints 1).1 := by decide

end Witness
end Brent.Paper2.Nonlinear.Receiving.FiniteBoundaryCubic
