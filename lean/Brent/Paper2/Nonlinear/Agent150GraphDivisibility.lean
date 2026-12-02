import Brent.Paper2.Nonlinear.Agent128GraphPlaneClosure
import Brent.Paper2.Nonlinear.Agent137GraphCertificate
import Mathlib

/-! Exact nonsquare discriminant of the original C161 cubic.
No characteristic-zero zero identity is inferred from modular data. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
open Polynomial GraphReflection Agent70GraphAxisCertificate
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem slope_factor (z h d x t : K) :
    graphPhi z h d (x*t) t =
      t*((z+2)*x+((3*z+4)*x^2+2*h*(z+1)*x+d*z)*t+
        ((2*(z+1)*x+z*h)*(x^2+h*x+d))*t^2) := by
  unfold graphPhi graphD graphE
  ring

def slopeA (z : K) : Polynomial K := Polynomial.C (z+2)*Polynomial.X
def slopeB (z h d : K) : Polynomial K :=
  Polynomial.C (3*z+4)*Polynomial.X^2+Polynomial.C (2*h*(z+1))*Polynomial.X+Polynomial.C (d*z)
def slopeC (z h d : K) : Polynomial K :=
  (Polynomial.C (2*(z+1))*Polynomial.X+Polynomial.C (z*h))*(Polynomial.X^2+Polynomial.C h*Polynomial.X+Polynomial.C d)
def discPoly (z h d : K) : Polynomial K :=
  monomial 4 (z^2)+monomial 3 (-4*h*z)+
  monomial 2 (4*h^2-2*d*z^2-16*d*z-16*d)+
  monomial 1 (-4*d*h*z)+monomial 0 (d^2*z^2)

theorem slope_discriminant (z h d : K) :
    slopeB z h d ^ 2-4*slopeA z*slopeC z h d=discPoly z h d := by
  unfold slopeA slopeB slopeC discPoly
  simp only [← C_mul_X_pow_eq_monomial,map_add,map_sub,map_mul,
    map_pow,map_neg,map_ofNat]
  ring

/-- Both possible relative signs contradict physical graph units,
including when h=0. -/
theorem square_coefficients_impossible (z h d u v w : K)
    (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0) (hd : d≠0)
    (e4 : u^2=z^2) (e3 : 2*u*v= -4*h*z)
    (e2 : 2*u*w+v^2=4*h^2-2*d*z^2-16*d*z-16*d)
    (e0 : w^2=d^2*z^2) : False := by
  have hu : (u-z)*(u+z)=0 := by linear_combination e4
  have hv : v^2=4*h^2 := by
    rcases mul_eq_zero.mp hu with hu | hu
    · have hu' := sub_eq_zero.mp hu
      have hv' : (2*z)*(v+2*h)=0 := by
        rw [hu'] at e3
        linear_combination e3
      have hv'' := (mul_eq_zero.mp hv').resolve_left (mul_ne_zero (by norm_num) hz)
      have hv''' : v= -2*h := by linear_combination hv''
      rw [hv''']
      ring
    · have hu' : u= -z := by linear_combination hu
      have hv' : (-2*z)*(v-2*h)=0 := by
        rw [hu'] at e3
        linear_combination e3
      have hv'' := (mul_eq_zero.mp hv').resolve_left (mul_ne_zero (by norm_num) hz)
      have hv''' := sub_eq_zero.mp hv''
      rw [hv''']
      ring
  have hw : (w-d*u)*(w+d*u)=0 := by linear_combination e0-d^2*e4
  rcases mul_eq_zero.mp hw with hw | hw
  · have hw' := sub_eq_zero.mp hw
    rw [hw'] at e2
    have hh : 4*d*(z+2)^2=0 := by linear_combination e2-2*d*e4-hv
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero _ hz2)) hh
  · have hw' : w= -(d*u) := by linear_combination hw
    rw [hw'] at e2
    have hh : 16*d*(z+1)=0 := by linear_combination e2+2*d*e4-hv
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hd) hz1) hh

theorem disc_degree_le (z h d : K) : (discPoly z h d).natDegree≤4 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h0 : n≠0 := by omega
  have h1 : n≠1 := by omega
  have h2 : n≠2 := by omega
  have h3 : n≠3 := by omega
  have h4 : n≠4 := by omega
  simp [discPoly,coeff_monomial,h0,h1,h2,h3,h4,
    Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4]

theorem disc_not_square (z h d : K)
    (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0) (hd : d≠0)
    (q : Polynomial K) : q*q≠discPoly z h d := by
  intro he
  have hq0 : q≠0 := by
    intro hq
    have hc := congrArg (fun f : Polynomial K => f.coeff 4) he
    rw [hq] at hc
    have hzq : z^2=0 := by simpa [discPoly,coeff_monomial] using hc.symm
    exact (pow_ne_zero _ hz) hzq
  have hdeg := disc_degree_le z h d
  rw [← he,Polynomial.natDegree_mul hq0 hq0] at hdeg
  let u := q.coeff 2
  let v := q.coeff 1
  let w := q.coeff 0
  have hform : q=Polynomial.C w+Polynomial.C v*Polynomial.X+Polynomial.C u*Polynomial.X^2 := by
    simpa [u,v,w,Finset.sum_range_succ] using
      (Polynomial.as_sum_range_C_mul_X_pow' q (show q.natDegree<3 by omega))
  have hex : q*q=monomial 4 (u^2)+monomial 3 (2*u*v)+
      monomial 2 (2*u*w+v^2)+monomial 1 (2*v*w)+monomial 0 (w^2) := by
    rw [hform]
    simp only [← C_mul_X_pow_eq_monomial,map_add,map_mul,map_pow,map_ofNat]
    ring
  have hcoeff := hex.symm.trans he
  apply square_coefficients_impossible z h d u v w hz hz1 hz2 hd
  · simpa [discPoly,coeff_monomial] using congrArg (fun f : Polynomial K => f.coeff 4) hcoeff
  · simpa [discPoly,coeff_monomial] using congrArg (fun f : Polynomial K => f.coeff 3) hcoeff
  · simpa [discPoly,coeff_monomial] using congrArg (fun f : Polynomial K => f.coeff 2) hcoeff
  · simpa [discPoly,coeff_monomial] using congrArg (fun f : Polynomial K => f.coeff 0) hcoeff

abbrev SlopeField (K : Type*) [Field K] := FractionRing (Polynomial K)

/-- The fraction-field square root would be integral, hence polynomial. -/
theorem disc_not_fraction_square (z h d : K)
    (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0) (hd : d≠0)
    (q : SlopeField K) :
    q^2≠algebraMap (Polynomial K) (SlopeField K) (discPoly z h d) := by
  intro he
  have hi : IsIntegral (Polynomial K) (q^2) := by
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (show 0<2 by decide) hi
  apply disc_not_square z h d hz hz1 hz2 hd p
  apply IsFractionRing.injective (Polynomial K) (SlopeField K)
  rw [map_mul,hp,← pow_two,he]

theorem slope_no_rational_root (z h d : K)
    (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0) (hd : d≠0)
    (t : SlopeField K) :
    algebraMap (Polynomial K) (SlopeField K) (slopeA z)+
      algebraMap (Polynomial K) (SlopeField K) (slopeB z h d)*t+
      algebraMap (Polynomial K) (SlopeField K) (slopeC z h d)*t^2≠0 := by
  intro ht
  let f := algebraMap (Polynomial K) (SlopeField K)
  let A := f (slopeA z)
  let B := f (slopeB z h d)
  let Cc := f (slopeC z h d)
  change A+B*t+Cc*t^2=0 at ht
  have hs : (2*Cc*t+B)^2=B^2-4*A*Cc := by linear_combination 4*Cc*ht
  have hdisc := congrArg f (slope_discriminant z h d)
  simp only [map_sub,map_pow,map_mul,map_ofNat] at hdisc
  change B^2-4*A*Cc=f (discPoly z h d) at hdisc
  exact disc_not_fraction_square z h d hz hz1 hz2 hd _ (hs.trans hdisc)

section Physical
variable [DecidableEq K]
open PhysicalSource

theorem rawQ_det (A T : K) (hA : A+1≠0) (hQ : A+T≠0) :
    det (MarkedGraph.rawQ A T)=4*A*(A+T^2)^2/(A+T)^4 := by
  simp [det,MarkedGraph.rawQ,ActualGraph.q]
  field_simp [hA,hQ] <;> ring

/-- d≠0 follows from the actual source units; it is not an extra
genericity premise in the physical nonsquare theorem. -/
theorem physical_d_ne (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).d≠0 := by
  have hQ : (MarkedGraph.rawQ b.A b.T).det≠0 := by
    rw [← det_eq,rawQ_det b.A b.T u.physical.A1 u.plus]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) u.physical.A)
      (pow_ne_zero _ u.physical.k)) (pow_ne_zero _ u.plus)
  have h := congrArg Matrix.det (graph_B_mul_Y b u)
  rw [Matrix.det_mul] at h
  change det (gauge b).B≠0
  rw [det_eq]
  intro hz
  rw [hz,zero_mul] at h
  exact hQ h.symm

theorem physical_slope_no_rational_root (b : GraphBase K) (u : GraphOpen b)
    (t : SlopeField K) :
    algebraMap (Polynomial K) (SlopeField K) (slopeA b.z)+
      algebraMap (Polynomial K) (SlopeField K) (slopeB b.z (gauge b).h (gauge b).d)*t+
      algebraMap (Polynomial K) (SlopeField K) (slopeC b.z (gauge b).h (gauge b).d)*t^2≠0 :=
  slope_no_rational_root b.z (gauge b).h (gauge b).d
    u.physical.z u.physical.z1 u.physical.z2 (physical_d_ne b u) t

end Physical
end
end Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
