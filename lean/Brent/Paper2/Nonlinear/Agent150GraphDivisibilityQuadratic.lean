import Brent.Paper2.Nonlinear.Agent150GraphDivisibility

/-! Degree-two exclusion on the generic C161 graph point.
A nonzero affine quadratic cannot vanish at a nonzero-t point
whose slope is transcendental. This is an exact field argument,
not a rank calculation at a finite set of graph points. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The two-dimensional relation space has no nonzero linear
relation: otherwise t belongs to the slope field, contrary to the
exact physical discriminant calculation. -/
theorem slope_linear_independence (z h d : K)
    (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0) (hd : d≠0)
    {E : Type*} [Field E] (g : SlopeField K →+* E) (t : E)
    (hroot :
      g (algebraMap (Polynomial K) (SlopeField K) (slopeA z))+
      g (algebraMap (Polynomial K) (SlopeField K) (slopeB z h d))*t+
      g (algebraMap (Polynomial K) (SlopeField K) (slopeC z h d))*t^2=0)
    (a b : SlopeField K) (he : g a+g b*t=0) : a=0 ∧ b=0 := by
  have hb : b=0 := by
    by_contra hne
    have hgb : g b≠0 := fun e => hne (g.injective (by simpa only [map_zero] using e))
    have ht : t=g (-a/b) := by
      rw [map_div₀,map_neg]
      apply (eq_div_iff hgb).2
      linear_combination he
    let f := algebraMap (Polynomial K) (SlopeField K)
    have hh : g (f (slopeA z)+f (slopeB z h d)*(-a/b)+
        f (slopeC z h d)*(-a/b)^2)=0 := by
      simpa only [map_add,map_mul,map_pow,← ht] using hroot
    have hf : f (slopeA z)+f (slopeB z h d)*(-a/b)+
        f (slopeC z h d)*(-a/b)^2=0 :=
      g.injective (by simpa only [map_zero] using hh)
    exact slope_no_rational_root z h d hz hz1 hz2 hd _ hf
  have ha : a=0 := by
    rw [hb,map_zero,zero_mul,add_zero] at he
    exact g.injective (by simpa only [map_zero] using he)
  exact ⟨ha,hb⟩

/-- Exact coefficient exclusion for the full six-dimensional space
of scalar polynomials of total degree at most two. In contrast to
pointwise evaluation over K, the point here is in the extension of
the transcendental slope field K(x). The constant coefficient is
forced to vanish by the nonzero constant d*z of slopeB. -/
theorem quadratic_coefficients_zero (z h d : K)
    (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0) (hd : d≠0)
    {E : Type*} [Field E] (g : SlopeField K →+* E) (t : E)
    (hroot :
      g (algebraMap (Polynomial K) (SlopeField K) (slopeA z))+
      g (algebraMap (Polynomial K) (SlopeField K) (slopeB z h d))*t+
      g (algebraMap (Polynomial K) (SlopeField K) (slopeC z h d))*t^2=0)
    (p0 p1 p2 p3 p4 p5 : K)
    (hP :
      g (algebraMap (Polynomial K) (SlopeField K) (Polynomial.C p0))+
      g (algebraMap (Polynomial K) (SlopeField K) (Polynomial.C p1*Polynomial.X+Polynomial.C p2))*t+
      g (algebraMap (Polynomial K) (SlopeField K)
        (Polynomial.C p3*Polynomial.X^2+Polynomial.C p4*Polynomial.X+Polynomial.C p5))*t^2=0) :
    p0=0 ∧ p1=0 ∧ p2=0 ∧ p3=0 ∧ p4=0 ∧ p5=0 := by
  let f := algebraMap (Polynomial K) (SlopeField K)
  have hf : Function.Injective f := IsFractionRing.injective (Polynomial K) (SlopeField K)
  let A := f (slopeA z)
  let B := f (slopeB z h d)
  let D := f (slopeC z h d)
  let q0 : Polynomial K := Polynomial.C p0
  let q1 : Polynomial K := Polynomial.C p1*Polynomial.X+Polynomial.C p2
  let q2 : Polynomial K := Polynomial.C p3*Polynomial.X^2+Polynomial.C p4*Polynomial.X+Polynomial.C p5
  let Q0 := f q0
  let Q1 := f q1
  let Q2 := f q2
  change g A+g B*t+g D*t^2=0 at hroot
  change g Q0+g Q1*t+g Q2*t^2=0 at hP
  have hAp : slopeA z≠0 := by
    intro he
    have hc := congrArg (fun p : Polynomial K => p.coeff 1) he
    exact hz2 (by simpa [slopeA,coeff_C_mul] using hc)
  have hA : A≠0 := fun e => hAp (hf (by simpa only [map_zero] using e))
  have hgA : g A≠0 := fun e => hA (g.injective (by simpa only [map_zero] using e))
  have ht : t≠0 := by
    intro e
    rw [e] at hroot
    exact hgA (by simpa using hroot)
  let L1 := A*Q1-Q0*B
  let L2 := A*Q2-Q0*D
  have hp : t*(g L1+g L2*t)=0 := by
    simp only [L1,L2,map_sub,map_mul]
    linear_combination g A*hP-g Q0*hroot
  have hl : g L1+g L2*t=0 := (mul_eq_zero.mp hp).resolve_left ht
  obtain ⟨hL1,hL2⟩ := slope_linear_independence z h d hz hz1 hz2 hd g t hroot L1 L2 hl
  have h01 : A*Q1=Q0*B := sub_eq_zero.mp hL1
  have h02 : A*Q2=Q0*D := sub_eq_zero.mp hL2
  have h01p : slopeA z*q1=q0*slopeB z h d := by
    apply hf
    simpa only [map_mul] using h01
  have hconst := congrArg (fun p : Polynomial K => p.eval 0) h01p
  have hconst' : 0=p0*(d*z) := by
    simpa [slopeA,slopeB,q0,q1] using hconst
  have hp0 : p0=0 := (mul_eq_zero.mp hconst'.symm).resolve_right (mul_ne_zero hd hz)
  have hQ0 : Q0=0 := by simp [Q0,q0,hp0]
  rw [hQ0,zero_mul] at h01 h02
  have hQ1 := (mul_eq_zero.mp h01).resolve_left hA
  have hQ2 := (mul_eq_zero.mp h02).resolve_left hA
  have hq1 : q1=0 := hf (by simpa only [map_zero] using hQ1)
  have hq2 : q2=0 := hf (by simpa only [map_zero] using hQ2)
  refine ⟨hp0,?_,?_,?_,?_,?_⟩
  · simpa [q1,coeff_C_mul] using congrArg (fun p : Polynomial K => p.coeff 1) hq1
  · simpa [q1,coeff_C_mul] using congrArg (fun p : Polynomial K => p.coeff 0) hq1
  · simpa [q2,coeff_C_mul] using congrArg (fun p : Polynomial K => p.coeff 2) hq2
  · simpa [q2,coeff_C_mul] using congrArg (fun p : Polynomial K => p.coeff 1) hq2
  · simpa [q2,coeff_C_mul] using congrArg (fun p : Polynomial K => p.coeff 0) hq2

end
end Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
