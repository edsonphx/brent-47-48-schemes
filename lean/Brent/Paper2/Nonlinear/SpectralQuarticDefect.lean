import Brent.Paper2.Nonlinear.SpectralComplement

/-! Exact characteristic-quartic defects from affine inverse relations.

The first, third and determinant coefficients agree by complementary
trace and determinant identities. The middle defect is a constant
multiple of the original difference determinant. Cancellation occurs
only in the domain theorem, before any coefficient specialization.
-/
namespace Brent.Paper2.Nonlinear.SpectralQuarticDefect

open SpectralComplement
variable {R S : Type*} [CommRing R] [CommRing S]
local notation "M" => Matrix (Fin 4) (Fin 4) R

/-- Three balanced coefficients leave exactly the quadratic term. -/
theorem charpoly_difference_of_balances (A B : M) (e : R)
    (hd : A.det=B.det)
    (h3 : SmallDet.c3 A=SmallDet.c3 B)
    (h1 : SmallDet.c1 A=SmallDet.c1 B)
    (h2 : SmallDet.c2 A-SmallDet.c2 B=e) :
    A.charpoly-B.charpoly=Polynomial.C e*Polynomial.X^2 := by
  rw [← h2]
  simp only [SmallDet.charpoly_formula,SmallDet.det4_eq,h3,h1,hd,map_sub]
  ring

/-- A proved quartic defect specializes to every commutative ring.
No injectivity, domain, or nonvanishing condition is imposed on the target. -/
theorem map_charpoly_difference (f : R →+* S) (A B : M) (e : R)
    (h : A.charpoly-B.charpoly=Polynomial.C e*Polynomial.X^2) :
    (A.map f).charpoly-(B.map f).charpoly=
      Polynomial.C (f e)*Polynomial.X^2 := by
  rw [Matrix.charpoly_map,Matrix.charpoly_map]
  have hm := congrArg (fun p : Polynomial R => p.map f) h
  simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X] using hm

section Domain
variable [IsDomain R]

/-- The precise quartic defect supplied by the affine inverse pencils.
Only the displayed inverse determinant and opposite determinant balance
are needed; no determinant formula for the complementary inverse occurs. -/
theorem difference_of_affine_inverses
    (H0 H1 M0 M1 J0 J1 I0 I1 : M) (q r e : R)
    (hq : q≠0) (hr : r≠0)
    (hHJ0 : H0*J0=q • (1 : M)) (hHJ1 : H1*J1=q • (1 : M))
    (hJH0 : J0*H0=q • (1 : M)) (hJH1 : J1*H1=q • (1 : M))
    (hMI0 : M0*I0=r • (1 : M)) (hMI1 : M1*I1=r • (1 : M))
    (hJ0 : J0.det=e*q^2) (hJ1 : J1.det=e*q^2)
    (hM : M0.det=M1.det)
    (hT : Matrix.trace (M0*J0)=Matrix.trace (M1*J1))
    (hU : Matrix.trace (H0*I0)=Matrix.trace (H1*I1)) :
    (M0*J0).charpoly-(M1*J1).charpoly=
      Polynomial.C (e*((M0-H0).det-(M1-H1).det))*Polynomial.X^2 := by
  have hd : (M0*J0).det=(M1*J1).det := by
    rw [Matrix.det_mul,Matrix.det_mul,hM,hJ0,hJ1]
  have ht0 : (M0*J0)*(H0*I0)=(q*r) • (1 : M) := by
    calc
      _ = M0*(J0*H0)*I0 := by simp only [mul_assoc]
      _ = _ := by
        rw [hJH0,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hMI0,smul_smul]
  have ht1 : (M1*J1)*(H1*I1)=(q*r) • (1 : M) := by
    calc
      _ = M1*(J1*H1)*I1 := by simp only [mul_assoc]
      _ = _ := by
        rw [hJH1,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hMI1,smul_smul]
  obtain ⟨h3,h1⟩ := outer_coefficients
    (M0*J0) (M1*J1) (H0*I0) (H1*I1) (q*r)
    (mul_ne_zero hq hr) ht0 ht1 hd hT hU
  have h2 := middle_defect H0 H1 M0 M1 J0 J1 q e hq
    hHJ0 hHJ1 hJ0 hJ1 hd h3 h1
  exact charpoly_difference_of_balances (M0*J0) (M1*J1) _ hd h3 h1 h2

end Domain
end Brent.Paper2.Nonlinear.SpectralQuarticDefect
