import Brent.Paper2.Nonlinear.Agent25SpectralTrace

/-! Complementary coefficients of the normalized quartic.
All determinant and adjugate formulas here are over a commutative
ring. The two cancellations are in a domain BEFORE base change
to the cubic coordinate ring. -/
namespace Brent.Paper2.Nonlinear.Agent25SpectralComplement
open scoped BigOperators
variable {R : Type*} [CommRing R]
abbrev M4 := Matrix (Fin 4) (Fin 4) R

def adj (A : M4 (R:=R)) : M4 (R:=R) :=
  fun i j => (-1)^(i.val+j.val)*SmallDet.det3
    (A.submatrix j.succAbove i.succAbove)

set_option maxHeartbeats 0 in
theorem adj_left (A : M4 (R:=R)) :
    adj A*A=A.det • (1 : M4 (R:=R)) := by
  rw [← SmallDet.det4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,SmallDet.det4,SmallDet.det3,Matrix.mul_apply,
      Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply,
      Fin.sum_univ_succ,Fin.succAbove,Fin.succ,Fin.castSucc,smul_eq_mul] <;> ring

theorem c1_trace (A : M4 (R:=R)) :
    SmallDet.c1 A= -Matrix.trace (adj A) := by
  simp [SmallDet.c1,adj,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]

theorem c3_trace (A : M4 (R:=R)) :
    SmallDet.c3 A= -Matrix.trace A := rfl

theorem complementary (A B : M4 (R:=R)) (t : R)
    (h : A*B=t • (1 : M4 (R:=R))) :
    t*SmallDet.c1 A=A.det*SmallDet.c3 B := by
  have e := congrArg (fun X : M4 (R:=R) => adj A*X) h
  rw [← mul_assoc,adj_left,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,Matrix.mul_one] at e
  have et := congrArg Matrix.trace e
  simp only [Matrix.trace_smul,smul_eq_mul] at et
  rw [c1_trace,c3_trace]
  linear_combination -et

/-- The sign of the difference matrix is harmless in dimension four. -/
theorem det_at (A : M4 (R:=R)) (q : R) :
    (A-q • (1 : M4 (R:=R))).det=
      q^4+SmallDet.c3 A*q^3+SmallDet.c2 A*q^2+
        SmallDet.c1 A*q+A.det := by
  simp [← SmallDet.det4_eq,SmallDet.det4,SmallDet.det3,SmallDet.c1,
    SmallDet.c2,SmallDet.c3,SmallDet.principal2,Matrix.sub_apply,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

section Domain
variable [IsDomain R]

/-- The first and third coefficients already agree in the free
ring, independently of the determinant cubic. -/
theorem outer_coefficients (A0 A1 B0 B1 : M4 (R:=R)) (t : R)
    (ht : t≠0) (h0 : A0*B0=t • (1 : M4 (R:=R)))
    (h1 : A1*B1=t • (1 : M4 (R:=R)))
    (hd : A0.det=A1.det) (ha : Matrix.trace A0=Matrix.trace A1)
    (hb : Matrix.trace B0=Matrix.trace B1) :
    SmallDet.c3 A0=SmallDet.c3 A1 ∧ SmallDet.c1 A0=SmallDet.c1 A1 := by
  constructor
  · rw [c3_trace,c3_trace,ha]
  · apply mul_left_cancel₀ ht
    rw [complementary A0 B0 t h0,complementary A1 B1 t h1,
      hd,c3_trace,c3_trace,hb]

/-- Exact middle-coefficient defect. The reference inverse
determinant is a constant times q², not an arbitrary regular
element of the cubic quotient. Thus q² cancels in the domain
before imposing the cubic equation. -/
theorem middle_defect (H0 H1 M0 M1 J0 J1 : M4 (R:=R)) (q e : R)
    (hq : q≠0)
    (hi0 : H0*J0=q • (1 : M4 (R:=R)))
    (hi1 : H1*J1=q • (1 : M4 (R:=R)))
    (hj0 : J0.det=e*q^2) (hj1 : J1.det=e*q^2)
    (hd : (M0*J0).det=(M1*J1).det)
    (h3 : SmallDet.c3 (M0*J0)=SmallDet.c3 (M1*J1))
    (h1 : SmallDet.c1 (M0*J0)=SmallDet.c1 (M1*J1)) :
    SmallDet.c2 (M0*J0)-SmallDet.c2 (M1*J1)=
      e*((M0-H0).det-(M1-H1).det) := by
  have e0 : (M0*J0-q • (1 : M4 (R:=R))).det=(M0-H0).det*(e*q^2) := by
    rw [← hi0,← Matrix.sub_mul,Matrix.det_mul,hj0]
  have e1 : (M1*J1-q • (1 : M4 (R:=R))).det=(M1-H1).det*(e*q^2) := by
    rw [← hi1,← Matrix.sub_mul,Matrix.det_mul,hj1]
  rw [det_at,h3,h1,hd] at e0
  rw [det_at] at e1
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  linear_combination e0-e1

end Domain
end Brent.Paper2.Nonlinear.Agent25SpectralComplement
