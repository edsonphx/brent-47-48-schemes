import Brent.Paper2.Nonlinear.SmallDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-! Complementary coefficients of the normalized quartic.
All determinant and adjugate formulas here are over a commutative
ring. The two cancellations are in a domain BEFORE base change
to the cubic coordinate ring. -/
namespace Brent.Paper2.Nonlinear.SpectralComplement
open scoped BigOperators
variable {R : Type*} [CommRing R]
abbrev M4 := Matrix (Fin 4) (Fin 4) R

def adj (A : M4 (R:=R)) : M4 (R:=R) :=
  fun i j => (-1)^(i.val+j.val)*SmallDet.det3
    (A.submatrix j.succAbove i.succAbove)

/-- The explicit cofactor formula is the usual matrix adjugate. -/
theorem adj_eq_adjugate (A : M4 (R:=R)) : adj A=A.adjugate := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [adj,SmallDet.det3_eq,Nat.add_comm]

theorem adj_left (A : M4 (R:=R)) :
    adj A*A=A.det • (1 : M4 (R:=R)) := by
  rw [adj_eq_adjugate,Matrix.adjugate_mul]

theorem c1_trace (A : M4 (R:=R)) :
    SmallDet.c1 A= -Matrix.trace (adj A) := by
  simp [SmallDet.c1,adj,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]

theorem c3_trace (A : M4 (R:=R)) :
    SmallDet.c3 A= -Matrix.trace A := rfl

theorem complementary (A B : M4 (R:=R)) (t : R)
    (h : A*B=t • (1 : M4 (R:=R))) :
    t*SmallDet.c1 A=A.det*SmallDet.c3 B := by
  have e := congrArg (fun X : M4 (R:=R) => adj A*X) h
  change adj A*(A*B)=adj A*(t • (1 : M4 (R:=R))) at e
  rw [← mul_assoc,adj_left,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,Matrix.mul_one] at e
  have et := congrArg Matrix.trace e
  simp only [Matrix.trace_smul,smul_eq_mul] at et
  rw [c1_trace,c3_trace]
  linear_combination et

/-- The sign of the difference matrix is harmless in dimension four. -/
theorem det_at (A : M4 (R:=R)) (q : R) :
    (A-q • (1 : M4 (R:=R))).det=
      q^4+SmallDet.c3 A*q^3+SmallDet.c2 A*q^2+
        SmallDet.c1 A*q+A.det := by
  have hs : Matrix.scalar (Fin 4) q=q • (1 : M4 (R:=R)) := by
    ext i j
    by_cases hij : i=j <;>
      simp [Matrix.scalar_apply,Matrix.smul_apply,smul_eq_mul,hij]
  calc
    (A-q • (1 : M4 (R:=R))).det=A.charpoly.eval q := by
      rw [Matrix.eval_charpoly,hs,← neg_sub A (q • (1 : M4 (R:=R))),Matrix.det_neg]
      norm_num
    _ = q^4+SmallDet.c3 A*q^3+SmallDet.c2 A*q^2+
        SmallDet.c1 A*q+A.det := by
      simp [SmallDet.charpoly_formula,SmallDet.det4_eq]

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
end Brent.Paper2.Nonlinear.SpectralComplement
