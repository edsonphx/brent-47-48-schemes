import Brent.Paper2.Nonlinear.SpectralProjectorBinding
import Brent.Paper2.Nonlinear.MatrixScalarInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Division-free spectral gate. The affine scalars can be zero
divisors in the cubic quotient. Rather than cancel them there,
multiply each projector row by a power of the affine scalars.
The rank witness can subsequently cancel these weights in its
residue field. This avoids an irreducibility or saturation premise. -/
namespace Brent.Paper2.Nonlinear.WeightedSpectralQuartic
open scoped BigOperators
variable {R : Type*} [CommRing R]
abbrev M := Matrix (Fin 4) (Fin 4) R

def adj (A : M (R:=R)) : M (R:=R) :=
  fun i j => (-1)^(i.val+j.val)*SmallDet.det3 (A.submatrix j.succAbove i.succAbove)

/-- The archived cofactor entries are the ordinary adjugate. -/
theorem adj_eq_adjugate (A : M (R:=R)) : adj A=Matrix.adjugate A := by
  ext i j
  simp only [adj,Matrix.adjugate_fin_succ_eq_det_submatrix,
    SmallDet.det3_eq,Nat.add_comm]

theorem adj_left (A : M (R:=R)) : adj A*A=A.det • (1 : M) := by
  rw [adj_eq_adjugate]
  exact Matrix.adjugate_mul A

theorem c1_trace (A : M (R:=R)) : SmallDet.c1 A= -Matrix.trace (adj A) := by
  simp [SmallDet.c1,adj,Matrix.trace,Matrix.diag,Fin.sum_univ_succ] <;> ring

theorem c3_trace (A : M (R:=R)) : SmallDet.c3 A= -Matrix.trace A := rfl

theorem adj_trace_inverse (A B : M (R:=R)) (t : R)
    (h : A*B=t • (1 : M)) : t*SmallDet.c1 A= -A.det*Matrix.trace B := by
  have h' : t • adj A=A.det • B := by
    calc
      _ = adj A*(t • (1 : M)) := by rw [Matrix.mul_smul,mul_one]
      _ = adj A*(A*B) := by rw [h]
      _ = (adj A*A)*B := by rw [mul_assoc]
      _ = _ := by rw [adj_left,Matrix.smul_mul,one_mul]
  have e := congrArg Matrix.trace h'
  simp only [Matrix.trace_smul,smul_eq_mul] at e
  rw [c1_trace]
  linear_combination -e

theorem determinant_scalar (H J : M (R:=R)) (q : R)
    (h : H*J=q • (1 : M)) : H.det*J.det=q^4 := by
  have e := congrArg Matrix.det h
  simpa only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one] using e

theorem weighted_inverse_det (H0 H1 J0 J1 : M (R:=R)) (q : R)
    (h0 : H0*J0=q • (1 : M)) (h1 : H1*J1=q • (1 : M))
    (hd : H0.det=H1.det) : q^4*(J0.det-J1.det)=0 := by
  have a := determinant_scalar H0 J0 q h0
  have b := determinant_scalar H1 J1 q h1
  rw [← hd] at b
  linear_combination J0.det*(a-b)-(J0.det-J1.det)*a

/-- Evaluate the characteristic quartic through its already established
principal-minor formula, without expanding the determinant again. -/
theorem quartic_at (A : M (R:=R)) (x : R) :
    (x • (1 : M)-A).det =
      x^4+SmallDet.c3 A*x^3+SmallDet.c2 A*x^2+SmallDet.c1 A*x+A.det := by
  have h := congrArg (Polynomial.eval x) (SmallDet.charpoly_formula A)
  rw [Matrix.eval_charpoly] at h
  have hs : Matrix.scalar (Fin 4) x=x • (1 : M) := by
    ext i j
    by_cases hij : i=j <;>
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.smul_apply,
        Matrix.one_apply,smul_eq_mul,hij]
  simpa only [hs,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,SmallDet.det4_eq] using h

/-- Forward scalar inverses suffice: the determinant weight used below
also clears the reverse products over an arbitrary commutative ring. -/
structure Pair (H0 H1 B0 B1 J0 J1 I0 I1 : M (R:=R)) (q r : R) : Prop where
  HJ0 : H0*J0=q • (1 : M)
  HJ1 : H1*J1=q • (1 : M)
  BI0 : B0*I0=r • (1 : M)
  BI1 : B1*I1=r • (1 : M)
  detH : H0.det=H1.det
  detB : B0.det=B1.det
  difference : (H0-B0).det=(H1-B1).det
  trace : Matrix.trace (B0*J0)=Matrix.trace (B1*J1)
  reverseTrace : Matrix.trace (H0*I0)=Matrix.trace (H1*I1)

def weight (q r : R) : R := q^6*r

/-- All coefficients of the characteristic polynomial agree after
multiplication by q^6 r. No cancellation in R is needed. -/
theorem weighted_coefficients (H0 H1 B0 B1 J0 J1 I0 I1 : M (R:=R))
    (q r : R) (h : Pair H0 H1 B0 B1 J0 J1 I0 I1 q r) :
    let A := B0*J0
    let B := B1*J1
    weight q r*(A.det-B.det)=0 ∧
    weight q r*(SmallDet.c1 A-SmallDet.c1 B)=0 ∧
    weight q r*(SmallDet.c2 A-SmallDet.c2 B)=0 ∧
    SmallDet.c3 A=SmallDet.c3 B := by
  dsimp only
  let A := B0*J0
  let B := B1*J1
  have hj := weighted_inverse_det H0 H1 J0 J1 q h.HJ0 h.HJ1 h.detH
  have hD : q^4*(A.det-B.det)=0 := by
    dsimp [A,B]
    rw [Matrix.det_mul,Matrix.det_mul,← h.detB]
    linear_combination B0.det*hj
  have hJH0 : q^4 • (J0*H0)=q^5 • (1 : M) := by
    simpa only [Fintype.card_fin] using
      MatrixScalarInverse.weighted_reverse_product H0 J0 q h.HJ0
  have hJH1 : q^4 • (J1*H1)=q^5 • (1 : M) := by
    simpa only [Fintype.card_fin] using
      MatrixScalarInverse.weighted_reverse_product H1 J1 q h.HJ1
  have hA : A*(q^4 • (H0*I0))=(q^5*r) • (1 : M) := by
    dsimp [A]
    calc
      _ = B0*(q^4 • (J0*H0))*I0 := by
        simp only [Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
      _ = _ := by rw [hJH0,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
          h.BI0,smul_smul]
  have hB : B*(q^4 • (H1*I1))=(q^5*r) • (1 : M) := by
    dsimp [B]
    calc
      _ = B1*(q^4 • (J1*H1))*I1 := by
        simp only [Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
      _ = _ := by rw [hJH1,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
          h.BI1,smul_smul]
  have h1a := adj_trace_inverse A (q^4 • (H0*I0)) (q^5*r) hA
  have h1b := adj_trace_inverse B (q^4 • (H1*I1)) (q^5*r) hB
  simp only [Matrix.trace_smul,smul_eq_mul] at h1a h1b
  rw [← h.reverseTrace] at h1b
  have h1 : q^5*r*(SmallDet.c1 A-SmallDet.c1 B)=0 := by
    linear_combination h1a-h1b-Matrix.trace (H0*I0)*hD
  have h3 : SmallDet.c3 A=SmallDet.c3 B := by
    rw [c3_trace,c3_trace]
    exact congrArg Neg.neg h.trace
  have ha : q • (1 : M)-A=(H0-B0)*J0 := by
    rw [Matrix.sub_mul,h.HJ0] <;> rfl
  have hb : q • (1 : M)-B=(H1-B1)*J1 := by
    rw [Matrix.sub_mul,h.HJ1] <;> rfl
  have hp : q^4*((q • (1 : M)-A).det-(q • (1 : M)-B).det)=0 := by
    rw [ha,hb,Matrix.det_mul,Matrix.det_mul,← h.difference]
    linear_combination (H0-B0).det*hj
  rw [quartic_at,quartic_at,h3] at hp
  have h2 : q^6*r*(SmallDet.c2 A-SmallDet.c2 B)=0 := by
    linear_combination r*hp-r*hD-h1
  refine ⟨?_,?_,?_,h3⟩
  · unfold weight
    linear_combination (q^2*r)*hD
  · unfold weight
    linear_combination q*h1
  · exact h2

open CrossProjectorBinding

/-- Cayley-Hamilton with the coefficient differences multiplied by
a scalar. The constant monic quartic term cancels identically. -/
theorem weighted_quartic (A B : M (R:=R)) (w : R)
    (h0 : w*(A.det-B.det)=0)
    (h1 : w*(SmallDet.c1 A-SmallDet.c1 B)=0)
    (h2 : w*(SmallDet.c2 A-SmallDet.c2 B)=0)
    (h3 : w*(SmallDet.c3 A-SmallDet.c3 B)=0) :
    w • quartic A B=0 := by
  have h : w • (quartic A B-quartic B B)=
      (w*(SmallDet.c3 A-SmallDet.c3 B)) • B^3+
      (w*(SmallDet.c2 A-SmallDet.c2 B)) • B^2+
      (w*(SmallDet.c1 A-SmallDet.c1 B)) • B+
      (w*(SmallDet.det4 A-SmallDet.det4 B)) • (1 : M) := by
    unfold quartic
    simp only [smul_add,smul_sub,smul_smul,sub_mul,mul_sub,add_smul,sub_smul]
    abel
  rw [quartic_self B,sub_zero,SmallDet.det4_eq,SmallDet.det4_eq,
    h0,h1,h2,h3] at h
  simpa only [zero_smul,add_zero] using h

theorem weighted_dd (A B X : M (R:=R)) (w : R)
    (h : w • quartic A B=0) :
    w • dd A B (A*X-X*B)=0 := by
  rw [dd_bracket,quartic_self,zero_mul,zero_sub,smul_neg,
    ← Matrix.mul_smul,h,mul_zero,neg_zero]

end Brent.Paper2.Nonlinear.WeightedSpectralQuartic
