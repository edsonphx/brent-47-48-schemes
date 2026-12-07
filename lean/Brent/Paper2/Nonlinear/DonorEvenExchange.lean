import Brent.Paper2.Nonlinear.DonorEvenResolventData
import Brent.Paper2.Archive.DonorSparseIntegerTactic

/-! Exact exchange of the original even donor words.
The resolvent quotient also satisfies the exchange when the removed source
factor vanishes; that boundary is checked before cancellation elsewhere. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource DonorDivisionWords
open DonorResolventSourcePolynomial DonorResolventSourceDegree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option Elab.async false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem word_exchange (p : Base K) :
    (p.w+p.z) • (L1Red p*DonorPolynomial.P p 0)=
      (p.A*p.w) • (L0Red p*DonorPolynomial.P p 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.s,p.r,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quotient_exchange_at_zero (p : Base K) :
    (p.w+p.z) •
        (quotient (sourceAt p p.s 0) 1*DonorPolynomial.P (sourceAt p p.s 0) 0)=
      (p.A*p.w) •
        (quotient (sourceAt p p.s 0) 0*DonorPolynomial.P (sourceAt p p.s 0) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quotient,productQuotient,jCoefficient,lCoefficient,l0Coefficient,
      l1Coefficient,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.s,p.z,p.w]

theorem quotient_exchange (p : Base K) :
    (p.w+p.z) • (quotient p 1*DonorPolynomial.P p 0)=
      (p.A*p.w) • (quotient p 0*DonorPolynomial.P p 1) := by
  by_cases hr : p.r=0
  · have hp : sourceAt p p.s 0=p := by
      simpa only [hr] using sourceAt_self p
    simpa only [hp] using quotient_exchange_at_zero p
  · have h0 : JRed p*L0Red p=p.r • quotient p 0 := product_factor p 0
    have h1 : JRed p*L1Red p=p.r • quotient p 1 := product_factor p 1
    have hh :
        ((p.w+p.z)*p.r) • (quotient p 1*DonorPolynomial.P p 0)=
        ((p.A*p.w)*p.r) • (quotient p 0*DonorPolynomial.P p 1) := by
      calc
        _ = JRed p*((p.w+p.z) • (L1Red p*DonorPolynomial.P p 0)) := by
          simp only [Matrix.mul_smul,← mul_assoc,h1,Matrix.smul_mul,smul_smul]
        _ = JRed p*((p.A*p.w) • (L0Red p*DonorPolynomial.P p 1)) :=
          congrArg (fun M : M4 (K:=K) => JRed p*M) (word_exchange p)
        _ = _ := by
          simp only [Matrix.mul_smul,← mul_assoc,h0,Matrix.smul_mul,smul_smul]
    ext i j
    have hi := congrArg (fun M : M4 (K:=K) => M i j) hh
    change ((p.w+p.z)*p.r)*(quotient p 1*DonorPolynomial.P p 0) i j=
      ((p.A*p.w)*p.r)*(quotient p 0*DonorPolynomial.P p 1) i j at hi
    change (p.w+p.z)*(quotient p 1*DonorPolynomial.P p 0) i j=
      (p.A*p.w)*(quotient p 0*DonorPolynomial.P p 1) i j
    apply mul_left_cancel₀ hr
    calc
      p.r*((p.w+p.z)*(quotient p 1*DonorPolynomial.P p 0) i j)=
          ((p.w+p.z)*p.r)*(quotient p 1*DonorPolynomial.P p 0) i j := by ring
      _ = ((p.A*p.w)*p.r)*(quotient p 0*DonorPolynomial.P p 1) i j := hi
      _ = p.r*((p.A*p.w)*(quotient p 0*DonorPolynomial.P p 1) i j) := by ring

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
