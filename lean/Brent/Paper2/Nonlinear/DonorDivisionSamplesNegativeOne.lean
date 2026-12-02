import Brent.Paper2.Nonlinear.DonorDivisionResidueQuotient
import Brent.Paper2.Nonlinear.DonorResolventSourceDegree
import Brent.Paper2.Archive.SparseExpressionTactic

/-! Exact donor-division certificates at a fixed source coordinate.
All four physical graph coordinates remain indeterminates. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionSourceSamples
open PhysicalSource DonorDivisionPolynomial DonorDivisionBoundary GraphReflection EtaDivisionData
open DonorDivisionResidueQuotient DonorResolventSourcePolynomial DonorResolventSourceDegree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_zero (p : Base K) (h : Fin 2) :
    residueQuotient (sourceAt p (-1) 0) h=0 := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,f18Terms,value,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_one (p : Base K) (h : Fin 2) :
    residueQuotient (sourceAt p (-1) 1) h=0 := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,f18Terms,value,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_one (p : Base K) (h : Fin 2) :
    residueQuotient (sourceAt p (-1) (-1)) h=0 := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,f18Terms,value,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_two (p : Base K) (h : Fin 2) :
    residueQuotient (sourceAt p (-1) 2) h=0 := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,f18Terms,value,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_two (p : Base K) (h : Fin 2) :
    residueQuotient (sourceAt p (-1) (-2)) h=0 := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,f18Terms,value,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionSourceSamples
