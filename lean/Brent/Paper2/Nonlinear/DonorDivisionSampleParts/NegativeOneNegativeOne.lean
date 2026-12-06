import Brent.Paper2.Archive.DonorSparseIntegerTactic
import Brent.Paper2.Nonlinear.DonorDivisionSampleParts.NegativeOneOne

/-! Bounded exact donor-division certificate. The predecessor import
orders the expensive donor samples using only Lean's dependency graph.
Each row is checked independently over all four graph indeterminates. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionSourceSamples
open PhysicalSource DonorDivisionPolynomial DonorDivisionBoundary GraphReflection EtaDivisionData
open DonorDivisionResidueQuotient DonorResolventSourcePolynomial DonorResolventSourceDegree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]


set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem sample_neg_one_neg_one_row_0_0 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 0 0 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_0_1 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 0 1 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_0_2 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 0 2 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_0_3 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 0 3 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_1_0 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 1 0 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_1_1 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 1 1 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_1_2 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 1 2 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

private theorem sample_neg_one_neg_one_row_1_3 (p : Base K) (j : Fin 4) :
    residueQuotient (sourceAt p (-1) (-1)) 1 3 j=0 := by
  fin_cases j <;>
    simp [residueQuotient,reducedScale,mix,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
      EtaPolynomialFactorization.f10_factorization,
      EtaPolynomialFactorization.f16_factorization,
      EtaPolynomialFactorization.f17_factorization,
      EtaPolynomialFactorization.f18_factorization,
      EtaPolynomialFactorization.denominatorPiece10,
      EtaPolynomialFactorization.denominatorPiece16,
      EtaPolynomialFactorization.denominatorPiece17,
      EtaPolynomialFactorization.denominatorPiece18,
      EtaPolynomialFactorization.commonQuadratic,
      EtaPolynomialFactorization.j5,EtaPolynomialFactorization.j6,
      EtaPolynomialFactorization.j12,EtaPolynomialFactorization.j13,
      Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

theorem sample_neg_one_neg_one (p : Base K) (h : Fin 2) :
    residueQuotient (sourceAt p (-1) (-1)) h=0 := by
  ext i j
  fin_cases h <;> fin_cases i
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_0_0 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_0_1 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_0_2 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_0_3 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_1_0 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_1_1 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_1_2 p j
  · simpa only [Matrix.zero_apply] using sample_neg_one_neg_one_row_1_3 p j

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionSourceSamples
