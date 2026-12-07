import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSplit
import Brent.Paper2.Nonlinear.DonorEvenResolventData
import Brent.Paper2.Archive.SparseExpressionTactic

/-! Exact compact cross certificates with the four graph coordinates
left independent. Only the two source coordinates are sampled. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open PhysicalSource GraphReflection FirstJetGraphDirections
open FirstJetSlots FirstJetTraceEta DonorDivisionPolynomial
open DonorResolventSourcePolynomial DonorResolventSourceDegree
open EtaDivisionData EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_zero (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder (sourceAt p (-1) 0) h i j=0 := by
  rw [remainder_split]
  simp only [etaLinearForm,DonorEvenResolvent.etaDen_source,etaNumer,
    f10_factorization,f16_factorization,f17_factorization,f18_factorization]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [wordRemainder,betaRemainder,sourceAction,evenMix,mix,
      evenDirection,oddDirection,VN,NN,adj,F,hn,dn,tr,det,BN,ON,
      quotient,productQuotient,jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,graphEntry,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_one (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder (sourceAt p (-1) 1) h i j=0 := by
  rw [remainder_split]
  simp only [etaLinearForm,DonorEvenResolvent.etaDen_source,etaNumer,
    f10_factorization,f16_factorization,f17_factorization,f18_factorization]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [wordRemainder,betaRemainder,sourceAction,evenMix,mix,
      evenDirection,oddDirection,VN,NN,adj,F,hn,dn,tr,det,BN,ON,
      quotient,productQuotient,jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,graphEntry,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_one (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder (sourceAt p (-1) (-1)) h i j=0 := by
  rw [remainder_split]
  simp only [etaLinearForm,DonorEvenResolvent.etaDen_source,etaNumer,
    f10_factorization,f16_factorization,f17_factorization,f18_factorization]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [wordRemainder,betaRemainder,sourceAction,evenMix,mix,
      evenDirection,oddDirection,VN,NN,adj,F,hn,dn,tr,det,BN,ON,
      quotient,productQuotient,jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,graphEntry,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_two (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder (sourceAt p (-1) 2) h i j=0 := by
  rw [remainder_split]
  simp only [etaLinearForm,DonorEvenResolvent.etaDen_source,etaNumer,
    f10_factorization,f16_factorization,f17_factorization,f18_factorization]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [wordRemainder,betaRemainder,sourceAction,evenMix,mix,
      evenDirection,oddDirection,VN,NN,adj,F,hn,dn,tr,det,BN,ON,
      quotient,productQuotient,jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,graphEntry,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_two (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder (sourceAt p (-1) (-2)) h i j=0 := by
  rw [remainder_split]
  simp only [etaLinearForm,DonorEvenResolvent.etaDen_source,etaNumer,
    f10_factorization,f16_factorization,f17_factorization,f18_factorization]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [wordRemainder,betaRemainder,sourceAction,evenMix,mix,
      evenDirection,oddDirection,VN,NN,adj,F,hn,dn,tr,det,BN,ON,
      quotient,productQuotient,jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,graphEntry,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
