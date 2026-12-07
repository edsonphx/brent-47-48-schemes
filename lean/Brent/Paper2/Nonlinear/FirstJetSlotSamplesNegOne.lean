import Brent.Paper2.Nonlinear.FirstJetSlotRemainder
import Brent.Paper2.Archive.SparseExpressionTactic

/-! Exact source-slot support samples. The original projection remains
unchanged, and all four graph coordinates stay independent. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetSlotRemainder
open PhysicalSource FirstJetSlots
open DonorResolventSourcePolynomial DonorResolventSourceDegree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_zero (p : Base K) (d : Fin 2) (h i : Fin 4) :
    residue (sourceAt p (-1) 0) d h i=0 := by
  simp only [residue,zslot,Zsamples,Zsum_factor]
  fin_cases d <;> fin_cases h <;> fin_cases i <;>
    simp [difference,word,projection,slot,atDonor,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_one (p : Base K) (d : Fin 2) (h i : Fin 4) :
    residue (sourceAt p (-1) 1) d h i=0 := by
  simp only [residue,zslot,Zsamples,Zsum_factor]
  fin_cases d <;> fin_cases h <;> fin_cases i <;>
    simp [difference,word,projection,slot,atDonor,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_one (p : Base K) (d : Fin 2) (h i : Fin 4) :
    residue (sourceAt p (-1) (-1)) d h i=0 := by
  simp only [residue,zslot,Zsamples,Zsum_factor]
  fin_cases d <;> fin_cases h <;> fin_cases i <;>
    simp [difference,word,projection,slot,atDonor,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_two (p : Base K) (d : Fin 2) (h i : Fin 4) :
    residue (sourceAt p (-1) 2) d h i=0 := by
  simp only [residue,zslot,Zsamples,Zsum_factor]
  fin_cases d <;> fin_cases h <;> fin_cases i <;>
    simp [difference,word,projection,slot,atDonor,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_two (p : Base K) (d : Fin 2) (h i : Fin 4) :
    residue (sourceAt p (-1) (-2)) d h i=0 := by
  simp only [residue,zslot,Zsamples,Zsum_factor]
  fin_cases d <;> fin_cases h <;> fin_cases i <;>
    simp [difference,word,projection,slot,atDonor,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,PhysicalSource.flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.coe_ofNat_eq_mod] <;> sparse_ring [p.A,p.T,p.z,p.w]

end Brent.Paper2.Nonlinear.Receiving.FirstJetSlotRemainder
