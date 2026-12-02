import Brent.Paper2.Nonlinear.FirstJetCoefficient

/-! Exact graph-coefficient normalization of the original odd diagonal
first jet. All graph variables are independent. The four donor
coefficients are proved separately before the physical identity is
assembled. These are characteristic-zero symbolic polynomial checks;
they are not evaluation at four graph points. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial
open FirstJetSlots DonorDivisionBoundary
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_2_0 (p : Base K) : coefficient p 2 0=0 := by
    simp [coefficient,traceM,traceB,traceW,traceWeight,ellNum,
      sumM,sumW,sumEta,kWeight,etaWeight,oddIndex,Jgraph,
      m,wslot,zslot_eq_compact,HasCompactZFactor,compactZFactor,
      Zsamples,projection,Zsum,zword,Lword,atDonor,
      etaSlot_eq_direct,etaCoefficient,
      EtaDivisionData.f10P,EtaDivisionData.f16P,EtaDivisionData.f17P,
      EtaDivisionData.f18P,EtaDivisionData.f10Terms,EtaDivisionData.f16Terms,
      EtaDivisionData.f17Terms,EtaDivisionData.f18Terms,EtaDivisionData.value,
      dslot,RulingDeterminant.pp,RulingDeterminant.qq,
      RulingDeterminant.pqPlus,RulingDeterminant.pqMinus,
      RulingDeterminant.wSquare,RulingDeterminant.j5,RulingDeterminant.j6,
      RulingDeterminant.j12,RulingDeterminant.j13,
      ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen,
      ellN,alphaN,betaN,aN,bN,xN,scale0,cgDen,
      graphEntry,VN,NN,adj,F,lvN,hn,dn,BN,ON,tr,det,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.prod_univ_succ,List.map_cons,List.sum_cons] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_2_1 (p : Base K) : coefficient p 2 1=0 := by
    simp [coefficient,traceM,traceB,traceW,traceWeight,ellNum,
      sumM,sumW,sumEta,kWeight,etaWeight,oddIndex,Jgraph,
      m,wslot,zslot_eq_compact,HasCompactZFactor,compactZFactor,
      Zsamples,projection,Zsum,zword,Lword,atDonor,
      etaSlot_eq_direct,etaCoefficient,
      EtaDivisionData.f10P,EtaDivisionData.f16P,EtaDivisionData.f17P,
      EtaDivisionData.f18P,EtaDivisionData.f10Terms,EtaDivisionData.f16Terms,
      EtaDivisionData.f17Terms,EtaDivisionData.f18Terms,EtaDivisionData.value,
      dslot,RulingDeterminant.pp,RulingDeterminant.qq,
      RulingDeterminant.pqPlus,RulingDeterminant.pqMinus,
      RulingDeterminant.wSquare,RulingDeterminant.j5,RulingDeterminant.j6,
      RulingDeterminant.j12,RulingDeterminant.j13,
      ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen,
      ellN,alphaN,betaN,aN,bN,xN,scale0,cgDen,
      graphEntry,VN,NN,adj,F,lvN,hn,dn,BN,ON,tr,det,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.prod_univ_succ,List.map_cons,List.sum_cons] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_2_2 (p : Base K) : coefficient p 2 2=0 := by
    simp [coefficient,traceM,traceB,traceW,traceWeight,ellNum,
      sumM,sumW,sumEta,kWeight,etaWeight,oddIndex,Jgraph,
      m,wslot,zslot_eq_compact,HasCompactZFactor,compactZFactor,
      Zsamples,projection,Zsum,zword,Lword,atDonor,
      etaSlot_eq_direct,etaCoefficient,
      EtaDivisionData.f10P,EtaDivisionData.f16P,EtaDivisionData.f17P,
      EtaDivisionData.f18P,EtaDivisionData.f10Terms,EtaDivisionData.f16Terms,
      EtaDivisionData.f17Terms,EtaDivisionData.f18Terms,EtaDivisionData.value,
      dslot,RulingDeterminant.pp,RulingDeterminant.qq,
      RulingDeterminant.pqPlus,RulingDeterminant.pqMinus,
      RulingDeterminant.wSquare,RulingDeterminant.j5,RulingDeterminant.j6,
      RulingDeterminant.j12,RulingDeterminant.j13,
      ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen,
      ellN,alphaN,betaN,aN,bN,xN,scale0,cgDen,
      graphEntry,VN,NN,adj,F,lvN,hn,dn,BN,ON,tr,det,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.prod_univ_succ,List.map_cons,List.sum_cons] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_2_3 (p : Base K) : coefficient p 2 3=0 := by
    simp [coefficient,traceM,traceB,traceW,traceWeight,ellNum,
      sumM,sumW,sumEta,kWeight,etaWeight,oddIndex,Jgraph,
      m,wslot,zslot_eq_compact,HasCompactZFactor,compactZFactor,
      Zsamples,projection,Zsum,zword,Lword,atDonor,
      etaSlot_eq_direct,etaCoefficient,
      EtaDivisionData.f10P,EtaDivisionData.f16P,EtaDivisionData.f17P,
      EtaDivisionData.f18P,EtaDivisionData.f10Terms,EtaDivisionData.f16Terms,
      EtaDivisionData.f17Terms,EtaDivisionData.f18Terms,EtaDivisionData.value,
      dslot,RulingDeterminant.pp,RulingDeterminant.qq,
      RulingDeterminant.pqPlus,RulingDeterminant.pqMinus,
      RulingDeterminant.wSquare,RulingDeterminant.j5,RulingDeterminant.j6,
      RulingDeterminant.j12,RulingDeterminant.j13,
      ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen,
      ellN,alphaN,betaN,aN,bN,xN,scale0,cgDen,
      graphEntry,VN,NN,adj,F,lvN,hn,dn,BN,ON,tr,det,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ,
      Fin.prod_univ_succ,List.map_cons,List.sum_cons] <;> ring

theorem coefficient_2 (p : Base K) (j : Fin 4) : coefficient p 2 j=0 := by
  fin_cases j
  · exact cert_2_0 p
  · exact cert_2_1 p
  · exact cert_2_2 p
  · exact cert_2_3 p

theorem total_2 (p : Base K) : total p 2=0 := by
  rw [total_coefficient]
  simp only [coefficient_2,mul_zero,Finset.sum_const_zero]

end Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient
