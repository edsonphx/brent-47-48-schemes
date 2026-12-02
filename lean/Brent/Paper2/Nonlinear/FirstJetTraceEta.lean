import Brent.Paper2.Nonlinear.FirstJetCrossData
import Brent.Paper2.Nonlinear.FirstJetTraceFactors
import Mathlib.Tactic.LinearCombination

/-! An eta expression for the original first-jet trace numerator.
Four graph-polynomial certificates retain the original source slots,
eta data and ruling numerator. No source or graph scalar is cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient FirstJetCrossPolynomial FirstJetTraceFactors
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def etaLinearForm (p : Base K) : K :=
  p.A*(p.z+1)^2*EtaDivisionData.etaDen p+
    etaNumer p 0 1-p.A*etaNumer p 1 0

def etaLinearSlot (p : Base K) (j : Fin 4) : K :=
  6*p.A*(p.z+1)^2*dslot p j+etaSlot p j 0 1-p.A*etaSlot p j 1 0

theorem etaLinear_slots (p : Base K) :
    6*etaLinearForm p=∑ j : Fin 4,slot p j*etaLinearSlot p j := by
  have hb := congrArg (fun M : M2 (K:=K) => M 0 1) (eta_slots p)
  have hc := congrArg (fun M : M2 (K:=K) => M 1 0) (eta_slots p)
  simp only [Fin.sum_univ_four,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hb hc
  rw [etaLinearForm,D_slots]
  simp only [etaLinearSlot,Fin.sum_univ_four]
  linear_combination hb-p.A*hc

local macro "trace_eta_certificate" : tactic =>
  `(tactic| (
    unfold ellNum
    rw [traceM_factor,traceB_factor]
    simp [traceW,wslot,zslot,Zsamples,Zsum,zword,Lword,projection,
      etaLinearSlot,etaSlot,etaSamples,etaProjection,atDonor,
      traceWeight,scale0,ratioN,ratioD,
      RulingDeterminant.ratioNum,RulingDeterminant.ratioDen,
      ellN,alphaN,betaN,aN,bN,xN,VN,NN,adj,F,lvN,hn,dn,BN,ON,tr,det,
      dslot,RulingDeterminant.pp,RulingDeterminant.qq,
      RulingDeterminant.pqPlus,RulingDeterminant.pqMinus,
      RulingDeterminant.wSquare,RulingDeterminant.j5,RulingDeterminant.j6,
      RulingDeterminant.j12,RulingDeterminant.j13,
      etaNumer,EtaDivisionData.f10P,EtaDivisionData.f16P,
      EtaDivisionData.f17P,EtaDivisionData.f18P,
      EtaDivisionData.f10Terms,EtaDivisionData.f16Terms,
      EtaDivisionData.f17Terms,EtaDivisionData.f18Terms,EtaDivisionData.value,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,
      DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,
      Fin.sum_univ_succ,Fin.prod_univ_succ,List.map_cons,List.sum_cons] <;> ring))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficient_zero (p : Base K) :
    ellNum p 0=4*scale0 p*traceM p*F p*xN p*etaLinearSlot p 0 := by
  trace_eta_certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficient_one (p : Base K) :
    ellNum p 1=4*scale0 p*traceM p*F p*xN p*etaLinearSlot p 1 := by
  trace_eta_certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficient_two (p : Base K) :
    ellNum p 2=4*scale0 p*traceM p*F p*xN p*etaLinearSlot p 2 := by
  trace_eta_certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficient_three (p : Base K) :
    ellNum p 3=4*scale0 p*traceM p*F p*xN p*etaLinearSlot p 3 := by
  trace_eta_certificate

theorem ellNum_factor (p : Base K) (j : Fin 4) :
    ellNum p j=4*scale0 p*traceM p*F p*xN p*etaLinearSlot p j := by
  fin_cases j
  · exact coefficient_zero p
  · exact coefficient_one p
  · exact coefficient_two p
  · exact coefficient_three p

theorem Ltotal_factor (p : Base K) :
    Ltotal p=24*scale0 p*traceM p*F p*xN p*etaLinearForm p := by
  calc
    _ = (4*scale0 p*traceM p*F p*xN p)*
        (∑ j : Fin 4,slot p j*etaLinearSlot p j) := by
      simp only [Ltotal,Fin.sum_univ_four,ellNum_factor]
      ring
    _ = _ := by
      rw [← etaLinear_slots]
      ring

theorem traceN_factor (p : Base K) :
    2*(p.z+1)*traceN p=scale p*tm p*F p*xN p*etaLinearForm p := by
  let T := ∑ i : Fin 4,traceWeight p i*
    (VN p 1 0*Wtotal p 0 i+VN p 1 1*Wtotal p 1 i)
  have htw : 12*tw p=p.s*p.r^2*T := by
    dsimp only [T]
    rw [tw,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h0 := Wsum_slots p 0 i
    have h1 := Wsum_slots p 1 i
    change 12*Wsum p 0 i=p.s*p.r^2*Wtotal p 0 i at h0
    change 12*Wsum p 1 i=p.s*p.r^2*Wtotal p 1 i at h1
    linear_combination traceWeight p i*VN p 1 0*h0+
      traceWeight p i*VN p 1 1*h1
  have htotal : Ltotal p=p.A*cgDen p*T+
      48*(p.z+1)*scale0 p*ratioD p*EtaDivisionData.etaDen p*traceB p := by
    rw [D_slots]
    simp [Ltotal,ellNum,traceW,Wtotal,T,Fin.sum_univ_four]
    ring
  have htrace : 12*traceN p=p.s*p.r^2*Ltotal p := by
    rw [traceN,htotal,wd,scale_factor,tb]
    linear_combination (p.A*cgDen p)*htw
  rw [Ltotal_factor] at htrace
  have hz : (6 : K)*(2*(p.z+1)*traceN p-
      scale p*tm p*F p*xN p*etaLinearForm p)=0 := by
    rw [scale_factor,tm]
    linear_combination (p.z+1)*htrace
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))

end Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta
