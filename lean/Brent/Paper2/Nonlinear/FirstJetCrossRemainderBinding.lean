import Brent.Paper2.Nonlinear.FirstJetCrossQuotientData
import Brent.Paper2.Nonlinear.FirstJetTraceEta
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSplit
import Brent.Paper2.Nonlinear.DonorEvenResolvent
import Brent.Paper2.Nonlinear.DonorEvenExchange
import Brent.Paper2.Nonlinear.DonorDivisionResidue
import Brent.Paper2.Nonlinear.GraphFrameDeterminants
import Mathlib.Tactic.LinearCombination

/-! Exact transfer from the original cross quotient to its smaller remainder.
All scalar factors are multiplied through, including on singular graph and
source loci. Only previously established polynomial identities are used. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection DonorDivisionBoundary
open DonorDivisionPolynomial DonorResolventSourcePolynomial
open FirstJetSlots FirstJetCoefficient FirstJetCrossPolynomial FirstJetCrossQuotient
open FirstJetTraceEta FirstJetGraphDirections
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenEta (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  VN p h 0 •
    ((2*p.A*(p.z+1)*cgDen p) • reducedW p 0-
      (scale0 p*F p*xN p*etaLinearForm p) • DonorPolynomial.P p 0)+
  VN p h 1 •
    ((2*p.A*(p.z+1)*cgDen p) • reducedW p 1+
      (scale0 p*(2*(p.z+1)*ratioD p*EtaDivisionData.etaDen p-
        F p*xN p*etaLinearForm p)) • DonorPolynomial.P p 1)

def oddEta (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  adj (NN p) h 0 •
    ((2*p.A^2*(p.z+1)^2*cgDen p) • reducedW p 2+
      (p.A*lvN p*scale0 p*xN p*etaLinearForm p) • DonorPolynomial.P p 2)+
  adj (NN p) h 1 •
    ((2*p.A^2*(p.z+1)^2*cgDen p) • reducedW p 3+
      (p.A*lvN p*scale0 p*xN p*etaLinearForm p) • DonorPolynomial.P p 3)-
  (2*scale0 p*ratioD p) • mix p (etaPart p) h

private theorem scale0_determinant (p : Base K) :
    scale0 p= -p.A*p.z*(p.z+2)*dn p := by
  rw [SourceTangentAtZero.dn_physical]
  unfold scale0
  ring

private theorem cgDen_xN (p : Base K) : cgDen p= -xN p := by
  simp [cgDen,xN,BN] <;> ring

theorem evenEta_factor (p : Base K) (h : Fin 2) :
    evenEta p h=(p.A*xN p*dn p*p.z*F p) • evenCore p h := by
  have hg0 :
      VN p h 0*(-p.A*cgDen p*ratioN p)+VN p h 1*(cgDen p*ratioD p)=
        (p.A*xN p*dn p*p.z^2*F p)*evenDirection p h 0 := by
    have hh := congrArg (fun M : M2 (K:=K) => M h 0) (even_numerator_factor p)
    simp [evenNumerator,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul] at hh
    simp only [ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen]
    linear_combination hh
  have hg1 :
      VN p h 0*(p.A*cgDen p*ratioD p)+
        VN p h 1*(-cgNum p*ratioD p-p.A*cgDen p*ratioN p)=
      (p.A*xN p*dn p*p.z^2*F p)*evenDirection p h 1 := by
    have hh := congrArg (fun M : M2 (K:=K) => M h 1) (even_numerator_factor p)
    simp [evenNumerator,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul] at hh
    simp only [ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen]
    linear_combination hh
  have hs := scale0_determinant p
  ext i j
  have hx := congrArg (fun M : M4 (K:=K) => M i j)
    (DonorEvenResolvent.quotient_exchange p)
  have hd := congrArg (fun M : M4 (K:=K) => M i j)
    (DonorEvenResolvent.even_identity p)
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at hx hd
  have hscale : DonorDivisionResidueQuotient.reducedScale p=scale0 p := rfl
  rw [hscale] at hd
  simp only [evenEta,evenCore,evenMix,sourceAction,reducedW,
    Matrix.mul_add,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination
    (2*p.A*(p.z+1)*cgDen p*ratioD p*VN p h 0)*hx-
    (2*(p.z+1)*ratioD p*VN p h 1)*hd+
    (2*(p.z+1)*p.A*p.w*(quotient p 0*DonorPolynomial.P p 0) i j)*hg0+
    (2*(p.z+1)*p.A*p.w*(quotient p 0*DonorPolynomial.P p 1) i j)*hg1-
    (F p*xN p*etaLinearForm p*
      (VN p h 0*DonorPolynomial.P p 0 i j+VN p h 1*DonorPolynomial.P p 1 i j))*hs

theorem oddEta_factor (p : Base K) (h : Fin 2) :
    oddEta p h=(p.A^2*xN p*dn p*lvN p*p.z) • oddCore p h := by
  have hg0 :
      p.A^2*(p.z+1)^2*xN p*ratioN p*adj (NN p) h 0+
        ratioD p*(adj (NN p) h 1*oddAN p 0 0-
          p.A*adj (NN p) h 0*oddAN p 1 0)=
      (p.A^2*xN p*dn p*lvN p*p.z^2*(p.z+1)^2)*oddDirection p h 0 := by
    have hh := congrArg (fun M : M2 (K:=K) => M h 0) (odd_numerator_factor p)
    simp [oddNumerator,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hh
    simp only [ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen]
    linear_combination hh
  have hg1 :
      p.A^2*(p.z+1)^2*xN p*ratioN p*adj (NN p) h 1+
        ratioD p*(adj (NN p) h 1*oddAN p 0 1-
          p.A*adj (NN p) h 0*oddAN p 1 1)=
      (p.A^2*xN p*dn p*lvN p*p.z^2*(p.z+1)^2)*oddDirection p h 1 := by
    have hh := congrArg (fun M : M2 (K:=K) => M h 1) (odd_numerator_factor p)
    simp [oddNumerator,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hh
    simp only [ratioN,ratioD,RulingDeterminant.ratioNum,RulingDeterminant.ratioDen]
    linear_combination hh
  have he0 : etaPart p h 0=
      adj (NN p) h 1*etaNumer p 0 0-p.A*adj (NN p) h 0*etaNumer p 1 0 := by
    simp [etaPart,Jgraph,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have he1 : etaPart p h 1=
      adj (NN p) h 1*etaNumer p 0 1-p.A*adj (NN p) h 0*etaNumer p 1 1 := by
    simp [etaPart,Jgraph,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hs := scale0_determinant p
  have hc := cgDen_xN p
  have hscale : DonorDivisionResidueQuotient.reducedScale p=scale0 p := rfl
  ext i j
  have hd0 := congrArg (fun M : M4 (K:=K) => M i j)
    (DonorDivisionResidue.quotient_zero p 0)
  have hd1 := congrArg (fun M : M4 (K:=K) => M i j)
    (DonorDivisionResidue.quotient_zero p 1)
  simp [DonorDivisionResidueQuotient.residueQuotient,mix,cNumer,hscale,
    Matrix.mul_add,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul] at hd0 hd1
  simp only [oddEta,oddCore,mix,sourceAction,reducedW,
    Matrix.mul_add,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,he0,he1]
  linear_combination
    -(2*ratioD p*adj (NN p) h 1)*hd0+
    (2*p.A*ratioD p*adj (NN p) h 0)*hd1+
    (2*p.A*p.w*(quotient p 0*DonorPolynomial.P p 2) i j)*hg0+
    (2*p.A*p.w*(quotient p 0*DonorPolynomial.P p 3) i j)*hg1+
    (2*p.A^2*(p.z+1)^2*
      (ratioD p*(p.w+p.z)*
        (adj (NN p) h 0*(quotient p 1*DonorPolynomial.P p 2) i j+
         adj (NN p) h 1*(quotient p 1*DonorPolynomial.P p 3) i j)-
       ratioN p*p.A*p.w*
        (adj (NN p) h 0*(quotient p 0*DonorPolynomial.P p 2) i j+
         adj (NN p) h 1*(quotient p 0*DonorPolynomial.P p 3) i j)))*hc+
    (p.A*lvN p*xN p*etaLinearForm p*
      (adj (NN p) h 0*DonorPolynomial.P p 2 i j+
       adj (NN p) h 1*DonorPolynomial.P p 3 i j))*hs

theorem evenQuotient_upper (p : Base K) (h : Fin 2) (i j : Fin 4) :
    evenQuotient p h 0 i j=
      (24*traceM p*p.A*(p.z+1)^2*lvN p)*evenEta p h i j := by
  simp [evenQuotient,evenEta,Fin.sum_univ_two,scalarT,scalarW,Ltotal_factor,
    reducedWEntry,baseOf,mRed,signOf,evenIndex,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem evenQuotient_lower (p : Base K) (h : Fin 2) (i j : Fin 4) :
    evenQuotient p h 1 i j=
      (24*traceM p*p.A*(p.z+1)^2*lvN p)*evenEta (flip p) h i j := by
  have hA : (flip p).A=p.A := rfl
  have hz : (flip p).z=p.z := rfl
  have hV : VN (flip p)=VN p := rfl
  have hS : scale0 (flip p)=scale0 p := rfl
  have hF : F (flip p)=F p := rfl
  have hx : xN (flip p)=xN p := rfl
  have hc : cgDen (flip p)=cgDen p := rfl
  simp [evenQuotient,evenEta,Fin.sum_univ_two,scalarT,scalarW,Ltotal_factor,
    reducedWEntry,baseOf,mRed,signOf,evenIndex,hA,hz,hV,hS,hF,hx,hc,
    ratioD_flip,SourceEtaParity.etaDen_flip,etaLinear_flip,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem oddQuotient_upper (p : Base K) (h : Fin 2) (i j : Fin 4) :
    oddQuotient p h 0 i j=
      (24*traceM p*F p*(p.z+1))*oddEta p h i j := by
  simp [oddQuotient,oddEta,mix,Fin.sum_univ_two,scalarT,scalarW,Ltotal_factor,
    reducedWEntry,baseOf,mRed,signOf,oddIndex,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- The original cross quotient is an explicit scalar multiple of the compact
remainder, even when any displayed scalar factor vanishes. -/
theorem quotient_factor (p : Base K) (h : Fin 2) (i j : Fin 4) :
    crossQuotient p h 0 i j=
      (24*traceM p*p.A^2*xN p*dn p*lvN p*p.z*F p*(p.z+1))*
        remainder p h i j := by
  have hA : (flip p).A=p.A := rfl
  have hz : (flip p).z=p.z := rfl
  have hx : xN (flip p)=xN p := rfl
  have hd : dn (flip p)=dn p := rfl
  have hF : F (flip p)=F p := rfl
  simp only [crossQuotient,sub_zero,evenQuotient_upper,evenQuotient_lower,
    oddQuotient_upper,evenEta_factor,oddEta_factor,
    Matrix.smul_apply,smul_eq_mul,hA,hz,hx,hd,hF,remainder,oddIndex]
  ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
