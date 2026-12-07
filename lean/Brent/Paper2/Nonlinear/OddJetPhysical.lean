import Brent.Paper2.Nonlinear.OddJetDonor

/-! Bind the cancelled affine polynomial jet to the uncancelled
physical mixing coefficient. The latter uses the original donor
numerator, physical S multiplier, and reciprocal root separation.
The proof never assumes a vanishing odd commutator. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddJetPhysical

open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualOddJetTransport FirstJetPath
open OddJetClearing OddJetDonor
open RulingPolynomialJets
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def cj (a : K) : DualNumber K := ⟨a,0⟩

def sep (p l m : K) : DualNumber K :=
  MovingRulingRootJets.root p m l-MovingRulingRootJets.root p l m

def sepInv (p l m : K) : DualNumber K :=
  MovingRootInverseJets.reciprocal (m-l)
    (MovingRulingRootJets.velocity p m l-MovingRulingRootJets.velocity p l m)

def denJet (p l m : K) : DualNumber K :=
  1+cj p*MovingRulingRootJets.root p l m

def numJet (b : GraphBase K) (p l m : K) : DualNumber K :=
  -(MovingRulingRootJets.root p l m+cj (cg b.physical+b.A*p))

theorem den_num (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    denJet p l m*MovingRulingRootJets.root p m l=numJet b p l m :=
  MovingRulingRootJets.moving_mobius b p l m hne hs hp

theorem sep_cancel (p l m : K) (hne : l≠m) :
    sep p l m*sepInv p l m=1 :=
  MovingRootInverseJets.moving_difference_unit p l m hne

/-- This is the left odd affine coefficient before any donor
cancellation. The dual evaluation of the original scalar slot is
(m Ea-Ec)/(m-l), and the three matrix slots give donorJet. -/
def physicalT (b : GraphBase K) (p l m : K) (h : Fin 2) : JM :=
  sepInv p l m •
    ((MovingRulingRootJets.root p m l*cj (Ea b)-cj (Ec b)) • Rconst b h+
      epsL b p*donorJet b m (MovingRulingRootJets.velocity p m l) h)

theorem Q_V_jet (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (x dx : K) (h : Fin 2) :
    dj (Q b) 0*Vjet b x dx h=
      dj (X b) 0*
        ((⟨x,dx⟩ : DualNumber K) • dj (Ba b h) 0-dj (Bc b h) 0)+
      (⟨x+cg b.physical,dx⟩ : DualNumber K) • dj (Bc b h) 0-
      cj b.A • dj (Ba b h) 0 := by
  have hdiv := actual_division b u hd href hr he h
  unfold Vjet cj
  simp only [MovingQuadraticNumeratorDerivative.dj_sub,dj_smul,dj_add,dj_mul,zero_smul,
    zero_add,add_zero,mul_zero,zero_mul,Matrix.mul_smul]
  rw [Q_V b u hd href hr he,hdiv]
  congr 1
  simp only [smul_add,Matrix.mul_smul]
  module

theorem weighted_QV (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    Ljet b l (MovingRulingRootJets.velocity p l m)*epsL b p*
      donorJet b m (MovingRulingRootJets.velocity p m l) h=
      dj (Lrow b 0) 0*
        (MovingRulingRootJets.root p m l • dj (Ba b h) 0-dj (Bc b h) 0)+
      dj (Lrow b 1) 0*
        ((MovingRulingRootJets.root p m l+cj (cg b.physical)) • dj (Bc b h) 0-
          cj b.A • dj (Ba b h) 0) := by
  rw [weighted_donorJet b u p l m hne hs hp hd hQ href hr he h,
    mul_assoc,Q_V_jet b u hd href hr he]
  have hrow : dj (Lrow b 1) 0*dj (X b) 0=dj (Lrow b 0) 0 := by
    rw [dj_mul,← Lrow_X b u.physical hd,mul_zero,zero_mul,add_zero]
  have hroot : MovingRulingRootJets.root p m l+cj (cg b.physical)=
      (⟨m+cg b.physical,MovingRulingRootJets.velocity p m l⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;> simp [MovingRulingRootJets.root,cj]
  rw [hroot]
  calc
    _ = (dj (Lrow b 1) 0*dj (X b) 0)*
        (MovingRulingRootJets.root p m l • dj (Ba b h) 0-dj (Bc b h) 0)+
        dj (Lrow b 1) 0*
          ((⟨m+cg b.physical,MovingRulingRootJets.velocity p m l⟩ : DualNumber K) •
            dj (Bc b h) 0-cj b.A • dj (Ba b h) 0) := by
      noncomm_ring
    _ = _ := by rw [hrow]

theorem weighted_physicalT (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    sep p l m • (Ljet b l (MovingRulingRootJets.velocity p l m)*physicalT b p l m h)=
      (MovingRulingRootJets.root p m l*cj (Ea b)-cj (Ec b)) •
        (Ljet b l (MovingRulingRootJets.velocity p l m)*Rconst b h)+
      dj (Lrow b 0) 0*
        (MovingRulingRootJets.root p m l • dj (Ba b h) 0-dj (Bc b h) 0)+
      dj (Lrow b 1) 0*
        ((MovingRulingRootJets.root p m l+cj (cg b.physical)) • dj (Bc b h) 0-
          cj b.A • dj (Ba b h) 0) := by
  rw [physicalT,Matrix.mul_smul,smul_smul,sep_cancel p l m hne,one_smul,
    Matrix.mul_add,Matrix.mul_smul,← mul_assoc,
    weighted_QV b u p l m hne hs hp hd hQ href hr he h]
  abel

/-- The scalar boundary relation is preserved by the two moving
roots, including the nilpotent term of the Mobius denominator. -/
theorem scalar_cancel (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hRatio : Ea b+p*Ec b=0) :
    denJet p l m*(MovingRulingRootJets.root p m l*cj (Ea b)-cj (Ec b))=
      cj ((p*cg b.physical+b.A*p^2-1)*Ec b) := by
  have ha : Ea b= -p*Ec b := by linear_combination hRatio
  rw [ha]
  have hc : cj (-p*Ec b)= -(cj p*cj (Ec b)) := by
    apply TrivSqZeroExt.ext <;>
      simp [cj,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]
  rw [hc]
  calc
    _ = -(denJet p l m*MovingRulingRootJets.root p m l)*cj p*cj (Ec b)-
        denJet p l m*cj (Ec b) := by ring
    _ = _ := by
      rw [den_num b p l m hne hs hp]
      unfold denJet numJet
      apply TrivSqZeroExt.ext <;>
        simp [cj,MovingRulingRootJets.root,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,
          smul_eq_mul] <;> ring

/-- Direct dual evaluation of the affine, pole-cleared polynomial.
This uses its actual slope, rather than differentiating a fitted
sample of the coefficient. -/
theorem affine_F_jet (b : GraphBase K) (p l m : K) (h : Fin 2) :
    Fjet b p l (MovingRulingRootJets.velocity p l m) h=
      cj ((p*cg b.physical+b.A*p^2-1)*Ec b) •
        (Ljet b l (MovingRulingRootJets.velocity p l m)*Rconst b h)+
      dj (Lrow b 0) 0*
        (numJet b p l m • dj (Ba b h) 0-denJet p l m • dj (Bc b h) 0)+
      dj (Lrow b 1) 0*
        ((numJet b p l m+cj (cg b.physical)*denJet p l m) •
          dj (Bc b h) 0-(cj b.A*denJet p l m) • dj (Ba b h) 0) := by
  let dx := MovingRulingRootJets.velocity p l m
  have hn : numJet b p l m=(⟨rulingN b p l,-dx⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;> simp [numJet,cj,MovingRulingRootJets.root,rulingN,dx]
  have hd : denJet p l m=(⟨rulingD p l,p*dx⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;>
      simp [denJet,cj,MovingRulingRootJets.root,rulingD,dx,TrivSqZeroExt.fst_mul,
        DualNumber.snd_mul,smul_eq_mul,mul_comm]
  have hng : numJet b p l m+cj (cg b.physical)*denJet p l m=
      (⟨rulingN b p l+cg b.physical*rulingD p l,
        -dx+cg b.physical*(p*dx)⟩ : DualNumber K) := by
    rw [hn,hd]
    apply TrivSqZeroExt.ext <;>
      simp [cj,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,mul_comm]
  have had : cj b.A*denJet p l m=
      (⟨b.A*rulingD p l,b.A*(p*dx)⟩ : DualNumber K) := by
    rw [hd]
    apply TrivSqZeroExt.ext <;>
      simp [cj,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,mul_comm]
  rw [Fjet,AffineRulingJets.rulingF_jet,Ljet,MovingPfaffianAdjugate.l_jet,Rconst,hng,had,hn,hd]
  simp only [cj,dj_smul,dj_mul,MovingQuadraticNumeratorDerivative.dj_sub,dj_add,mul_zero,
    zero_mul,zero_smul,add_zero,zero_add,ActualDonorCancellation.Lfull_affine]
  simp only [rulingF,AffineRulingJets.rulingF_slope_explicit,smul_add,smul_sub,
    smul_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul]
  congr 1 <;> module

/-- Complete binding of the uncancelled physical odd mixing jet
to e(x) L_x T_h(x), with the moving reciprocal accounted for. -/
theorem physical_F_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hRatio : Ea b+p*Ec b=0) (h : Fin 2) :
    Fjet b p l (MovingRulingRootJets.velocity p l m) h=
      Ejet b p l (MovingRulingRootJets.velocity p l m) •
        (Ljet b l (MovingRulingRootJets.velocity p l m)*physicalT b p l m h) := by
  rw [Ejet,MovingRootInverseJets.moving_e b p l m hne hs hp]
  change _=(denJet p l m*sep p l m) •
    (Ljet b l (MovingRulingRootJets.velocity p l m)*physicalT b p l m h)
  rw [← smul_smul,weighted_physicalT b u p l m hne hs hp hd hQ href hr he h,
    affine_F_jet]
  have hnum := den_num b p l m hne hs hp
  have hsum : denJet p l m*(MovingRulingRootJets.root p m l+cj (cg b.physical))=
      numJet b p l m+cj (cg b.physical)*denJet p l m := by
    calc
      _ = denJet p l m*MovingRulingRootJets.root p m l+
          cj (cg b.physical)*denJet p l m := by ring
      _ = _ := by rw [hnum]
  have hA : denJet p l m*cj b.A=cj b.A*denJet p l m := mul_comm _ _
  simp only [Matrix.mul_sub,Matrix.mul_smul,smul_add,smul_sub,smul_smul,
    scalar_cancel b p l m hne hs hp hRatio,hnum,hsum,hA]
  abel

end
end Brent.Paper2.Nonlinear.Receiving.OddJetPhysical
