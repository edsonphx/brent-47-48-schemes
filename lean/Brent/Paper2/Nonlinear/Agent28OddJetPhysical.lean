import Brent.Paper2.Nonlinear.Agent28OddJetDonor

/-! Bind the cancelled affine polynomial jet to the uncancelled
physical mixing coefficient. The latter uses the original donor
numerator, physical S multiplier, and reciprocal root separation.
The proof never assumes a vanishing odd commutator. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent28OddJetPhysical

open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualOddJetTransport FirstJetPath
open Agent28OddJetClearing Agent28OddJetDonor
open Worker01
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def cj (a : K) : DualNumber K := ⟨a,0⟩

def sep (p l m : K) : DualNumber K :=
  Worker04.root p m l-Worker04.root p l m

def sepInv (p l m : K) : DualNumber K :=
  Worker17.reciprocal (m-l)
    (Worker04.velocity p m l-Worker04.velocity p l m)

def denJet (p l m : K) : DualNumber K :=
  1+cj p*Worker04.root p l m

def numJet (b : GraphBase K) (p l m : K) : DualNumber K :=
  -(Worker04.root p l m+cj (cg b.physical+b.A*p))

theorem den_num (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    denJet p l m*Worker04.root p m l=numJet b p l m :=
  Worker04.moving_mobius b p l m hne hs hp

theorem sep_cancel (p l m : K) (hne : l≠m) :
    sep p l m*sepInv p l m=1 :=
  Worker17.moving_difference_unit p l m hne

/-- This is the left odd affine coefficient before any donor
cancellation. The dual evaluation of the original scalar slot is
(m Ea-Ec)/(m-l), and the three matrix slots give donorJet. -/
def physicalT (b : GraphBase K) (p l m : K) (h : Fin 2) : JM :=
  sepInv p l m •
    ((Worker04.root p m l*cj (Ea b)-cj (Ec b)) • Rconst b h+
      epsL b p*donorJet b m (Worker04.velocity p m l) h)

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
  simp only [Worker24.dj_sub,dj_smul,dj_add,dj_mul,zero_smul,
    zero_add,add_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_smul]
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
    Ljet b l (Worker04.velocity p l m)*epsL b p*
      donorJet b m (Worker04.velocity p m l) h=
      dj (Lrow b 0) 0*
        (Worker04.root p m l • dj (Ba b h) 0-dj (Bc b h) 0)+
      dj (Lrow b 1) 0*
        ((Worker04.root p m l+cj (cg b.physical)) • dj (Bc b h) 0-
          cj b.A • dj (Ba b h) 0) := by
  rw [weighted_donorJet b u p l m hne hs hp hd hQ href hr he h,
    mul_assoc,Q_V_jet b u hd href hr he]
  rw [Matrix.mul_add,Matrix.mul_sub,← mul_assoc (dj (Lrow b 1) 0),
    dj_mul,← Lrow_X b u.physical hd,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  rfl

theorem weighted_physicalT (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    sep p l m • (Ljet b l (Worker04.velocity p l m)*physicalT b p l m h)=
      (Worker04.root p m l*cj (Ea b)-cj (Ec b)) •
        (Ljet b l (Worker04.velocity p l m)*Rconst b h)+
      dj (Lrow b 0) 0*
        (Worker04.root p m l • dj (Ba b h) 0-dj (Bc b h) 0)+
      dj (Lrow b 1) 0*
        ((Worker04.root p m l+cj (cg b.physical)) • dj (Bc b h) 0-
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
    denJet p l m*(Worker04.root p m l*cj (Ea b)-cj (Ec b))=
      cj ((p*cg b.physical+b.A*p^2-1)*Ec b) := by
  have ha : Ea b= -p*Ec b := by linear_combination hRatio
  rw [ha]
  have hc : cj (-p*Ec b)= -(cj p*cj (Ec b)) := by
    apply TrivSqZeroExt.ext <;>
      simp [cj,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]
  rw [hc]
  calc
    _ = -(denJet p l m*Worker04.root p m l)*cj p*cj (Ec b)-
        denJet p l m*cj (Ec b) := by ring
    _ = _ := by
      rw [den_num b p l m hne hs hp]
      unfold denJet numJet
      apply TrivSqZeroExt.ext <;>
        simp [cj,Worker04.root,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,
          smul_eq_mul] <;> ring

/-- Direct dual evaluation of the affine, pole-cleared polynomial.
This uses its actual slope, rather than differentiating a fitted
sample of the coefficient. -/
theorem affine_F_jet (b : GraphBase K) (p l m : K) (h : Fin 2) :
    Fjet b p l (Worker04.velocity p l m) h=
      cj ((p*cg b.physical+b.A*p^2-1)*Ec b) •
        (Ljet b l (Worker04.velocity p l m)*Rconst b h)+
      dj (Lrow b 0) 0*
        (numJet b p l m • dj (Ba b h) 0-denJet p l m • dj (Bc b h) 0)+
      dj (Lrow b 1) 0*
        ((numJet b p l m+cj (cg b.physical)*denJet p l m) •
          dj (Bc b h) 0-(cj b.A*denJet p l m) • dj (Ba b h) 0) := by
  let dx := Worker04.velocity p l m
  have hn : numJet b p l m=(⟨rulingN b p l,-dx⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;> simp [numJet,cj,Worker04.root,rulingN,dx]
  have hd : denJet p l m=(⟨rulingD p l,p*dx⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;>
      simp [denJet,cj,Worker04.root,rulingD,dx,TrivSqZeroExt.fst_mul,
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
  rw [Fjet,Worker03.rulingF_jet,Ljet,Worker14.l_jet,Rconst,hng,had,hn,hd]
  simp only [cj,dj_smul,dj_mul,Worker24.dj_sub,dj_add,Matrix.mul_zero,
    Matrix.zero_mul,zero_smul,add_zero,zero_add,ActualDonorCancellation.Lfull_affine]
  unfold rulingF
  congr 1
  rw [Worker03.rulingF_slope_explicit]
  simp only [smul_add,smul_sub,smul_smul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul]
  module

/-- Complete binding of the uncancelled physical odd mixing jet
to e(x) L_x T_h(x), with the moving reciprocal accounted for. -/
theorem physical_F_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hRatio : Ea b+p*Ec b=0) (h : Fin 2) :
    Fjet b p l (Worker04.velocity p l m) h=
      Ejet b p l (Worker04.velocity p l m) •
        (Ljet b l (Worker04.velocity p l m)*physicalT b p l m h) := by
  rw [Ejet,Worker17.moving_e b p l m hne hs hp]
  change _=(denJet p l m*sep p l m) •
    (Ljet b l (Worker04.velocity p l m)*physicalT b p l m h)
  rw [← smul_smul,weighted_physicalT b u p l m hne hs hp hd hQ href hr he h,
    affine_F_jet]
  simp only [smul_add,smul_sub,smul_smul,← Matrix.mul_smul,
    scalar_cancel b p l m hne hs hp hRatio,den_num b p l m hne hs hp]
  simp only [mul_add,mul_comm (denJet p l m) (cj (cg b.physical)),
    mul_comm (denJet p l m) (cj b.A)]
  abel

end
end Brent.Paper2.Nonlinear.Receiving.Agent28OddJetPhysical
