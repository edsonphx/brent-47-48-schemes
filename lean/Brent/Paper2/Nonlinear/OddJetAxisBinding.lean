import Brent.Paper2.Nonlinear.OddJetCoefficients

/-! Identify the packed, unreduced pure-axis coefficient with the
actual pole-cleared polynomial jet. The differentiated cubic
subtraction is kept separate, since a reduced coefficient derivative
is not automatically an unreduced coefficient derivative. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddJetAxisBinding
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualOddJetTransport ActualAffineInverse FirstJetPath
open OddJetClearing OddJetPhysical OddJetCoefficients
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem L_cancel_left (b : GraphBase K) (x v : K)
    (hL : (Lfull b x).det≠0) :
    Linv b x v*Ljet b x v=1 := by
  rw [Linv,MovingRootInverseJets.inverseJet,Ljet,MovingPfaffianAdjugate.l_jet,dj_mul,inv_left _ hL]
  have h : inv (Lfull b x)*(v • ActualDonorDivision.Lrow b 1)+
      (-(inv (Lfull b x)*(v • ActualDonorDivision.Lrow b 1)*
        inv (Lfull b x)))*Lfull b x=0 := by
    rw [neg_mul,mul_assoc (inv (Lfull b x)*(v • ActualDonorDivision.Lrow b 1)),
      inv_left _ hL,mul_one,add_neg_cancel]
  rw [h]
  ext i j
  by_cases hij : i=j <;> simp [dj,Matrix.one_apply,hij]

theorem physicalT_eq (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hRatio : Ea b+p*Ec b=0)
    (hn : p*cg b.physical+b.A*p^2-1≠0)
    (hL : (Lfull b l).det≠0) (h : Fin 2) :
    Tjet b p l (MovingRulingRootJets.velocity p l m) h=physicalT b p l m h := by
  let v := MovingRulingRootJets.velocity p l m
  have hE := E_cancel b p l v (moving_E_unit b p l m hne hs hp hn)
  unfold Tjet
  rw [physical_F_binding b u p l m hne hs hp hd hQ href hr he hRatio h,
    Matrix.mul_smul,smul_smul,mul_comm (Einv b p l v),
    hE,one_smul,← mul_assoc,L_cancel_left b l v hL,one_mul]

def physicalQuadratic (b : GraphBase K) (p l m : K) : JM :=
  let T := physicalT b p l m
  let J0 := J0jet b l (MovingRulingRootJets.velocity p l m)
  let J1 := J1jet b l (MovingRulingRootJets.velocity p l m)
  let N := Rconst b
  T 0*J0*T 1+T 0*J1*N 1+N 0*J1*T 1-
    (T 1*J0*T 0+T 1*J1*N 0+N 1*J1*T 0)

theorem raw_left_cc (b : GraphBase K) (p l m : K) (i j : Fin 8) :
    (oddCoeffJet b p l m 0 i j).cc=physicalQuadratic b p l m i j := by
  simp [oddCoeffJet,commRing,diff,tripleRing,inverseAffineJet,
    physicalOddAffine,physicalQuadratic,Matrix.add_apply,Matrix.sub_apply]
  <;> ring

theorem raw_right_dd (b : GraphBase K) (p l m : K) (i j : Fin 8) :
    (oddCoeffJet b p l m 1 i j).dd=physicalQuadratic b p m l i j := by
  simp [oddCoeffJet,commRing,diff,tripleRing,inverseAffineJet,
    physicalOddAffine,physicalQuadratic,Matrix.add_apply,Matrix.sub_apply]
  <;> ring

/-- The derivative of K2 is now bound to the same raw coefficient
that is used by the 448-vector, before cubic subtraction. -/
theorem physical_k2_jet (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hRatio : Ea b+p*Ec b=0)
    (hn : p*cg b.physical+b.A*p^2-1≠0)
    (hR : (PhysicalReference.refR b l).det≠0)
    (hL : (Lfull b l).det≠0) :
    let v := MovingRulingRootJets.velocity p l m
    matrixJet (k2Poly b p) l v=
      (Ejet b p l v^2*Pjet b l v) •
        (Ljet b l v*physicalQuadratic b p l m) := by
  dsimp only
  rw [moving_k2_clearing b p l m hne hs hp hn hR hL]
  have ht (h : Fin 2) :
      Tjet b p l (MovingRulingRootJets.velocity p l m) h=physicalT b p l m h :=
    physicalT_eq b u p l m hne hs hp hd hQ href hr he hRatio hn hL h
  unfold axisJet physicalQuadratic
  rw [ht 0,ht 1]

/-- Exact correction that must be eliminated after the derivative
kernel. In particular the derivative of the pivot is retained. -/
theorem reduced_cc_correction (n q : CubicReduction.Coeff (DualNumber K)) :
    n.cc.snd=(reduceJet n q).cc.snd+(n.ccd*pivotInv q*q.cc).snd := by
  change n.cc.snd=(n.cc-(n.ccd*pivotInv q)*q.cc).snd+
    ((n.ccd*pivotInv q)*q.cc).snd
  simp <;> ring

theorem reduced_dd_correction (n q : CubicReduction.Coeff (DualNumber K)) :
    n.dd.snd=(reduceJet n q).dd.snd+(n.ccd*pivotInv q*q.dd).snd := by
  change n.dd.snd=(n.dd-(n.ccd*pivotInv q)*q.dd).snd+
    ((n.ccd*pivotInv q)*q.dd).snd
  simp <;> ring

theorem left_derivative_correction (b : GraphBase K) (p l m : K)
    (hzero : derivativeVector b p l m=0) (g : Fin 2) (i j : Fin 4) :
    (physicalQuadratic b p l m (physIndex g i) (physIndex g j)).snd=
      (((oddCoeffJet b p l m 0 (physIndex g i) (physIndex g j)).ccd*
        pivotInv (cubicJet b p l m))*(cubicJet b p l m).cc).snd := by
  have hz := derivative_entries_zero b p l m hzero g 0 2 i j
  change (actualReduced b p l m 0 (physIndex g i) (physIndex g j)).cc.snd=0 at hz
  rw [← raw_left_cc,reduced_cc_correction _ (cubicJet b p l m)]
  change (actualReduced b p l m 0 (physIndex g i) (physIndex g j)).cc.snd+_=_
  rw [hz,zero_add]

theorem right_derivative_correction (b : GraphBase K) (p l m : K)
    (hzero : derivativeVector b p l m=0) (g : Fin 2) (i j : Fin 4) :
    (physicalQuadratic b p m l (physIndex g i) (physIndex g j)).snd=
      (((oddCoeffJet b p l m 1 (physIndex g i) (physIndex g j)).ccd*
        pivotInv (cubicJet b p l m))*(cubicJet b p l m).dd).snd := by
  have hz := derivative_entries_zero b p l m hzero g 1 4 i j
  change (actualReduced b p l m 1 (physIndex g i) (physIndex g j)).dd.snd=0 at hz
  rw [← raw_right_dd,reduced_dd_correction _ (cubicJet b p l m)]
  change (actualReduced b p l m 1 (physIndex g i) (physIndex g j)).dd.snd+_=_
  rw [hz,zero_add]

end
end Brent.Paper2.Nonlinear.Receiving.OddJetAxisBinding
