import Brent.Paper2.Nonlinear.MovingQuadraticNumeratorDerivative

/-! Exact clearing in the normalized moving-root chart.  In particular
the Pfaffian normalization is a moving scalar, not a constant.
The normalized jet is defined through the already cancelled donor
numerator. Identification with the uncancelled source jet is a
separate obligation; this module does not assert coefficient closure. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddJetClearing

open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualOddJetTransport ActualAffineInverse ActualNumerators
open FirstJetPath RulingPolynomialJets CubicBalance SourceAffineBinding
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

abbrev JM := Matrix (Fin 8) (Fin 8) (DualNumber K)

def gramVelocity (b : GraphBase K) (x v : K) : M8 (K:=K) :=
  Lfull b x*(v • R b.physical 1)+
    (v • ActualDonorDivision.Lrow b 1)*PhysicalReference.refR b x

def pgVelocity (b : GraphBase K) (x v : K) : K :=
  SourceAlternating.mixed (block (Gfull b x) 0)
    (block (gramVelocity b x v) 0)

/-- The six-entry Pfaffian over the dual-number ring, including
both terms in the derivative of each product. -/
theorem pg_jet (b : GraphBase K) (x v : K) :
    SkewProduct.pf (fun i : Fin 6 =>
      (⟨SourceAlternating.entries (block (Gfull b x) 0) i,
        SourceAlternating.entries (block (gramVelocity b x v) 0) i⟩ :
        DualNumber K)) =
      ⟨pg b x, pgVelocity b x v⟩ := by
  apply TrivSqZeroExt.ext <;>
    simp [pg,pgVelocity,SourceAlternating.pf,SourceAlternating.entries,
      SourceAlternating.mixed,SkewProduct.pf,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul] <;> ring

def Ejet (b : GraphBase K) (p x v : K) : DualNumber K :=
  polyJet (ePoly b p) x v

def Pjet (b : GraphBase K) (x v : K) : DualNumber K :=
  ⟨pg b x,pgVelocity b x v⟩

def Einv (b : GraphBase K) (p x v : K) : DualNumber K :=
  MovingRootInverseJets.reciprocal (e b p x) (v*(-2-2*p*x))

def Pinv (b : GraphBase K) (x v : K) : DualNumber K :=
  MovingRootInverseJets.reciprocal (pg b x) (pgVelocity b x v)

theorem E_cancel (b : GraphBase K) (p x v : K) (he : e b p x≠0) :
    Ejet b p x v*Einv b p x v=1 := by
  rw [Ejet,AffineRulingJets.ePoly_jet,Einv]
  exact MovingRootInverseJets.reciprocal_right _ _ he

theorem P_cancel (b : GraphBase K) (x v : K)
    (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    Pjet b x v*Pinv b x v=1 := by
  exact MovingRootInverseJets.reciprocal_right _ _ (pfG_ne b x hR hL 0)

def Ljet (b : GraphBase K) (x v : K) : JM :=
  matrixJet (lPoly b) x v

def Linv (b : GraphBase K) (x v : K) : JM :=
  MovingRootInverseJets.inverseJet (Lfull b x) (v • ActualDonorDivision.Lrow b 1)

theorem L_cancel (b : GraphBase K) (x v : K) (hL : (Lfull b x).det≠0) :
    Ljet b x v*Linv b x v=1 := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet,Linv,MovingRootInverseJets.inverseJet_right _ _ hL]
  ext i j
  by_cases h : i=j <;> simp [dj,Matrix.one_apply,h]

def Fjet (b : GraphBase K) (p x v : K) (h : Fin 2) : JM :=
  matrixJet (fPoly b p h) x v

def Gjet (b : GraphBase K) (x v : K) : JM :=
  matrixJet (padjPoly (lPoly b*rPoly b)) x v

def Zjet (b : GraphBase K) : JM :=
  dj (padj (PhysicalReference.weightedZ b)) 0

def Rconst (b : GraphBase K) (h : Fin 2) : JM :=
  dj (R b.physical (oddIndex h)) 0

def Tjet (b : GraphBase K) (p x v : K) (h : Fin 2) : JM :=
  Einv b p x v • (Linv b x v*Fjet b p x v h)

def J0jet (b : GraphBase K) (x v : K) : JM :=
  Pinv b x v • (Gjet b x v*Ljet b x v)

def J1jet (b : GraphBase K) (x v : K) : JM :=
  Pinv b x v • (Zjet b*Ljet b x v)

theorem F_clearing (b : GraphBase K) (p x v : K) (h : Fin 2)
    (he : e b p x≠0) (hL : (Lfull b x).det≠0) :
    Fjet b p x v h=Ejet b p x v • (Ljet b x v*Tjet b p x v h) := by
  rw [Tjet,Matrix.mul_smul,smul_smul,E_cancel b p x v he,
    ← mul_assoc,L_cancel b x v hL,one_mul,one_smul]

theorem J0_clearing (b : GraphBase K) (x v : K)
    (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    Gjet b x v*Ljet b x v=Pjet b x v • J0jet b x v := by
  rw [J0jet,smul_smul,P_cancel b x v hR hL,one_smul]

theorem J1_clearing (b : GraphBase K) (x v : K)
    (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    Zjet b*Ljet b x v=Pjet b x v • J1jet b x v := by
  rw [J1jet,smul_smul,P_cancel b x v hR hL,one_smul]

theorem H_binding (b : GraphBase K) (x v : K) (h : Fin 2) :
    matrixJet (gsPoly b h) x v=Ljet b x v*Rconst b h := by
  rw [gsPoly,matrixJet_mul,matrixJet_const,Ljet,Rconst]

def axisJet (b : GraphBase K) (p x v : K) : JM :=
  let T := Tjet b p x v
  let J0 := J0jet b x v
  let J1 := J1jet b x v
  let R := Rconst b
  T 0*J0*T 1+T 0*J1*R 1+R 0*J1*T 1-
    (T 1*J0*T 0+T 1*J1*R 0+R 1*J1*T 0)

/-- The actual polynomial jet is the pole-cleared normalized
quadratic axis jet, as an identity in the dual-number ring.
No first-jet vanishing or rank assumption occurs here. -/
theorem k2_clearing (b : GraphBase K) (p x v : K)
    (he : e b p x≠0)
    (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    matrixJet (k2Poly b p) x v=
      (Ejet b p x v^2*Pjet b x v) • (Ljet b x v*axisJet b p x v) := by
  let E := Ejet b p x v
  let P := Pjet b x v
  let L := Ljet b x v
  let F := Fjet b p x v
  let T := Tjet b p x v
  let G := Gjet b x v
  let Z := Zjet b
  let R := Rconst b
  let J0 := J0jet b x v
  let J1 := J1jet b x v
  have hf (i : Fin 2) : F i=E • (L*T i) :=
    F_clearing b p x v i he hL
  have hg : G*L=P • J0 := J0_clearing b x v hR hL
  have hz : Z*L=P • J1 := J1_clearing b x v hR hL
  have h0 (i j : Fin 2) :
      F i*G*F j=(E^2*P) • (L*(T i*J0*T j)) := by
    rw [hf i,hf j,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_assoc (L*T i) G,← mul_assoc G L, hg,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [pow_two,mul_assoc]
  have h1 (i j : Fin 2) :
      F i*Z*(L*R j)=(E*P) • (L*(T i*J1*R j)) := by
    rw [hf i,Matrix.smul_mul,Matrix.smul_mul,
      mul_assoc (L*T i) Z,← mul_assoc Z L,hz,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [mul_assoc]
  have h2 (i j : Fin 2) :
      (L*R i)*Z*F j=(E*P) • (L*(R i*J1*T j)) := by
    rw [hf j,Matrix.mul_smul,mul_assoc (L*R i) Z,
      ← mul_assoc Z L,hz,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [mul_assoc]
  rw [k2_jet_expansion]
  dsimp only
  simp_rw [H_binding]
  change F 0*G*F 1-F 1*G*F 0+
    E • (F 0*Z*(L*R 1)+(L*R 0)*Z*F 1-
      F 1*Z*(L*R 0)-(L*R 1)*Z*F 0)=_
  rw [h0 0 1,h0 1 0,h1 0 1,h2 0 1,h1 1 0,h2 1 0]
  change _=(E^2*P) • (L*(T 0*J0*T 1+T 0*J1*R 1+R 0*J1*T 1-
    (T 1*J0*T 0+T 1*J1*R 0+R 1*J1*T 0)))
  simp only [Matrix.mul_add,Matrix.mul_sub,smul_add,smul_sub,
    smul_smul,pow_two,mul_assoc]
  module

/-- At an actual graph root the clearing scalar has nonzero
constant term; its derivative retains the moving root separation. -/
theorem moving_E_unit (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hn : p*cg b.physical+b.A*p^2-1≠0) :
    e b p l≠0 := by
  have hm : rulingD p l*m=rulingN b p l := by
    unfold rulingD rulingN
    linear_combination hs+p*hp
  rw [e_root b p l m hm]
  exact mul_ne_zero (rulingD_ne b p l m hm hn) (sub_ne_zero.mpr hne.symm)

theorem moving_k2_clearing (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hn : p*cg b.physical+b.A*p^2-1≠0)
    (hR : (PhysicalReference.refR b l).det≠0)
    (hL : (Lfull b l).det≠0) :
    let v := MovingRulingRootJets.velocity p l m
    matrixJet (k2Poly b p) l v=
      (Ejet b p l v^2*Pjet b l v) • (Ljet b l v*axisJet b p l v) :=
  k2_clearing b p l _ (moving_E_unit b p l m hne hs hp hn) hR hL

end
end Brent.Paper2.Nonlinear.Receiving.OddJetClearing
