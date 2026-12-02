import Brent.Paper2.Nonlinear.OddJetAxisBinding

/-! Exact transport of the physical odd axis jets, with the
normalization product rule retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddDivisibility
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualOddJetTransport ActualAffineInverse FirstJetPath RulingPolynomialJets
open OddJetClearing OddJetPhysical OddJetCoefficients
open OddJetAxisBinding
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def physicalCubic (b : GraphBase K) (p l m : K) : JM :=
  let T := physicalT b p l m
  let J := J1jet b l (MovingRulingRootJets.velocity p l m)
  T 0*J*T 1-T 1*J*T 0

theorem raw_left_ccc (b : GraphBase K) (p l m : K) (i j : Fin 8) :
    (oddCoeffJet b p l m 0 i j).ccc=physicalCubic b p l m i j := by
  simp [oddCoeffJet,commRing,diff,tripleRing,inverseAffineJet,
    physicalOddAffine,physicalCubic,Matrix.sub_apply]

theorem raw_right_ddd (b : GraphBase K) (p l m : K) (i j : Fin 8) :
    (oddCoeffJet b p l m 1 i j).ddd=physicalCubic b p m l i j := by
  simp [oddCoeffJet,commRing,diff,tripleRing,inverseAffineJet,
    physicalOddAffine,physicalCubic,Matrix.sub_apply]

theorem k3_clearing (b : GraphBase K) (p x v : K)
    (he : e b p x≠0)
    (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    matrixJet (k3Poly b p) x v =
      (Ejet b p x v^2*Pjet b x v) •
        (Ljet b x v*(Tjet b p x v 0*J1jet b x v*Tjet b p x v 1-
          Tjet b p x v 1*J1jet b x v*Tjet b p x v 0)) := by
  let E := Ejet b p x v
  let P := Pjet b x v
  let L := Ljet b x v
  let F := Fjet b p x v
  let T := Tjet b p x v
  let Z := Zjet b
  let J := J1jet b x v
  have hf (i : Fin 2) : F i=E • (L*T i) :=
    F_clearing b p x v i he hL
  have hz : Z*L=P • J := J1_clearing b x v hR hL
  have hprod (i j : Fin 2) :
      F i*Z*F j=(E^2*P) • (L*(T i*J*T j)) := by
    rw [hf i,hf j,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_assoc (L*T i) Z,← mul_assoc Z L,hz,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [pow_two,mul_assoc]
  simp only [k3Poly,matrixJet_sub,matrixJet_mul,matrixJet_const]
  change F 0*Z*F 1-F 1*Z*F 0=_
  rw [hprod 0 1,hprod 1 0,Matrix.mul_sub,smul_sub]

theorem physical_k3_jet (b : GraphBase K) (u : GraphReflection.GraphOpen b)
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
    matrixJet (k3Poly b p) l v=
      (Ejet b p l v^2*Pjet b l v) •
        (Ljet b l v*physicalCubic b p l m) := by
  dsimp only
  rw [k3_clearing b p l _ (moving_E_unit b p l m hne hs hp hn) hR hL]
  have ht (h : Fin 2) :
      Tjet b p l (MovingRulingRootJets.velocity p l m) h=physicalT b p l m h :=
    physicalT_eq b u p l m hne hs hp hd hQ href hr he hRatio hn hL h
  unfold physicalCubic
  rw [ht 0,ht 1]

def jetValue (M : JM (K:=K)) : M8 (K:=K) := fun i j => (M i j).fst
def jetTangent (M : JM (K:=K)) : M8 (K:=K) := fun i j => (M i j).snd

theorem split_matrix (M : JM (K:=K)) :
    dj (jetValue M) (jetTangent M)=M := by
  ext i j
  apply TrivSqZeroExt.ext <;> rfl

/-- Vanishing of the cleared value forces vanishing of the raw
value. The derivative of the normalization is then killed by that
value, not by treating the normalization as constant. -/
theorem cleared_tangent (a a' : K) (L L' : M8 (K:=K)) (M : JM (K:=K))
    (ha : a≠0) (hL : L.det≠0)
    (hzero : jetValue ((⟨a,a'⟩ : DualNumber K) • (dj L L' * M))=0) :
    jetValue M=0 ∧
    jetTangent ((⟨a,a'⟩ : DualNumber K) • (dj L L' * M)) =
      a • (L*jetTangent M) := by
  have hprod :
      (⟨a,a'⟩ : DualNumber K) • (dj L L' * M)=
      dj (a • (L*jetValue M))
        (a • (L*jetTangent M+L'*jetValue M)+a' • (L*jetValue M)) := by
    calc
      _ = (⟨a,a'⟩ : DualNumber K) •
          (dj L L' * dj (jetValue M) (jetTangent M)) := by
            rw [split_matrix]
      _ = _ := by rw [dj_mul,dj_smul]
  rw [hprod] at hzero
  change a • (L*jetValue M)=0 at hzero
  have hz : L*jetValue M=0 := by
    ext i j
    have h := congrFun (congrFun hzero i) j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  have hv : jetValue M=0 := by
    have h := congrArg (fun A : M8 (K:=K) => inv L*A) hz
    rwa [← mul_assoc,inv_left _ hL,one_mul,mul_zero] at h
  refine ⟨hv,?_⟩
  rw [hprod]
  change a • (L*jetTangent M+L'*jetValue M)+a' • (L*jetValue M)=_
  simp [hv]

theorem normalization_jet (b : GraphBase K) (p x v : K) :
    Ejet b p x v^2*Pjet b x v =
      (⟨e b p x^2*pg b x,
        e b p x^2*pgVelocity b x v+
          2*e b p x*(v*(-2-2*p*x))*pg b x⟩ : DualNumber K) := by
  rw [Ejet,AffineRulingJets.ePoly_jet,Pjet]
  apply TrivSqZeroExt.ext <;>
    simp [pow_two,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul] <;> ring

theorem physical_k2_tangent (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hRatio : Ea b+p*Ec b=0)
    (hn : p*cg b.physical+b.A*p^2-1≠0)
    (hR : (PhysicalReference.refR b l).det≠0)
    (hL : (Lfull b l).det≠0)
    (hzero : K2 b p l=0) :
    jetValue (physicalQuadratic b p l m)=0 ∧
      MovingRulingRootJets.velocity p l m • MovingQuadraticNumeratorDerivative.k2Dot b p l =
        (e b p l^2*pg b l) • (Lfull b l*jetTangent (physicalQuadratic b p l m)) := by
  let v := MovingRulingRootJets.velocity p l m
  have h := physical_k2_jet b u p l m hne hs hp hd hQ href hr he hRatio hn hR hL
  change matrixJet (k2Poly b p) l v=
    (Ejet b p l v^2*Pjet b l v) • (Ljet b l v*physicalQuadratic b p l m) at h
  rw [normalization_jet,Ljet,MovingPfaffianAdjugate.l_jet] at h
  have hval : jetValue (matrixJet (k2Poly b p) l v)=0 := by
    ext i j
    change (matrixJet (k2Poly b p) l v i j).fst=0
    rw [k2_jet_value,hzero,Matrix.zero_apply]
  have ha : e b p l^2*pg b l≠0 :=
    mul_ne_zero (pow_ne_zero _ (moving_E_unit b p l m hne hs hp hn))
      (pfG_ne b l hR hL 0)
  rw [h] at hval
  obtain ⟨hv,ht⟩ := cleared_tangent _ _ _ _ _ ha hL hval
  refine ⟨hv,?_⟩
  rw [← ht,← h]
  ext i j
  change v*MovingQuadraticNumeratorDerivative.k2Dot b p l i j=(matrixJet (k2Poly b p) l v i j).snd
  exact (MovingQuadraticNumeratorDerivative.moving_k2_entry b p l m i j).symm

end
end Brent.Paper2.Nonlinear.Receiving.OddDivisibility
