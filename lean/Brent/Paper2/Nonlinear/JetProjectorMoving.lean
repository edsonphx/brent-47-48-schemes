import Brent.Paper2.Nonlinear.JetProjectorTrace

/-! The moving spectral traces are obtained by evaluating the
denominator-cleared polynomial identity at the actual dual roots.
Every scalar cancelled below has a nonzero constant part. -/
namespace Brent.Paper2.Nonlinear.Receiving.JetProjector
open PhysicalSource FirstJetPath CrossBoundary JetSpectral
open CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR weightedZ rulingRatio)
open SpectralTrace (traceGap)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def jetEval (p l m : K) (c d : DualNumber K) : P4 K →+* DualNumber K :=
  MvPolynomial.eval₂Hom RulingPolynomialJets.constHom
    (![rootJet p l m,rootJet p m l,c,d] : Fin 4 → DualNumber K)

theorem pencil_jet_left (b : GraphBase K) (p l m : K) (c d : DualNumber K) :
    (pencil b (MvPolynomial.X 0)).map (jetEval p l m c d)=
      movingR b l (rootDot p l m) := by
  rw [CrossDerivative.movingR_affine]
  ext i j
  simp [pencil,jetEval,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,dj,RulingPolynomialJets.constHom,RulingPolynomialJets.jetHom_C,constantJet]

theorem pencil_jet_right (b : GraphBase K) (p l m : K) (c d : DualNumber K) :
    (pencil b (MvPolynomial.X 1)).map (jetEval p l m c d)=
      movingR b m (rootDot p m l) := by
  rw [CrossDerivative.movingR_affine]
  ext i j
  simp [pencil,jetEval,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,dj,RulingPolynomialJets.constHom,RulingPolynomialJets.jetHom_C,constantJet]

theorem gram_jet_left (b : GraphBase K) (p l m : K) (c d : DualNumber K) :
    (gram b (MvPolynomial.X 0)).map (jetEval p l m c d)=
      movingLref b l (rootDot p l m) := by
  rw [gram,Matrix.map_mul]
  change ((pencil b (MvPolynomial.X 0)).map (jetEval p l m c d)).transpose*
    ((Om b.physical).map MvPolynomial.C).map (jetEval p l m c d)=_
  rw [pencil_jet_left,movingLref_binding,dj_constant_map]
  congr 1
  ext i j
  simp [jetEval,Matrix.map_apply]

theorem gram_jet_right (b : GraphBase K) (p l m : K) (c d : DualNumber K) :
    (gram b (MvPolynomial.X 1)).map (jetEval p l m c d)=
      movingLref b m (rootDot p m l) := by
  rw [gram,Matrix.map_mul]
  change ((pencil b (MvPolynomial.X 1)).map (jetEval p l m c d)).transpose*
    ((Om b.physical).map MvPolynomial.C).map (jetEval p l m c d)=_
  rw [pencil_jet_right,movingLref_binding,dj_constant_map]
  congr 1
  ext i j
  simp [jetEval,Matrix.map_apply]

theorem cancel_jet (a z : DualNumber K) (ha : a.fst≠0) (h : a*z=0) :
    z=0 := by
  let ai := scalarJetInv a.fst a.snd
  have hu : a*ai=1 := by
    have he : a=(⟨a.fst,a.snd⟩ : DualNumber K) := by
      apply TrivSqZeroExt.ext <;> rfl
    rw [he]
    exact scalarJetInv_mul _ _ ha
  calc
    z=(a*ai)*z := by rw [hu,one_mul]
    _=ai*(a*z) := by ring
    _=0 := by rw [h,mul_zero]

theorem moving_ruling_zero (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    rootJet p l m+rootJet p m l+constantJet (cg b.physical)+
      constantJet p*(rootJet p l m*rootJet p m l+constantJet b.A)=0 := by
  rw [rootJet_sum p _ l m hne hs,rootJet_prod p _ l m hne hp]
  apply TrivSqZeroExt.ext <;>
    simp [constantJet,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

theorem moving_cofactor_zero {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    cofactorEval ((SpectralCofactorSource.physicalCoeff b).map RulingPolynomialJets.constHom)
      (rootJet (rulingRatio b) l m) (rootJet (rulingRatio b) m l)=0 := by
  rw [cofactor_factor_map RulingPolynomialJets.constHom o]
  have h := moving_ruling_zero b (rulingRatio b) l m o.distinct hs hp
  change rootJet (rulingRatio b) l m+rootJet (rulingRatio b) m l+
    RulingPolynomialJets.constHom (cg b.physical)+RulingPolynomialJets.constHom (rulingRatio b)*
    (rootJet (rulingRatio b) l m*rootJet (rulingRatio b) m l+
      RulingPolynomialJets.constHom b.A)=0 at h
  rw [h,mul_zero]

theorem moving_certificate {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (c d : DualNumber K) :
    let p := rulingRatio b
    traceCertificate (movingR b l (rootDot p l m)) (movingR b m (rootDot p m l))
      (movingLref b l (rootDot p l m)) (movingLref b m (rootDot p m l))
      (dj (weightedZ b) 0) (constantJet (1/2 : K)) c d
      (constantJet (SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0))) 0=0 := by
  dsimp only
  let p := rulingRatio b
  let e := jetEval p l m c d
  have h := congrArg e (polynomial_certificate b o.graph.physical
    (CubicBalance.donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r hO)
  change e _=e 0 at h
  rw [traceCertificate_map,cofactorEval_map,pencil_jet_left,pencil_jet_right,
    gram_jet_left,gram_jet_right,map_zero] at h
  have hz : ((weightedZ b).map MvPolynomial.C).map e=dj (weightedZ b) 0 := by
    rw [dj_constant_map]
    ext i j
    simp [e,jetEval,Matrix.map_apply]
  have hb : ((SpectralCofactorSource.physicalCoeff b).map MvPolynomial.C).map e=
      (SpectralCofactorSource.physicalCoeff b).map RulingPolynomialJets.constHom := by
    ext i j
    simp [e,jetEval,Matrix.map_apply]
  rw [hz,hb] at h
  have he0 : e (MvPolynomial.X 0)=rootJet p l m := by simp [e,jetEval]
  have he1 : e (MvPolynomial.X 1)=rootJet p m l := by simp [e,jetEval]
  have he2 : e (MvPolynomial.X 2)=c := by simp [e,jetEval]
  have he3 : e (MvPolynomial.X 3)=d := by simp [e,jetEval]
  rw [he0,he1,he2,he3,moving_cofactor_zero o hs hp] at h
  simpa [e,jetEval,RulingPolynomialJets.constHom,RulingPolynomialJets.jetHom_C,constantJet] using h

theorem moving_normalized_trace {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (c d : DualNumber K) :
    let a := movingData b (rulingRatio b) l m
    traceGap (H a.right d*J a.left c)=0 := by
  dsimp only
  let p := rulingRatio b
  let dx := rootDot p l m
  let dy := rootDot p m l
  let Rx := movingR b l dx
  let Ry := movingR b m dy
  let Lx := movingLref b l dx
  let Ly := movingLref b m dy
  let Z := dj (weightedZ b) 0
  let Li := MovingRootInverseJets.inverseJet ((refR b l).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)
  let Lj := MovingRootInverseJets.inverseJet ((refR b m).transpose*Om b.physical)
    ((dy • R b.physical 1).transpose*Om b.physical)
  let Ri := movingJ0 b l dx
  have hl : Lx*Li=1 := by
    change dj _ _*MovingRootInverseJets.inverseJet _ _=1
    rw [MovingRootInverseJets.inverseJet_right _ _ o.gramL,dj_one]
  have hm : Ly*Lj=1 := by
    change dj _ _*MovingRootInverseJets.inverseJet _ _=1
    rw [MovingRootInverseJets.inverseJet_right _ _ o.gramR,dj_one]
  have hx : Rx*Ri=1 := by
    rw [show Rx*Ri=dj 1 0 from movingJ0_inverse b l dx o.refL,dj_one]
  have he := moving_certificate o hO hs hp c d
  change traceCertificate Rx Ry Lx Ly Z (constantJet (1/2 : K)) c d
    (constantJet (SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0))) 0=0 at he
  unfold traceCertificate at he
  rw [hnum_binding Ry Ly Z Lj d hm,
    jnum_binding Rx Lx Z Li Ri _ c hl hx] at he
  change (Rx.det*Ry.det*Lx.det*Ly.det)*
    (((block Rx 0).det*(block Ry 0).det*
      constantJet (SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0)))*
      traceGap ((Ly.det • H (movingRef b m dy) d)*
        ((Lx.det*Rx.det^2) • J (movingRef b l dx) c))-
      (Ly.det*(Lx.det*Rx.det^2))*d*0)=0 at he
  simp only [mul_zero,sub_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    SpectralTrace.gap_smul] at he
  have hRx : Rx.det.fst≠0 := by
    change jetFst Rx.det≠0
    rw [RingHom.map_det]
    simpa [Rx] using o.refL
  have hRy : Ry.det.fst≠0 := by
    change jetFst Ry.det≠0
    rw [RingHom.map_det]
    simpa [Ry] using o.refR
  have hLx : Lx.det.fst≠0 := by
    change jetFst Lx.det≠0
    rw [RingHom.map_det]
    simpa [Lx,movingLref] using o.gramL
  have hLy : Ly.det.fst≠0 := by
    change jetFst Ly.det≠0
    rw [RingHom.map_det]
    simpa [Ly,movingLref] using o.gramR
  have hbX : (block Rx 0).det.fst≠0 := by
    change jetFst (block Rx 0).det≠0
    rw [RingHom.map_det,map_block]
    simpa [Rx] using ActualMixedCubic.block_det_ne _ (SourceAffineBinding.reference_even b l) o.refL 0
  have hbY : (block Ry 0).det.fst≠0 := by
    change jetFst (block Ry 0).det≠0
    rw [RingHom.map_det,map_block]
    simpa [Ry] using ActualMixedCubic.block_det_ne _ (SourceAffineBinding.reference_even b m) o.refR 0
  have hpf := SpectralCofactorTraceBinding.omega_pf_unit b hO 0
  have h1 : (Rx.det*Ry.det*Lx.det*Ly.det).fst≠0 := by
    simp only [TrivSqZeroExt.fst_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hRx hRy) hLx) hLy
  have h2 : ((block Rx 0).det*(block Ry 0).det*
      constantJet (SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0))).fst≠0 := by
    simp only [TrivSqZeroExt.fst_mul]
    exact mul_ne_zero (mul_ne_zero hbX hbY) hpf
  have h3 : (Ly.det*(Lx.det*Rx.det^2)).fst≠0 := by
    change jetFst (Ly.det*(Lx.det*Rx.det^2))≠0
    rw [map_mul,map_mul,map_pow]
    exact mul_ne_zero hLy (mul_ne_zero hLx (pow_ne_zero _ hRx))
  exact cancel_jet _ _ h3 (cancel_jet _ _ h2 (cancel_jet _ _ h1 he))

/-- The physical trace pair with the actual normalized velocity;
neither trace equality is supplied as an assumption. -/
theorem moving_trace_pair {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (c d : DualNumber K) :
    let a := movingData b (rulingRatio b) l m
    traceGap (H a.right d*J a.left c)=0 ∧
    traceGap (H a.left c*J a.right d)=0 := by
  exact ⟨moving_normalized_trace o hO hs hp c d,
    moving_normalized_trace o.swapped hO
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) d c⟩

/-- Both actual weighted spectral projector equations on the moving
cubic, with all the trace and determinant identities supplied. -/
theorem actual_projectors {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (h g : Fin 2) (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b (rulingRatio b) l m) c d=0) :
    let p := rulingRatio b
    let a := movingData b p l m
    let w := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
    w • (sample a g c d).P.mulVec
      (vec (offBlock (reducedMatrix b p l m h 0 c d) g))=0 ∧
    w • (sample a g c d).Q.mulVec
      (vec (offBlock (reducedMatrix b p l m h 1 c d) g))=0 := by
  dsimp only
  have ht := moving_trace_pair o hO hs hp c d
  have pair := moving_pair_of_traces b o.graph.physical
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.donor o.Qunit o.intertwiner
    (rulingRatio b) l m o.distinct hs hp o.refL o.refR o.gramL o.gramR
    c d hz ht.1 ht.2
  exact actual_weighted_spectral_of_pair b o.graph.physical o.donor hR hO
    (rulingRatio b) l m o.refL o.refR h g c d hz pair

end
end Brent.Paper2.Nonlinear.Receiving.JetProjector
