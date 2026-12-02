import Brent.Paper2.Nonlinear.Agent79JetProjectorTrace
import Brent.Paper2.Nonlinear.Agent59JetSpectralDerivative

/-! Evaluate the actual four-variable cleared cofactor certificate
on the moving graph roots. Cancellation uses the nonzero constant
terms, not a field instance on dual numbers. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent98MovingTrace
open PhysicalSource FirstJetPath Agent26CrossBoundary Agent59JetSpectral
open Agent79JetProjector CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR weightedZ rulingRatio)
open SpectralCofactorSource (physicalCoeff)
open Agent25SpectralTrace (traceGap)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem cancel_jet (a z : DualNumber K) (ha : a.fst ≠ 0)
    (h : a*z=0) : z=0 := by
  have hf : a.fst*z.fst=0 := congrArg (fun w : DualNumber K => w.fst) h
  have hz : z.fst=0 := (mul_eq_zero.mp hf).resolve_left ha
  have hs : (a*z).snd=0 := congrArg (fun w : DualNumber K => w.snd) h
  exact TrivSqZeroExt.ext hz (clearJet_cancel a z ha hz hs)

def jetEval (p l m : K) (c d : DualNumber K) :
    P4 K →+* DualNumber K :=
  MvPolynomial.eval₂Hom Worker01.constHom
    (![rootJet p l m,rootJet p m l,c,d] : Fin 4 → DualNumber K)

theorem pencil_at (b : GraphBase K) (p l m : K) (c d : DualNumber K) :
    (pencil b (MvPolynomial.X 0)).map (jetEval p l m c d)=
      movingR b l (rootDot p l m) ∧
    (pencil b (MvPolynomial.X 1)).map (jetEval p l m c d)=
      movingR b m (rootDot p m l) := by
  constructor
  · rw [Agent40CrossDerivative.movingR_affine,dj_constant_map,dj_constant_map]
    ext i j
    simp [pencil,jetEval,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
  · rw [Agent40CrossDerivative.movingR_affine,dj_constant_map,dj_constant_map]
    ext i j
    simp [pencil,jetEval,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]

theorem constant_at (p l m : K) (c d : DualNumber K)
    {n : Nat} (A : Matrix (Fin n) (Fin n) K) :
    (A.map (MvPolynomial.C : K →+* P4 K)).map (jetEval p l m c d)=
      A.map Worker01.constHom := by
  ext i j
  simp [jetEval,Matrix.map_apply]

theorem gram_at (b : GraphBase K) (p l m : K) (c d : DualNumber K) :
    (gram b (MvPolynomial.X 0)).map (jetEval p l m c d)=
      movingLref b l (rootDot p l m) ∧
    (gram b (MvPolynomial.X 1)).map (jetEval p l m c d)=
      movingLref b m (rootDot p m l) := by
  obtain ⟨h0,h1⟩ := pencil_at b p l m c d
  constructor
  · rw [gram,Matrix.map_mul]
    change ((pencil b (MvPolynomial.X 0)).map (jetEval p l m c d)).transpose*
      ((Om b.physical).map MvPolynomial.C).map (jetEval p l m c d)=_
    rw [h0,constant_at,movingLref_binding,dj_constant_map]
  · rw [gram,Matrix.map_mul]
    change ((pencil b (MvPolynomial.X 1)).map (jetEval p l m c d)).transpose*
      ((Om b.physical).map MvPolynomial.C).map (jetEval p l m c d)=_
    rw [h1,constant_at,movingLref_binding,dj_constant_map]

theorem ruling_jet_zero (b : GraphBase K) (l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    rootJet (rulingRatio b) l m+rootJet (rulingRatio b) m l+
      constantJet (cg b.physical)+constantJet (rulingRatio b)*
        (rootJet (rulingRatio b) l m*rootJet (rulingRatio b) m l+
          constantJet b.A)=0 := by
  rw [rootJet_sum _ _ _ _ hne hs,rootJet_prod _ _ _ _ hne hp]
  apply TrivSqZeroExt.ext <;>
    simp [constantJet,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

theorem actual_cofactor_jet {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m) :
    cofactorEval ((physicalCoeff b).map Worker01.constHom)
      (rootJet (rulingRatio b) l m) (rootJet (rulingRatio b) m l)=0 := by
  rw [cofactor_factor_map Worker01.constHom o]
  have h := ruling_jet_zero b l m hne hs hp
  have hc (a : K) : Worker01.constHom a=constantJet a := by
    change Worker01.jetHom (0 : K) 0 (Polynomial.C a)=_
    rw [Worker01.jetHom_C]
  rw [hc (cg b.physical),hc (rulingRatio b),hc b.A,h,mul_zero]

theorem actual_certificate_jet {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m)
    (c d : DualNumber K) :
    let p := rulingRatio b
    traceCertificate (movingR b l (rootDot p l m)) (movingR b m (rootDot p m l))
      (movingLref b l (rootDot p l m)) (movingLref b m (rootDot p m l))
      (dj (weightedZ b) 0) (constantJet (1/2 : K)) c d
      (constantJet (SourceAlternating.pf (CubicBalance.block (Om b.physical) 0))) 0=0 := by
  dsimp only
  let p := rulingRatio b
  let e := jetEval p l m c d
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have h := congrArg e (polynomial_certificate b o.graph.physical hd hc o.r hO)
  rw [traceCertificate_map,map_zero,cofactorEval_map] at h
  obtain ⟨hR,hM⟩ := pencil_at b p l m c d
  obtain ⟨hL,hN⟩ := gram_at b p l m c d
  change traceCertificate _ _ _ _ _ _ _ _ _ _=0 at h
  rw [show e=jetEval p l m c d from rfl,hR,hM,hL,hN,constant_at,constant_at,
    ← dj_constant_map] at h
  have heC (a : K) : e (MvPolynomial.C a)=constantJet a := by
    change Worker01.constHom a=constantJet a
    change Worker01.jetHom (0 : K) 0 (Polynomial.C a)=_
    rw [Worker01.jetHom_C]
  have he0 : e (MvPolynomial.X 0)=rootJet p l m := by simp [e,jetEval]
  have he1 : e (MvPolynomial.X 1)=rootJet p m l := by simp [e,jetEval]
  have he2 : e (MvPolynomial.X 2)=c := by simp [e,jetEval]
  have he3 : e (MvPolynomial.X 3)=d := by simp [e,jetEval]
  change traceCertificate _ _ _ _ _ (e (MvPolynomial.C _))
    (e (MvPolynomial.X 2)) (e (MvPolynomial.X 3)) (e (MvPolynomial.C _))
    (cofactorEval _ (e (MvPolynomial.X 0)) (e (MvPolynomial.X 1)))=0 at h
  simp only [heC,he0,he1,he2,he3,actual_cofactor_jet o hs hp hne] at h
  exact h

theorem trace_left {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m)
    (c d : DualNumber K) :
    let a := movingData b (rulingRatio b) l m
    traceGap (H a.right d*J a.left c)=0 := by
  dsimp only
  let p := rulingRatio b
  let x := rootDot p l m
  let y := rootDot p m l
  let Rx := movingR b l x
  let Ry := movingR b m y
  let Lx := movingLref b l x
  let Ly := movingLref b m y
  let Z := dj (weightedZ b) 0
  let Li := Worker17.inverseJet ((refR b l).transpose*Om b.physical)
    ((x • R b.physical 1).transpose*Om b.physical)
  let Mi := Worker17.inverseJet ((refR b m).transpose*Om b.physical)
    ((y • R b.physical 1).transpose*Om b.physical)
  let Ri := movingJ0 b l x
  have hl : Lx*Li=1 := by
    change dj _ _*Worker17.inverseJet _ _=1
    rw [Worker17.inverseJet_right _ _ o.gramL,dj_one]
  have hm : Ly*Mi=1 := by
    change dj _ _*Worker17.inverseJet _ _=1
    rw [Worker17.inverseJet_right _ _ o.gramR,dj_one]
  have hr : Rx*Ri=1 := by
    rw [show Rx*Ri=dj 1 0 from movingJ0_inverse b l x o.refL,dj_one]
  have h := actual_certificate_jet o hO hs hp hne c d
  change traceCertificate Rx Ry Lx Ly Z (constantJet (1/2 : K)) c d
    (constantJet (SourceAlternating.pf (CubicBalance.block (Om b.physical) 0))) 0=0 at h
  unfold traceCertificate at h
  rw [hnum_binding Ry Ly Z Mi d hm,jnum_binding Rx Lx Z Li Ri _ c hl hr] at h
  change _ * (_ * traceGap
    ((Ly.det • H (movingRef b m y) d)*
      ((Lx.det*Rx.det^2) • J (movingRef b l x) c))-_)=0 at h
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Agent25SpectralTrace.gap_smul,mul_zero,sub_zero] at h
  have hrx : Rx.det.fst≠0 := by
    change jetFst Rx.det≠0
    rw [RingHom.map_det,movingR_fst]
    exact o.refL
  have hry : Ry.det.fst≠0 := by
    change jetFst Ry.det≠0
    rw [RingHom.map_det,movingR_fst]
    exact o.refR
  have hlx : Lx.det.fst≠0 := by
    change jetFst Lx.det≠0
    rw [RingHom.map_det]
    exact o.gramL
  have hly : Ly.det.fst≠0 := by
    change jetFst Ly.det≠0
    rw [RingHom.map_det]
    exact o.gramR
  have hbx : ((block Rx 0).det).fst≠0 := by
    change jetFst (block Rx 0).det≠0
    rw [RingHom.map_det,map_block,movingR_fst]
    exact ActualMixedCubic.block_det_ne _ (SourceAffineBinding.reference_even b l) o.refL 0
  have hby : ((block Ry 0).det).fst≠0 := by
    change jetFst (block Ry 0).det≠0
    rw [RingHom.map_det,map_block,movingR_fst]
    exact ActualMixedCubic.block_det_ne _ (SourceAffineBinding.reference_even b m) o.refR 0
  have hpf := SpectralCofactorTraceBinding.omega_pf_unit b hO 0
  have ha : (Rx.det*Ry.det*Lx.det*Ly.det).fst≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hrx hry) hlx) hly
  have hb : ((block Rx 0).det*(block Ry 0).det*
      constantJet (SourceAlternating.pf (CubicBalance.block (Om b.physical) 0))).fst≠0 :=
    mul_ne_zero (mul_ne_zero hbx hby) hpf
  have hc : (Ly.det*(Lx.det*Rx.det^2)).fst≠0 := by
    change jetFst (Ly.det*(Lx.det*Rx.det^2))≠0
    rw [map_mul,map_mul,map_pow]
    exact mul_ne_zero hly (mul_ne_zero hlx (pow_ne_zero 2 hrx))
  exact cancel_jet _ _ hc (cancel_jet _ _ hb (cancel_jet _ _ ha h))

theorem moving_traces {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m)
    (c d : DualNumber K) :
    let a := movingData b (rulingRatio b) l m
    traceGap (H a.right d*J a.left c)=0 ∧
      traceGap (H a.left c*J a.right d)=0 :=
  ⟨trace_left o hO hs hp hne c d,
    trace_left o.swapped hO (by simpa [add_comm] using hs)
      (by simpa [mul_comm] using hp) hne.symm d c⟩

theorem actual_moving_pair {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m)
    (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b (rulingRatio b) l m) c d=0) :
    let a := movingData b (rulingRatio b) l m
    WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
      (J a.left c) (J a.right d) (q a.left c) (q a.right d) := by
  obtain ⟨ht,ht'⟩ := moving_traces o hO hs hp hne c d
  exact moving_pair_of_traces b o.graph.physical
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.donor o.Qunit o.intertwiner
    (rulingRatio b) l m hne hs hp o.refL o.refR o.gramL o.gramR c d hz ht ht'

theorem actual_moving_spectral {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m)
    (h g : Fin 2) (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b (rulingRatio b) l m) c d=0) :
    let a := movingData b (rulingRatio b) l m
    let w := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
    w • (sample a g c d).P.mulVec
      (vec (offBlock (reducedMatrix b (rulingRatio b) l m h 0 c d) g))=0 ∧
    w • (sample a g c d).Q.mulVec
      (vec (offBlock (reducedMatrix b (rulingRatio b) l m h 1 c d) g))=0 :=
  actual_weighted_spectral_of_pair b o.graph.physical o.donor hR hO
    (rulingRatio b) l m o.refL o.refR h g c d hz
    (actual_moving_pair o hO hs hp hne c d hz)


/-- All three interior derivative blocks, with only the independent
constant-vector vanishing and actual moving cubic equation retained. -/
theorem actual_moving_interior {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (hne : l≠m)
    (h g : Fin 2) (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b (rulingRatio b) l m) c d=0)
    (v0 : ∀ i, (vec (offBlock (reducedMatrix b (rulingRatio b) l m h 0 c d) g) i).fst=0)
    (v1 : ∀ i, (vec (offBlock (reducedMatrix b (rulingRatio b) l m h 1 c d) g) i).fst=0) :
    let a := physicalData b l m
    let s := sample a g c.fst d.fst
    let z := WeightedCrossProjector.commonWeight (q a.left c.fst) (q a.right d.fst)
    let v := fun i => (vec (offBlock (reducedMatrix b (rulingRatio b) l m h 0 c d) g) i).snd
    let w := fun i => (vec (offBlock (reducedMatrix b (rulingRatio b) l m h 1 c d) g) i).snd
    s.q • v+s.K.mulVec w=0 ∧ z • s.P.mulVec v=0 ∧ z • s.Q.mulVec w=0 := by
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  exact actual_interior_derivative b (rulingRatio b) l m h g c d v0 v1
    (actual_swap_rows b o.graph.physical hd hc o.r o.donor hR hO
      (rulingRatio b) l m o.refL o.refR o.gramL o.gramR h g c d hz)
    (actual_moving_spectral o hR hO hs hp hne h g c d hz)

end
end Brent.Paper2.Nonlinear.Receiving.Agent98MovingTrace
