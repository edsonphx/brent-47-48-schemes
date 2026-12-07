import Brent.Paper2.Nonlinear.JetSpectralCubic
import Brent.Paper2.Nonlinear.WeightedCrossRank

/-! Actual moving reference balance. Characteristic equality is
replaced by the ring-valid weighted spectral gate; the exact
remaining trace conditions are exposed in its theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.JetSpectral
open PhysicalSource FirstJetPath CrossBoundary
open CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR refU weightedZ)
open scoped BigOperators
noncomputable section

section Scale
variable {T : Type*} [CommRing T]
theorem balance_scaled (A : M T) (d : T) (h : ringBalanced A) :
    ringBalanced (d • A) := by
  unfold ringBalanced at *
  change (d • block A 0).det=(d • block A 1).det
  simp only [Matrix.det_smul,Fintype.card_fin,h]

theorem balance_unscale (A : M T) (d e : T) (h : e*d=1)
    (hb : ringBalanced (d • A)) : ringBalanced A := by
  have he := balance_scaled (d • A) e hb
  rwa [smul_smul,h,one_smul] at he
end Scale

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
abbrev P2 (K : Type*) := MvPolynomial (Fin 2) K

def refPolyR (b : GraphBase K) : M (P2 K) :=
  (R b.physical 0).map MvPolynomial.C+
    MvPolynomial.X 0 • (R b.physical 1).map MvPolynomial.C
def refPolyL (b : GraphBase K) : M (P2 K) :=
  (refPolyR b).transpose*(Om b.physical).map MvPolynomial.C
def refPolyZ (b : GraphBase K) : M (P2 K) :=
  (weightedZ b).map MvPolynomial.C
def refPolyHnum (b : GraphBase K) : M (P2 K) :=
  (refPolyL b).det • refPolyR b+
    MvPolynomial.X 1 • ((refPolyL b).adjugate*refPolyZ b)

theorem refPolyR_eval (b : GraphBase K) (a : Fin 2 → K) :
    (refPolyR b).map (MvPolynomial.eval a)=refR b (a 0) := by
  ext i j
  simp [refPolyR,refR,cache_eq,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]

theorem refPolyL_eval (b : GraphBase K) (a : Fin 2 → K) :
    (refPolyL b).map (MvPolynomial.eval a)=ActualAffineInverse.Lfull b (a 0) := by
  unfold refPolyL ActualAffineInverse.Lfull
  rw [Matrix.map_mul]
  change ((refPolyR b).map (MvPolynomial.eval a)).transpose *
    ((Om b.physical).map MvPolynomial.C).map (MvPolynomial.eval a)=_
  rw [refPolyR_eval]
  congr 1
  ext i j
  simp [Matrix.map_apply]

theorem refPolyZ_eval (b : GraphBase K) (a : Fin 2 → K) :
    (refPolyZ b).map (MvPolynomial.eval a)=weightedZ b := by
  ext i j
  simp [refPolyZ,Matrix.map_apply]

theorem Hnum_map {T : Type*} [CommRing T] (b : GraphBase K)
    (e : P2 K →+* T) :
    (refPolyHnum b).map e=
      ((refPolyL b).map e).det • (refPolyR b).map e+
        e (MvPolynomial.X 1) • (((refPolyL b).map e).adjugate*(refPolyZ b).map e) := by
  have h : (refPolyL b).adjugate.map e=((refPolyL b).map e).adjugate :=
    e.map_adjugate _
  simp [refPolyHnum,Matrix.map_add,Matrix.map_smul,Matrix.map_mul,
    RingHom.map_det,h]

theorem reference_cleared_balance (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) :
    ringBalanced (((refPolyL b).det*(refPolyR b).det) • refPolyHnum b) := by
  unfold ringBalanced
  apply MvPolynomial.funext
  intro a
  let e : P2 K →+* K := MvPolynomial.eval a
  let L := ActualAffineInverse.Lfull b (a 0)
  let R0 := refR b (a 0)
  let F := ((refPolyL b).det*(refPolyR b).det) • refPolyHnum b
  change e (block F 0).det=e (block F 1).det
  rw [RingHom.map_det,RingHom.map_det,map_block,map_block]
  have he : F.map e=(L.det*R0.det) •
      (L.det • R0+a 1 • (L.adjugate*weightedZ b)) := by
    dsimp only [F]
    rw [Matrix.map_smul,map_mul,RingHom.map_det,RingHom.map_det,
      Hnum_map,refPolyL_eval,refPolyR_eval,refPolyZ_eval]
    rfl
  rw [he]
  by_cases hl : L.det=0
  · simp [hl]
  by_cases hR : R0.det=0
  · simp [hR]
  rw [adj_of_right_inverse L (inv L) (inv_right L hl),
    Matrix.smul_mul,smul_smul]
  have hU : inv L*weightedZ b=refU b (a 0) := by
    simp [L,ActualAffineInverse.Lfull,refU,cache_eq]
  rw [hU]
  have hfactor : L.det • R0+(a 1*L.det) • refU b (a 0)=
      L.det • (R0+a 1 • refU b (a 0)) := by
    rw [smul_add,smul_smul,mul_comm (a 1) L.det]
  rw [hfactor]
  apply balance_scaled
  apply balance_scaled
  simpa [ActualCrossSpectralRows.referenceH,R0] using
    ActualSpectralReferenceDet.reference_det_equal (RingHom.id K)
      b u (a 0) (a 1) hd hc hr hR hl

def refRootEval (x dx : K) (c : DualNumber K) : P2 K →+* DualNumber K :=
  MvPolynomial.eval₂Hom RulingPolynomialJets.constHom (![⟨x,dx⟩,c] : Fin 2 → DualNumber K)

theorem refPolyR_jet (b : GraphBase K) (x dx : K) (c : DualNumber K) :
    (refPolyR b).map (refRootEval x dx c)=movingR b x dx := by
  rw [← polyR_jet b x dx]
  ext i j
  simp [refPolyR,polyR,refRootEval,rootEval,Matrix.map_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem refPolyL_jet (b : GraphBase K) (x dx : K) (c : DualNumber K) :
    (refPolyL b).map (refRootEval x dx c)=movingLref b x dx := by
  rw [refPolyL,Matrix.map_mul]
  change ((refPolyR b).map (refRootEval x dx c)).transpose*
    ((Om b.physical).map MvPolynomial.C).map (refRootEval x dx c)=_
  rw [refPolyR_jet,movingLref_binding,dj_constant_map]
  congr 1
  ext i j
  simp [refRootEval,Matrix.map_apply]

theorem refPolyZ_jet (b : GraphBase K) (x dx : K) (c : DualNumber K) :
    (refPolyZ b).map (refRootEval x dx c)=dj (weightedZ b) 0 := by
  rw [dj_constant_map]
  ext i j
  simp [refPolyZ,refRootEval,Matrix.map_apply]

theorem moving_reference_balance (b : GraphBase K) (u : UnitOpen b.physical)
    (x dx : K) (c : DualNumber K)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    ringBalanced (H (movingRef b x dx) c) := by
  let L := movingLref b x dx
  let R0 := movingR b x dx
  let Li := MovingRootInverseJets.inverseJet ((refR b x).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)
  let Ri := movingJ0 b x dx
  let e := refRootEval x dx c
  have hl : L*Li=1 := by
    change dj _ _*MovingRootInverseJets.inverseJet _ _=1
    rw [MovingRootInverseJets.inverseJet_right _ _ hL,dj_one]
  have hr0 : R0*Ri=1 := by
    rw [show R0*Ri=dj 1 0 from movingJ0_inverse b x dx hR,dj_one]
  have hb := ringBalanced_map e _ (reference_cleared_balance b u hd hc hr)
  have he : ((((refPolyL b).det*(refPolyR b).det) • refPolyHnum b).map e)=
      (L.det*R0.det) • (L.det • H (movingRef b x dx) c) := by
    rw [Matrix.map_smul,map_mul,RingHom.map_det,RingHom.map_det,
      Hnum_map,refPolyL_jet,refPolyR_jet,refPolyZ_jet]
    change (L.det*R0.det) • (L.det • R0+c • (L.adjugate*dj (weightedZ b) 0))=_
    rw [adj_of_right_inverse L Li hl,Matrix.smul_mul,smul_smul]
    change _=(L.det*R0.det) • (L.det • (R0+c • (Li*dj (weightedZ b) 0)))
    rw [smul_add,smul_smul,mul_comm c L.det]
  rw [he] at hb
  apply balance_unscale _ L.det Li.det
  · rw [mul_comm]
    exact det_mul_inv_of_right _ _ hl
  apply balance_unscale _ (L.det*R0.det) (Li.det*Ri.det)
  · have h1 := det_mul_inv_of_right _ _ hl
    have h2 := det_mul_inv_of_right _ _ hr0
    calc
      _ = (L.det*Li.det)*(R0.det*Ri.det) := by ring
      _ = _ := by rw [h1,h2,one_mul]
  · exact hb

theorem moving_pair_of_traces (b : GraphBase K) (u : UnitOpen b.physical)
    (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hδ : DonorAlgebra.delta b.physical≠0)
    (hQ : (Q b).det≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hl : (refR b l).det≠0) (hm : (refR b m).det≠0)
    (hLl : ((refR b l).transpose*Om b.physical).det≠0)
    (hLm : ((refR b m).transpose*Om b.physical).det≠0)
    (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b p l m) c d=0)
    (ht : SpectralTrace.traceGap
      (H (movingData b p l m).right d*J (movingData b p l m).left c)=0)
    (ht' : SpectralTrace.traceGap
      (H (movingData b p l m).left c*J (movingData b p l m).right d)=0) :
    let a := movingData b p l m
    WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
      (J a.left c) (J a.right d) (q a.left c) (q a.right d) := by
  dsimp only
  have hd := CubicBalance.donorRefUnit b u hδ
  have heL := moving_reference_even b u l (rootDot p l m) c hd hl hLl
  have heM := moving_reference_even b u m (rootDot p m l) d hd hm hLm
  have hiL := moving_inverse_pair b u l (rootDot p l m) c hd hc hr hl hLl
  have hiM := moving_inverse_pair b u m (rootDot p m l) d hd hc hr hm hLm
  have hbL := moving_reference_balance b u l (rootDot p l m) c hd hc hr hl hLl
  have hbM := moving_reference_balance b u m (rootDot p m l) d hd hc hr hm hLm
  have hgap := moving_cubic_binding b u hδ hQ hN p l m hne hs hp hLl hLm c d
  rw [hz] at hgap
  refine ⟨heL.1,heM.1,heL.2,heM.2,hiL.1,hiL.2,hiM.1,hiM.2,
    hbL,hbM,?_,sub_eq_zero.mp ht,sub_eq_zero.mp ht'⟩
  let a := movingData b p l m
  have e : (block (H a.right d) 0-block (H a.left c) 0).det=
      (block (H a.right d) 1-block (H a.left c) 1).det := by
    unfold cubic at hgap
    rw [SmallDet.det4_eq,SmallDet.det4_eq] at hgap
    exact sub_eq_zero.mp hgap
  rw [show block (H a.left c) 0-block (H a.right d) 0=
      -(block (H a.right d) 0-block (H a.left c) 0) by abel,
    show block (H a.left c) 1-block (H a.right d) 1=
      -(block (H a.right d) 1-block (H a.left c) 1) by abel,
    Matrix.det_neg,Matrix.det_neg,e]

theorem actual_weighted_spectral_of_pair
    (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hl : (refR b l).det≠0) (hm : (refR b m).det≠0)
    (h g : Fin 2) (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b p l m) c d=0)
    (pair : let a := movingData b p l m
      WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
        (J a.left c) (J a.right d) (q a.left c) (q a.right d)) :
    let a := movingData b p l m
    let w := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
    w • (sample a g c d).P.mulVec
      (vec (offBlock (reducedMatrix b p l m h 0 c d) g))=0 ∧
    w • (sample a g c d).Q.mulVec
      (vec (offBlock (reducedMatrix b p l m h 1 c d) g))=0 := by
  dsimp only at pair ⊢
  rw [reduced_left_binding b u hδ hR hO p l m hl h c d hz,
    reduced_right_binding b u hδ hR hO p l m hm h c d hz]
  exact WeightedCrossProjector.both_weighted_projectors pair g
    (ringAffine (movingOddAffine b p l m h) c d)

end
end Brent.Paper2.Nonlinear.Receiving.JetSpectral
