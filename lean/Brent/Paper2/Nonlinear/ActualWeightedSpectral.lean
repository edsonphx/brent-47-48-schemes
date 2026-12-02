import Brent.Paper2.Nonlinear.MappedActualCubic
import Brent.Paper2.Nonlinear.SpectralCofactorTraceBinding

/-! Actual weighted spectral rows in the cubic coordinate ring.
Only the physical cofactor trace is left as a mathematical premise.
Neither characteristic-polynomial equality nor scalar regularity
in the quotient is an input. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualWeightedSpectral
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows ActualSpectralReferenceDet
open MappedActualCubic ActualMixedCubic ActualSpectralTrace
open WeightedCrossProjector
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

theorem mapped_trace (f : K →+* A) (M : M8 (K:=K)) (g : Fin 2) :
    Matrix.trace (CrossPolynomialOperator.block (M.map f) g)=
      f (Matrix.trace (CubicBalance.block M g)) := by
  simp [Matrix.trace,Matrix.map_apply,CrossPolynomialOperator.block,
    CubicBalance.block]

/-- The coefficient-level trace equality survives base change.
This is stronger than a field-valued specialization of the full
trace at one choice of c and d. -/
theorem trace_lift (f : K →+* A) (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (x y : K) (c d : A)
    (hx : (refR b x).det≠0) (hy : (refR b y).det≠0)
    (hLx : (ActualAffineInverse.Lfull b x).det≠0)
    (hLy : (ActualAffineInverse.Lfull b y).det≠0)
    (ht : traceDiff (refU b y*refJ0 b x)=0) :
    Matrix.trace (CrossPolynomialOperator.block
      (referenceH f b y d*referenceJ f b x c) 0)=
    Matrix.trace (CrossPolynomialOperator.block
      (referenceH f b y d*referenceJ f b x c) 1) := by
  have h0 := receiver_trace b u x y hx
  have h1 := receiver_J1_trace b u hd hc hr x y hx hLx
  have h2 := mixed_J1_trace b u hd hc hr x y hx hy hLx hLy
  have e0 := sub_eq_zero.mp h0
  have e1 := sub_eq_zero.mp h1
  have e2 := sub_eq_zero.mp h2
  have et := sub_eq_zero.mp ht
  have expand (g : Fin 2) :
      Matrix.trace (CrossPolynomialOperator.block
        (referenceH f b y d*referenceJ f b x c) g)=
      f (Matrix.trace (CubicBalance.block (refR b y*refJ0 b x) g))+
      c*f (Matrix.trace (CubicBalance.block (refR b y*refJ1 b x) g))+
      d*f (Matrix.trace (CubicBalance.block (refU b y*refJ0 b x) g))+
      d*c*f (Matrix.trace (CubicBalance.block (refU b y*refJ1 b x) g)) := by
    unfold referenceH referenceJ
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      ← Matrix.map_mul,smul_smul]
    simp [Matrix.trace,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      CrossPolynomialOperator.block,CubicBalance.block,Finset.sum_add_distrib,
      Finset.mul_sum,smul_eq_mul] <;> ring
  rw [expand 0,expand 1,e0,e1,et,e2]

theorem physical_pair (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0)
    (ht : traceDiff (refU b m*refJ0 b l)=0)
    (hs : traceDiff (refU b l*refJ0 b m)=0) :
    PhysicalPair (referenceH f b l c) (referenceH f b m d)
      (referenceJ f b l c) (referenceJ f b m d)
      (referenceQ f b l c) (referenceQ f b m d) := by
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have u := o.graph.physical
  obtain ⟨hl1,hl2⟩ := reference_lift f b u l c hd hc o.r o.refL o.gramL
  obtain ⟨hm1,hm2⟩ := reference_lift f b u m d hd hc o.r o.refR o.gramR
  exact ⟨referenceH_even f b u l c hd o.gramL,
    referenceH_even f b u m d hd o.gramR,
    referenceJ_even f b u l c hd o.refL o.gramL,
    referenceJ_even f b u m d hd o.refR o.gramR,
    hl1,hl2,hm1,hm2,
    reference_det_equal f b u l c hd hc o.r o.refL o.gramL,
    reference_det_equal f b u m d hd hc o.r o.refR o.gramR,
    actual_difference_det f o c d hz,
    trace_lift f b u hd hc o.r l m c d o.refL o.refR o.gramL o.gramR ht,
    trace_lift f b u hd hc o.r m l d c o.refR o.refL o.gramR o.gramL hs⟩

/-- Actual 32 weighted spectral constraints. The same five
coefficient matrices and common cubic pivot are used in both
root orders. These rows feed WeightedCrossRank.kernel directly. -/
theorem actual_rows (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h g : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0)
    (ht : traceDiff (refU b m*refJ0 b l)=0)
    (hs : traceDiff (refU b l*refJ0 b m)=0) :
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let w := commonWeight (CrossPolynomialOperator.q a.left c)
      (CrossPolynomialOperator.q a.right d)
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    w • (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    w • (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 := by
  dsimp only
  let N := liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d
  have heL := left_lift f o hp hR hO h c d hz
  have heR := right_lift f o hp hR hO h c d hz
  have hL : CommutatorIdentities.cross (referenceH f b m d)
      (referenceJ f b l c) N=liftFive f (leftMatrix b v l m h) c d := by
    simpa [referenceH,referenceJ,N,liftAffine,evenAffine,inverseAffine] using heL
  have hM : CommutatorIdentities.cross (referenceH f b l c)
      (referenceJ f b m d) N=liftFive f (rightMatrix b v l m h) c d := by
    simpa [referenceH,referenceJ,N,liftAffine,evenAffine,inverseAffine] using heR
  have e := both_weighted_projectors (physical_pair f o c d hz ht hs) g N
  rw [hL,hM] at e
  have eqQ (x : K) (z : A) :
      referenceQ f b x z=CrossPolynomialOperator.q
        ((CrossPolynomialOperator.physicalRef b x).map f) z := by
    simp [referenceQ,AffineReferenceInverse.q,CrossPolynomialOperator.q,
      CrossPolynomialOperator.physicalRef,CrossPolynomialOperator.Ref.map]
    ring
  simpa [CrossPolynomialOperator.sample,CrossPolynomialOperator.H,
    CrossPolynomialOperator.J,CrossPolynomialOperator.physicalData,
    CrossPolynomialOperator.Data.map,CrossPolynomialOperator.physicalRef,
    CrossPolynomialOperator.Ref.map,referenceH,referenceJ,eqQ] using e

/-- Coefficient-polynomial equalities from Agent 1 are sufficient
for the weighted spectral constraints, with no quotient regularity
or homogeneous determinant-pencil hypothesis. -/
theorem cofactor_rows (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h0 : SpectralCofactorSource.physicalCoeff b 0 2=
      (cg b.physical+PhysicalReference.rulingRatio b*b.A)*
        SpectralCofactorSource.physicalCoeff b 0 3)
    (h1 : SpectralCofactorSource.physicalCoeff b 1 3=
      PhysicalReference.rulingRatio b*SpectralCofactorSource.physicalCoeff b 0 3)
    (h g : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let w := commonWeight (CrossPolynomialOperator.q a.left c)
      (CrossPolynomialOperator.q a.right d)
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    w • (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    w • (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 := by
  let p := PhysicalReference.rulingRatio b
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hr : l+m+cg b.physical+p*(l*m+b.A)=0 := by
    have h := o.sum
    have h' := o.prod
    dsimp [p,PhysicalReference.rulingRatio]
    rw [h,h']
    field_simp [o.p0] <;> ring
  have ht := SpectralCofactorTraceBinding.ruling_trace b o.graph.physical hd hc o.r
    hO l m p o.refL o.refR o.gramR h0 h1 hr
  have hs := SpectralCofactorTraceBinding.ruling_trace b o.graph.physical hd hc o.r
    hO m l p o.refR o.refL o.gramL h0 h1 (by simpa [add_comm,mul_comm] using hr)
  exact actual_rows f o hp hR hO h g c d hz ht hs

end Brent.Paper2.Nonlinear.Receiving.ActualWeightedSpectral
