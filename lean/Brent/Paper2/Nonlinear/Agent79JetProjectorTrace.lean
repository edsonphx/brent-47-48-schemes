import Brent.Paper2.Nonlinear.Agent59JetSpectralWeighted
import Brent.Paper2.Nonlinear.Agent60CrossRulingMobius

/-! Transport the physical normalized trace, retaining all four reference
determinants. The remaining cofactor is the already proved exact ruling
factor, not a new spectral hypothesis. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent79JetProjector
open PhysicalSource FirstJetPath Agent26CrossBoundary Agent59JetSpectral
open CrossPolynomialOperator
open PhysicalReference (refR refU refJ0 refJ1 weightedZ rulingRatio)
open Agent25SpectralTrace (traceGap)
open scoped BigOperators
noncomputable section

section Ring
variable {T U : Type*} [CommRing T] [CommRing U]

theorem gap_map_ring (f : T →+* U) (A : Agent59JetSpectral.M T) :
    traceGap (A.map f)=f (traceGap A) := by
  unfold traceGap
  simp [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum,map_sub,CrossPolynomialOperator.block]

def hnum (R L Z : Agent59JetSpectral.M T) (d : T) : Agent59JetSpectral.M T :=
  L.det • R+d • (L.adjugate*Z)

def jnum (R L Z : Agent59JetSpectral.M T) (half c : T) : Agent59JetSpectral.M T :=
  (L.det*R.det) • R.adjugate+
    c • (R.adjugate*(halfTrace half (clearedA L Z R) • (1 : Agent59JetSpectral.M T)-clearedA L Z R))

theorem hnum_map (f : T →+* U) (R L Z : Agent59JetSpectral.M T) (d : T) :
    (hnum R L Z d).map f=hnum (R.map f) (L.map f) (Z.map f) (f d) := by
  simp [hnum,Matrix.map_add,Matrix.map_smul,Matrix.map_mul,RingHom.map_det,
    f.map_adjugate]

theorem jnum_map (f : T →+* U) (R L Z : Agent59JetSpectral.M T) (half c : T) :
    (jnum R L Z half c).map f=jnum (R.map f) (L.map f) (Z.map f) (f half) (f c) := by
  simp [jnum,Matrix.map_add,Matrix.map_sub,Matrix.map_smul,Matrix.map_mul,
    Matrix.map_one,RingHom.map_det,f.map_adjugate,halfTrace_map,clearedA_map]

theorem hnum_binding (R L Z Li : Agent59JetSpectral.M T) (d : T) (h : L*Li=1) :
    hnum R L Z d=L.det • (R+d • (Li*Z)) := by
  rw [hnum,adj_of_right_inverse L Li h,Matrix.smul_mul,smul_add]
  simp only [smul_smul]
  rw [mul_comm d L.det]

theorem jnum_binding (R L Z Li Ri : Agent59JetSpectral.M T) (half c : T)
    (hl : L*Li=1) (hr : R*Ri=1) :
    jnum R L Z half c=(L.det*R.det^2) •
      (Ri+c • (Ri*(halfTrace half (Li*Z*Ri) • (1 : Agent59JetSpectral.M T)-Li*Z*Ri))) := by
  rw [jnum,adj_of_right_inverse R Ri hr,clearedA_binding L Z R Li Ri hl hr,
    halfTrace_scale]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_sub,Matrix.mul_sub,
    smul_add,smul_smul]
  rw [pow_two]
  module

def cofactorEval (B : Matrix (Fin 4) (Fin 4) T) (x y : T) : T :=
  ∑ i : Fin 4,∑ j : Fin 4,B i j*x^i.val*y^j.val

theorem cofactorEval_map (f : T →+* U) (B : Matrix (Fin 4) (Fin 4) T) (x y : T) :
    f (cofactorEval B x y)=cofactorEval (B.map f) (f x) (f y) := by
  simp [cofactorEval,map_sum,map_mul,map_pow,Matrix.map_apply]

def traceCertificate (Rx Ry Lx Ly Z : Agent59JetSpectral.M T) (half c d pf C : T) : T :=
  (Rx.det*Ry.det*Lx.det*Ly.det)*
    (((block Rx 0).det*(block Ry 0).det*pf)*
      traceGap (hnum Ry Ly Z d*jnum Rx Lx Z half c)-
      (Ly.det*(Lx.det*Rx.det^2))*d*C)

theorem traceCertificate_map (f : T →+* U) (Rx Ry Lx Ly Z : Agent59JetSpectral.M T)
    (half c d pf C : T) :
    f (traceCertificate Rx Ry Lx Ly Z half c d pf C)=
      traceCertificate (Rx.map f) (Ry.map f) (Lx.map f) (Ly.map f) (Z.map f)
        (f half) (f c) (f d) (f pf) (f C) := by
  simp only [traceCertificate,map_mul,map_sub,map_pow,RingHom.map_det,
    map_block,← gap_map_ring,Matrix.map_mul,hnum_map,jnum_map]

end Ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
open ActualMixedCubic (traceDiff)
open SpectralCofactorSource (physicalCoeff)
open SpectralCofactorTraceBinding (trace_binding omega_pf_unit)

theorem gap_field (A : Agent59JetSpectral.M K) : traceGap A=traceDiff A := rfl

theorem field_certificate (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hO : (Om b.physical).det≠0) (x y c d : K) :
    traceCertificate (refR b x) (refR b y)
      (ActualAffineInverse.Lfull b x) (ActualAffineInverse.Lfull b y)
      (weightedZ b) (1/2) c d
      (SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0))
      (cofactorEval (physicalCoeff b) x y)=0 := by
  let Rx := refR b x
  let Ry := refR b y
  let Lx := ActualAffineInverse.Lfull b x
  let Ly := ActualAffineInverse.Lfull b y
  by_cases hx : Rx.det=0
  · simp [traceCertificate,Rx,Lx,Ly,Ry,hx]
  by_cases hy : Ry.det=0
  · simp [traceCertificate,Rx,Lx,Ly,Ry,hy]
  by_cases hl : Lx.det=0
  · simp [traceCertificate,Rx,Lx,Ly,Ry,hl]
  by_cases hm : Ly.det=0
  · simp [traceCertificate,Rx,Lx,Ly,Ry,hm]
  change traceCertificate Rx Ry Lx Ly (weightedZ b) _ _ _ _ _=0
  unfold traceCertificate
  rw [hnum_binding Ry Ly _ (inv Ly) d (inv_right _ hm),
    jnum_binding Rx Lx _ (inv Lx) (inv Rx) _ c
      (inv_right _ hl) (inv_right _ hx)]
  have hU (z : K) : inv (ActualAffineInverse.Lfull b z)*weightedZ b=refU b z := by
    simp [ActualAffineInverse.Lfull,refU,cache_eq]
  have hA : inv Lx*weightedZ b*inv Rx=PhysicalReference.refA b x := by
    rw [show Lx=ActualAffineInverse.Lfull b x from rfl,hU]
    simp [Rx,PhysicalReference.refA,refJ0,cache_eq]
  have hS : halfTrace (1/2 : K) (PhysicalReference.refA b x)=PhysicalReference.refS b x := by
    unfold halfTrace PhysicalReference.refS
    ring
  rw [show inv Ly*weightedZ b=refU b y from hU y,hA,hS]
  have hJ : inv Rx*(PhysicalReference.refS b x • (1 : M8 (K:=K))-PhysicalReference.refA b x)=refJ1 b x := by
    simp [Rx,refJ1,refJ0,cache_eq]
  rw [hJ]
  change _ * (_ * traceGap
      ((Ly.det • (Ry+d • refU b y))*
        ((Lx.det*Rx.det^2) • (refJ0 b x+c • refJ1 b x)))-_)=0
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Agent25SpectralTrace.gap_smul,gap_field,
    ActualSpectralTrace.spectral_trace_reduction b u hd hc hr x y c d hx hy hl hm]
  have hB := trace_binding b u x y hx hy hO hd hm
  change cofactorEval (physicalCoeff b) x y=
      ((block Rx 0).det*(block Ry 0).det*
        SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0))*
      traceDiff (refU b y*refJ0 b x) at hB
  rw [hB]
  ring

abbrev P4 (K : Type*) := MvPolynomial (Fin 4) K
def pencil (b : GraphBase K) (x : P4 K) : Agent59JetSpectral.M (P4 K) :=
  (R b.physical 0).map MvPolynomial.C+x • (R b.physical 1).map MvPolynomial.C

def gram (b : GraphBase K) (x : P4 K) : Agent59JetSpectral.M (P4 K) :=
  (pencil b x).transpose*(Om b.physical).map MvPolynomial.C

theorem pencil_eval (b : GraphBase K) (a : Fin 4 → K) (i : Fin 4) :
    (pencil b (MvPolynomial.X i)).map (MvPolynomial.eval a)=refR b (a i) := by
  ext j k
  simp [pencil,refR,cache_eq,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem gram_eval (b : GraphBase K) (a : Fin 4 → K) (i : Fin 4) :
    (gram b (MvPolynomial.X i)).map (MvPolynomial.eval a)=ActualAffineInverse.Lfull b (a i) := by
  unfold gram ActualAffineInverse.Lfull
  rw [Matrix.map_mul]
  change ((pencil b (MvPolynomial.X i)).map (MvPolynomial.eval a)).transpose*
    ((Om b.physical).map MvPolynomial.C).map (MvPolynomial.eval a)=_
  rw [pencil_eval]
  congr 1
  ext j k
  simp [Matrix.map_apply]

theorem polynomial_certificate (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hO : (Om b.physical).det≠0) :
    traceCertificate (pencil b (MvPolynomial.X 0)) (pencil b (MvPolynomial.X 1))
      (gram b (MvPolynomial.X 0)) (gram b (MvPolynomial.X 1))
      ((weightedZ b).map MvPolynomial.C) (MvPolynomial.C (1/2 : K))
      (MvPolynomial.X 2) (MvPolynomial.X 3)
      (MvPolynomial.C (SourceAlternating.pf (CrossPolynomialOperator.block (Om b.physical) 0)))
      (cofactorEval ((physicalCoeff b).map MvPolynomial.C)
        (MvPolynomial.X 0) (MvPolynomial.X 1))=0 := by
  apply MvPolynomial.funext
  intro a
  let e : P4 K →+* K := MvPolynomial.eval a
  change e _=e 0
  rw [traceCertificate_map,cofactorEval_map,pencil_eval,pencil_eval,gram_eval,gram_eval,map_zero]
  have hz : ((weightedZ b).map MvPolynomial.C).map e=weightedZ b := by
    ext i j
    simp [e,Matrix.map_apply]
  have hb : ((physicalCoeff b).map MvPolynomial.C).map e=physicalCoeff b := by
    ext i j
    simp [e,Matrix.map_apply]
  rw [hz,hb]
  simpa [e] using field_certificate b u hd hc hr hO (a 0) (a 1) (a 2) (a 3)

/-- Polynomial factor evaluated into an arbitrary commutative ring.
The two coefficient proportionalities have already been proved in
Agent25SpectralCofactor, over the fixed physical source. -/
theorem cofactor_factor_map {T : Type*} [CommRing T] (f : K →+* T)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m) (x y : T) :
    cofactorEval ((physicalCoeff b).map f) x y=
      (x-y)^2*f (physicalCoeff b 0 3)*
        (x+y+f (cg b.physical)+f (rulingRatio b)*(x*y+f b.A)) := by
  let P := MvPolynomial (Fin 2) K
  let C : K →+* P := MvPolynomial.C
  let X : P := MvPolynomial.X 0
  let Y : P := MvPolynomial.X 1
  obtain ⟨h0,h1⟩ := Agent25SpectralCofactor.physical_cofactor_closure o
  have h : cofactorEval ((physicalCoeff b).map C) X Y=
      (X-Y)^2*C (physicalCoeff b 0 3)*
        (X+Y+C (cg b.physical)+C (rulingRatio b)*(X*Y+C b.A)) := by
    apply MvPolynomial.funext
    intro a
    let e : P →+* K := MvPolynomial.eval a
    change e _=e _
    rw [cofactorEval_map]
    have hb : ((physicalCoeff b).map C).map e=physicalCoeff b := by
      ext i j
      simp [e,C,Matrix.map_apply]
    rw [hb]
    simp only [map_mul,map_add,map_sub,map_pow]
    change cofactorEval (physicalCoeff b) (a 0) (a 1)=_
    simpa [e,C,X,Y,cofactorEval,SpectralCofactorBilinear.evaluate] using
      SpectralCofactorBilinear.ruling_factor (physicalCoeff b)
        (SpectralCofactorSource.physical_symmetry b o.graph.physical
          (CubicBalance.donorRefUnit b o.graph.physical o.donor)
          (ActualRulingRatio.cgDen_ne b o.graph) o.r)
        (SpectralCofactorBilinear.diagonal_zero _
          (SpectralCofactorSource.physical_diagonal b o.graph.physical
            (CubicBalance.donorRefUnit b o.graph.physical o.donor)
            (ActualRulingRatio.cgDen_ne b o.graph) o.r))
        b.A (cg b.physical) (rulingRatio b) (a 0) (a 1) h0 h1
  let e : P →+* T := MvPolynomial.eval₂Hom f (![x,y] : Fin 2 → T)
  have he := congrArg e h
  change e _=e _ at he
  rw [cofactorEval_map] at he
  have hb : ((physicalCoeff b).map C).map e=(physicalCoeff b).map f := by
    ext i j
    simp [e,C,Matrix.map_apply]
  rw [hb] at he
  simpa [e,C,X,Y] using he

end
end Brent.Paper2.Nonlinear.Receiving.Agent79JetProjector
