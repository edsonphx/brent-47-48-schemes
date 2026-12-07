import Brent.Paper2.Nonlinear.OddInteriorRows
import Brent.Paper2.Nonlinear.MappedActualCubic

/-! development contributor: physical interior operator, polynomial quotient and
rank-transfer interface. Cross vanishing is the independently
established input, not odd vanishing or a sample-rank premise. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows
open CrossPolynomialOperator (Data H J q block kron)
open CrossProjectorBinding (Even8 vec)
open scoped BigOperators
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

def genericSample (a : Data A) (c d : A) : OddJetCoefficient.Sample A :=
  interiorSample (H a.left c) (H a.right d) (J a.left c) (J a.right d)
    (q a.right d) c d

def physicalSample (f : K →+* A) (b : GraphBase K) (l m : K) (c d : A) :
    OddJetCoefficient.Sample A :=
  genericSample ((CrossPolynomialOperator.physicalData b l m).map f) c d

theorem physical_sample_eq (f : K →+* A) (b : GraphBase K) (l m : K) (c d : A) :
    physicalSample f b l m c d=
      interiorSample (referenceH f b l c) (referenceH f b m d)
        (referenceJ f b l c) (referenceJ f b m d) (referenceQ f b m d) c d := by
  have hq : q ((CrossPolynomialOperator.physicalRef b m).map f) d=
      referenceQ f b m d := by
    simp [q,referenceQ,AffineReferenceInverse.q,CrossPolynomialOperator.physicalRef,
      CrossPolynomialOperator.Ref.map] <;> ring
  simp [physicalSample,genericSample,CrossPolynomialOperator.physicalData,
    CrossPolynomialOperator.Data.map,H,J,CrossPolynomialOperator.physicalRef,
    CrossPolynomialOperator.Ref.map,referenceH,referenceJ,hq]

def mappedCoefficients (f : K →+* A) (b : GraphBase K) (v : Input K)
    (l m : K) : Fin 2 → Fin 7 → B8 (A:=A) :=
  fun ch k => (oddMatrix b v l m ch k).map f

theorem mapped_pack (f : K →+* A) (b : GraphBase K) (v : Input K) (l m : K) :
    pack (mappedCoefficients f b v l m)=fun j => f (actualVector b v l m j) := rfl

theorem mapped_coeff_even (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (ch : Fin 2) (k : Fin 7) :
    Even8 (mappedCoefficients f b v l m ch k) := by
  intro i j hij
  simp [mappedCoefficients,Matrix.map_apply,actual_coeff_even o ch k i j hij]

/-- Exact 104-row vanishing in every target ring on the cubic.
Both cross identities for both physical odd slices are required.
No cancellation of ql or qm and no odd projector premise occurs. -/
theorem actual_point_rows (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (c d : A) (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0)
    (hcL : ∀ h : Fin 2,liftFive f (leftMatrix b v l m h) c d=0)
    (hcM : ∀ h : Fin 2,liftFive f (rightMatrix b v l m h) c d=0) :
    (pointMatrix (physicalSample f b l m c d)).mulVec
      (fun j => f (actualVector b v l m j))=0 := by
  let Hl := referenceH f b l c
  let Hm := referenceH f b m d
  let Jl := referenceJ f b l c
  let Jm := referenceJ f b m d
  let qm := referenceQ f b m d
  let N (h : Fin 2) := liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d
  let s := interiorSample Hl Hm Jl Jm qm c d
  let B := mappedCoefficients f b v l m
  rw [physical_sample_eq,← mapped_pack]
  change (pointMatrix s).mulVec (pack B)=0
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have eL (h : Fin 2) : CommutatorIdentities.cross Hm Jl (N h)=0 := by
    have e := (left_lift f o hp hR hO h c d hz).trans (hcL h)
    simpa [Hl,Hm,Jl,Jm,N,referenceH,referenceJ,liftAffine,evenAffine,inverseAffine] using e
  have eM (h : Fin 2) : CommutatorIdentities.cross Hl Jm (N h)=0 := by
    have e := (right_lift f o hp hR hO h c d hz).trans (hcM h)
    simpa [Hl,Hm,Jl,Jm,N,referenceH,referenceJ,liftAffine,evenAffine,inverseAffine] using e
  have hInv : Hm*Jm=qm • (1 : B8 (A:=A)) :=
    (reference_lift f b o.graph.physical m d hd hc o.r o.refR o.gramR).1
  have hrows := interior_identities Hl Hm Jl Jm (N 0) (N 1) qm
    (referenceH_even f b o.graph.physical m d hd o.gramR)
    (referenceH_even f b o.graph.physical l c hd o.gramL)
    (referenceJ_even f b o.graph.physical l c hd o.refL o.gramL)
    (referenceJ_even f b o.graph.physical m d hd o.refR o.gramR)
    hInv (eL 0) (eL 1) (eM 0) (eM 1)
  have pL : evalSeven s B 0=CommutatorIdentities.odd (N 0) (N 1) Jl :=
    (left_lift_odd f o hp hR hO c d hz).symm
  have pM : evalSeven s B 1=CommutatorIdentities.odd (N 0) (N 1) Jm :=
    (right_lift_odd f o hp hR hO c d hz).symm
  have he (ch : Fin 2) : Even8 (evalSeven s B ch) :=
    eval_pack_even s B (mapped_coeff_even f o) ch
  apply all_point_rows s B
  · intro g
    rw [pL,pM]
    exact (hrows.1 g).1
  · intro g
    rw [pL]
    exact (hrows.1 g).2.1
  · intro g
    rw [pM]
    exact (hrows.1 g).2.2
  · intro ch i
    fin_cases ch
    · change (∑ g : Fin 2,∑ e : Fin 16,
        vec (block (Jl*(Hm*Jl)^i.val).transpose g) e*
          vec (block (evalSeven s B 0) g) e)=0
      rw [← trace_blocks _ _ (he 0),pL]
      exact (hrows.2 i).1
    · change (∑ g : Fin 2,∑ e : Fin 16,
        vec (block (Jm*(Hl*Jm)^i.val).transpose g) e*
          vec (block (evalSeven s B 1) g) e)=0
      rw [← trace_blocks _ _ (he 1),pM]
      exact (hrows.2 i).2

theorem actual_ruling_rows (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (c d : A) (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0)
    (hcL : ∀ h : Fin 2,liftFive f (leftMatrix b v l m h) c d=0)
    (hcM : ∀ h : Fin 2,liftFive f (rightMatrix b v l m h) c d=0) :
    (fun i : Fin 104 => ∑ j : Fin 448,
      OddRulingCoefficient.pointRow (asRulingSample (physicalSample f b l m c d)) i j*
        f (actualVector b v l m j))=0 := by
  simpa only [ruling_point_eq,pointMatrix,Matrix.mulVec,dotProduct] using
    actual_point_rows f o hp hR hO c d hz hcL hcM

section Generic
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem map_one_matrix (f : R →+* S) {n : Nat} :
    (1 : Matrix (Fin n) (Fin n) R).map f=1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]

private theorem map_sub_matrix (f : R →+* S) {n : Nat}
    (a b : Matrix (Fin n) (Fin n) R) : (a-b).map f=a.map f-b.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.sub_apply]

private theorem map_transpose_matrix (f : R →+* S) {n : Nat}
    (a : Matrix (Fin n) (Fin n) R) : a.transpose.map f=(a.map f).transpose := rfl

theorem genericSample_map (f : R →+* S) (a : Data R) (c d : R) :
    OddJetCoefficient.mapSample f (genericSample a c d)=
      genericSample (a.map f) (f c) (f d) := by
  simp [genericSample,interiorSample,OddJetCoefficient.mapSample,comm16,
    Matrix.map_mul,Matrix.map_pow,map_one_matrix,map_sub_matrix,
    map_transpose_matrix,apply_ite]

def polyInterior (a : Data R) (i : Fin 104) (j : Fin 448) :
    MvPolynomial (Fin 2) R :=
  OddJetCoefficient.pointRow
    (genericSample (a.map MvPolynomial.C) (MvPolynomial.X 0) (MvPolynomial.X 1)) i j

theorem polyInterior_eval (f : R →+* S) (a : Data R) (c d : S)
    (i : Fin 104) (j : Fin 448) :
    MvPolynomial.eval ![c,d] (MvPolynomial.map f (polyInterior a i j))=
      OddJetCoefficient.pointRow (genericSample (a.map f) c d) i j := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂Hom f ![c,d] (polyInterior a i j)=_
  rw [polyInterior,OddJetCoefficient.map_pointRow,genericSample_map,
    CrossPolynomialOperator.map_map_data]
  have hf : (MvPolynomial.eval₂Hom f (![c,d] : Fin 2 → S)).comp MvPolynomial.C=f := by
    ext x
    exact MvPolynomial.eval₂Hom_C f _ x
  rw [hf]
  simp

end Generic

/-- development contributor: the generic odd interior polynomial equation modulo the
actual chart cubic. This is a divisibility, not a claim about only
the twelve archived finite-field points. -/
theorem quotient_point_rows {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hcL : ∀ h : Fin 2,leftMatrix b v l m h=0)
    (hcM : ∀ h : Fin 2,rightMatrix b v l m h=0) :
    let p := chartCoeff b l m
    let f := constants K p
    (pointMatrix (physicalSample f b l m (coord K p 0) (coord K p 1))).mulVec
      (fun j => f (actualVector b v l m j))=0 := by
  dsimp only
  apply actual_point_rows _ o hp hR hO _ _ (cubic_zero K _)
  · intro h
    simp [hcL h,liftFive]
  · intro h
    simp [hcM h,liftFive]

theorem interior_divisibility {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hcL : ∀ h : Fin 2,leftMatrix b v l m h=0)
    (hcM : ∀ h : Fin 2,rightMatrix b v l m h=0) (i : Fin 104) :
    cubicPoly K (chartCoeff b l m) ∣
      ∑ j : Fin 448,actualVector b v l m j •
        polyInterior (CrossPolynomialOperator.physicalData b l m) i j := by
  let p := chartCoeff b l m
  let f := Ideal.Quotient.mk (cubicIdeal K p)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := congrFun (quotient_point_rows o hp hR hO hcL hcM) i
  have hrow (j : Fin 448) :
      f (polyInterior (CrossPolynomialOperator.physicalData b l m) i j)=
        OddJetCoefficient.pointRow
          (physicalSample (constants K p) b l m (coord K p 0) (coord K p 1)) i j := by
    rw [polyInterior,OddJetCoefficient.map_pointRow,genericSample_map,
      CrossPolynomialOperator.map_map_data]
    rfl
  change f (∑ j : Fin 448,actualVector b v l m j •
    polyInterior (CrossPolynomialOperator.physicalData b l m) i j)=0
  simp only [MvPolynomial.smul_eq_C_mul,map_sum,map_mul,hrow]
  simpa [pointMatrix,Matrix.mulVec,dotProduct,constants,mul_comm] using h

end
end Brent.Paper2.Nonlinear.Receiving.OddInterior
