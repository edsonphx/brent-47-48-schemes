import Brent.Paper2.Nonlinear.CrossSpectralPencil
import Brent.Paper2.Nonlinear.ActualCrossQuotient

/-! Bind the spectral pencil argument to the actual five-monomial
cross residuals. The homogeneous determinant theorem is the
remaining mathematical input; it is not replaced by determinant
equality at one point of the receiving cubic. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCrossSpectralRows
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient
open PhysicalReference (refR refU refS refB refJ0 refJ1)
open scoped BigOperators

variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

def referenceH (f : K →+* A) (b : GraphBase K) (x : K) (c : A) : Mat8 A :=
  (refR b x).map f+c • (refU b x).map f

def referenceJ (f : K →+* A) (b : GraphBase K) (x : K) (c : A) : Mat8 A :=
  (refJ0 b x).map f+c • (refJ1 b x).map f

def referenceQ (f : K →+* A) (b : GraphBase K) (x : K) (c : A) : A :=
  AffineReferenceInverse.q (f (refS b x)) (f (refB b x)) c

theorem referenceH_even (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K) (c : A)
    (hd : (D b.physical 1).det≠0)
    (hL : (ActualAffineInverse.Lfull b x).det≠0) :
    CrossProjectorBinding.Even8 (referenceH f b x c) :=
  even_lift_add f _ _ c (SourceAffineBinding.reference_even b x)
    (PhysicalParityTransport.refU_even b u x hd hL)

theorem referenceJ_even (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K) (c : A)
    (hd : (D b.physical 1).det≠0) (hR : (refR b x).det≠0)
    (hL : (ActualAffineInverse.Lfull b x).det≠0) :
    CrossProjectorBinding.Even8 (referenceJ f b x c) :=
  even_lift_add f _ _ c
    (CubicBalance.even_inv (SourceAffineBinding.reference_even b x) hR)
    (PhysicalParityTransport.refJ1_even b u x hd hR hL)

/-- The exact outstanding even spectral condition, stated for the
whole determinant pencil in the target ring. The scalar regularity
is separate because the target may be a quotient with zero divisors. -/
structure PencilOpen (H B : Mat8 A) (q : A) : Prop where
  pencil :
    (CrossSpectralPencil.pencil (CrossPolynomialOperator.block H 0)
      (CrossPolynomialOperator.block B 0)).det=
    (CrossSpectralPencil.pencil (CrossPolynomialOperator.block H 1)
      (CrossPolynomialOperator.block B 1)).det
  scalar : Function.Injective (fun x : A => q*x)

/-- The highest pencil coefficient supplies reference balance. -/
theorem PencilOpen.refdet {H B : Mat8 A} {q : A} (h : PencilOpen H B q) :
    (CrossPolynomialOperator.block H 0).det=
      (CrossPolynomialOperator.block H 1).det :=
  CrossSpectralPencil.reference_det_eq_of_pencil _ _ _ _ h.pencil

theorem physical_projector (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (l m : K) (c d : A)
    (hd : (D b.physical 1).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0) (hr : b.r≠0)
    (hlR : (refR b l).det≠0)
    (hlL : (ActualAffineInverse.Lfull b l).det≠0)
    (hmL : (ActualAffineInverse.Lfull b m).det≠0)
    (hP : PencilOpen (referenceH f b l c) (referenceH f b m d)
      (referenceQ f b l c))
    (N : Mat8 A) (g : Fin 2) :
    (CrossPolynomialOperator.projector (referenceH f b m d)
      (referenceJ f b l c) g).mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock
        (CommutatorIdentities.cross (referenceH f b m d)
          (referenceJ f b l c) N) g))=0 := by
  have hInv : referenceH f b l c*referenceJ f b l c=
      referenceQ f b l c • (1 : Mat8 A) :=
    (reference_lift f b u l c hd hc hr hlR hlL).1
  exact CrossSpectralPencil.projector_of_pencil _ _ _ N _ g
    (referenceH_even f b u l c hd hlL)
    (referenceH_even f b u m d hd hmL)
    (referenceJ_even f b u l c hd hlR hlL)
    hInv hP.pencil hP.scalar

/-- The 32 spectral rows act on the same coefficient matrices as
the 16 root-swap rows. In particular both residuals are reduced
with the original chart cubic and its original c²d pivot. -/
theorem actual_spectral_rows (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h g : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0)
    (hl : PencilOpen (referenceH f b l c) (referenceH f b m d)
      (referenceQ f b l c))
    (hm : PencilOpen (referenceH f b m d) (referenceH f b l c)
      (referenceQ f b m d)) :
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 := by
  dsimp only
  let N := liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have heL := left_lift f o hq hR hO h c d hz
  have heR := right_lift f o hq hR hO h c d hz
  have hL : CommutatorIdentities.cross (referenceH f b m d)
      (referenceJ f b l c) N=liftFive f (leftMatrix b v l m h) c d := by
    simpa [referenceH,referenceJ,N,liftAffine,evenAffine,inverseAffine] using heL
  have hM : CommutatorIdentities.cross (referenceH f b l c)
      (referenceJ f b m d) N=liftFive f (rightMatrix b v l m h) c d := by
    simpa [referenceH,referenceJ,N,liftAffine,evenAffine,inverseAffine] using heR
  constructor
  · change (CrossPolynomialOperator.projector (referenceH f b m d)
      (referenceJ f b l c) g).mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock
        (liftFive f (leftMatrix b v l m h) c d) g))=0
    rw [← hL]
    exact physical_projector f b o.graph.physical l m c d hd hc o.r
      o.refL o.gramL o.gramR hl N g
  · change (CrossPolynomialOperator.projector (referenceH f b l c)
      (referenceJ f b m d) g).mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock
        (liftFive f (rightMatrix b v l m h) c d) g))=0
    rw [← hM]
    exact physical_projector f b o.graph.physical m l d c hd hc o.r
      o.refR o.gramR o.gramL hm N g

end Brent.Paper2.Nonlinear.Receiving.ActualCrossSpectralRows
