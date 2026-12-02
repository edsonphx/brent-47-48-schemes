import Brent.Paper2.Nonlinear.Agent25SpectralDescent

/-! The two sixteen-component spectral projectors of the actual
160-column cross operator. Neither PencilOpen nor characteristic
equality is a premise of the resulting row theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent25SpectralRows
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows Agent25SpectralDescent
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

theorem physical_spectral_rows_of_open (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0)
    (h g : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 := by
  dsimp only
  have hO : (Om b.physical).det≠0 := by
    intro hz
    apply o.gramL
    rw [ActualAffineInverse.Lfull,Matrix.det_mul,hz,mul_zero]
  let N := liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have heL := left_lift f o hq hR hO h c d hz
  have heR := right_lift f o hq hR hO h c d hz
  have hL : CommutatorIdentities.cross (referenceH f b m d)
      (referenceJ f b l c) N=liftFive f (leftMatrix b v l m h) c d := by
    simpa [referenceH,referenceJ,N,liftAffine,evenAffine,inverseAffine] using heL
  have hM : CommutatorIdentities.cross (referenceH f b l c)
      (referenceJ f b m d) N=liftFive f (rightMatrix b v l m h) c d := by
    simpa [referenceH,referenceJ,N,liftAffine,evenAffine,inverseAffine] using heR
  obtain ⟨hcL,hcM⟩ := charpoly_on_cubic f o hO c d hz
  have hgL : (CrossPolynomialOperator.block (referenceH f b m d*referenceJ f b l c) g).charpoly=
      (CrossPolynomialOperator.block (referenceH f b m d*referenceJ f b l c)
        (CrossPolynomialOperator.other g)).charpoly := by
    fin_cases g
    · exact hcL
    · exact hcL.symm
  have hgM : (CrossPolynomialOperator.block (referenceH f b l c*referenceJ f b m d) g).charpoly=
      (CrossPolynomialOperator.block (referenceH f b l c*referenceJ f b m d)
        (CrossPolynomialOperator.other g)).charpoly := by
    fin_cases g
    · exact hcM
    · exact hcM.symm
  constructor
  · change (CrossPolynomialOperator.projector (referenceH f b m d)
      (referenceJ f b l c) g).mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock
        (liftFive f (leftMatrix b v l m h) c d) g))=0
    rw [← hL]
    exact CrossProjectorBinding.projector_cross _ _ N g
      (referenceH_even f b o.graph.physical m d hd o.gramR)
      (referenceJ_even f b o.graph.physical l c hd o.refL o.gramL) hgL
  · change (CrossPolynomialOperator.projector (referenceH f b l c)
      (referenceJ f b m d) g).mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock
        (liftFive f (rightMatrix b v l m h) c d) g))=0
    rw [← hM]
    exact CrossProjectorBinding.projector_cross _ _ N g
      (referenceH_even f b o.graph.physical l c hd o.gramL)
      (referenceJ_even f b o.graph.physical m d hd o.refR o.gramR) hgM

/-- Compatibility entry point. The Omega determinant hypothesis is
redundant: the stronger row theorem derives it from the chart's
nonsingular Gram factor. -/
theorem physical_spectral_rows (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (_hO : (Om b.physical).det≠0)
    (h g : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 :=
  physical_spectral_rows_of_open f o hq hR h g c d hz

/-- All 32 components, with both parity and odd-source index
quantified, directly in the actual cubic coordinate ring. -/
theorem quotient_spectral_rows_of_open
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0)
    (h g : Fin 2) :
    let q := chartCoeff b l m
    let f := constants K q
    let c := coord K q 0
    let d := coord K q 1
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 :=
  physical_spectral_rows_of_open (constants K (chartCoeff b l m)) o hq hR h g
    (coord K (chartCoeff b l m) 0) (coord K (chartCoeff b l m) 1)
    (cubic_zero K (chartCoeff b l m))

/-- Backward-compatible quotient row statement. -/
theorem quotient_spectral_rows
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (_hO : (Om b.physical).det≠0)
    (h g : Fin 2) :
    let q := chartCoeff b l m
    let f := constants K q
    let c := coord K q 0
    let d := coord K q 1
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    (CrossPolynomialOperator.sample a g c d).P.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g))=0 ∧
    (CrossPolynomialOperator.sample a g c d).Q.mulVec
      (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 :=
  quotient_spectral_rows_of_open o hq hR h g

end Brent.Paper2.Nonlinear.Receiving.Agent25SpectralRows
