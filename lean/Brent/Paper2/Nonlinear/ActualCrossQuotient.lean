import Brent.Paper2.Nonlinear.ActualCrossReduction
import Brent.Paper2.Nonlinear.PhysicalParityTransport
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Transport the actual cross coefficients to the cubic coordinate
ring. The chart variables are now elements of a quotient ring,
not points of a field. This supplies a polynomial congruence,
rather than merely vanishing at selected field-valued points. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCrossQuotient
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open PhysicalReference (refR refU refA refS refB refJ0 refJ1)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

abbrev Mat8 (A : Type*) := Matrix (Fin 8) (Fin 8) A

def liftAffine (f : K →+* A) (B : Fin 3 → M8 (K:=K)) (c d : A) : Mat8 A :=
  (B 0).map f+c • (B 1).map f+d • (B 2).map f

theorem lift_triple (f : K →+* A) (B C D : Fin 3 → M8 (K:=K))
    (c d : A) (i j : Fin 8) :
    (liftAffine f B c d*liftAffine f C c d*liftAffine f D c d) i j=
      f ((B 0*C 0*D 0) i j)+
      CubicReduction.eval (CubicReduction.mapCoeff f (tripleCoeff B C D i j)) c d := by
  simp only [liftAffine,tripleCoeff,CubicReduction.mapCoeff,CubicReduction.eval,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,
    ← Matrix.map_mul,Matrix.map_apply]
  ring

theorem lift_comm (f : K →+* A) (B C D : Fin 3 → M8 (K:=K))
    (c d : A) (h0 : B 0*C 0*D 0=D 0*C 0*B 0) (i j : Fin 8) :
    (CommutatorIdentities.cross (liftAffine f B c d)
      (liftAffine f C c d) (liftAffine f D c d)) i j=
      CubicReduction.eval (CubicReduction.mapCoeff f (commCoeff B C D i j)) c d := by
  unfold CommutatorIdentities.cross commCoeff
  rw [Matrix.sub_apply,lift_triple,lift_triple,h0]
  simp [CubicReduction.eval,CubicReduction.mapCoeff,difference] <;> ring

theorem mapped_reduce (f : K →+* A) (n q : CubicReduction.Coeff K)
    (c d : A) (hz : CubicReduction.eval (CubicReduction.mapCoeff f q) c d=0) :
    CubicReduction.eval (CubicReduction.mapCoeff f n) c d=
      CubicReduction.eval (CubicReduction.mapCoeff f (CubicReduction.reduce n q)) c d := by
  unfold CubicReduction.reduce
  rw [CubicReduction.map_reduction]
  exact CubicReduction.on_cubic _ _ _ _ _ hz

def liftFive (f : K →+* A) (B : Fin 5 → M8 (K:=K)) (c d : A) : Mat8 A :=
  ∑ k : Fin 5, CrossCoefficient.mon c d k • (B k).map f

theorem mapped_five (f : K →+* A) (n : CubicReduction.Coeff K)
    (hn : Five n) (c d : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f n) c d=
      ∑ k : Fin 5, CrossCoefficient.mon c d k*f (fiveVector n k) := by
  obtain ⟨h0,h1,h2,h3⟩ := hn
  simp [CubicReduction.eval,CubicReduction.mapCoeff,CrossCoefficient.mon,
    fiveVector,Fin.sum_univ_succ,h0,h1,h2,h3] <;> ring

/-- Generic ring lift of the entire actual left remainder. -/
theorem left_lift (f : K →+* A) {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    CommutatorIdentities.cross (liftAffine f (evenAffine b m true) c d)
      (liftAffine f (inverseAffine b l false) c d)
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d)=
      liftFive f (leftMatrix b v l m h) c d := by
  ext i j
  have h0 := SourceReceiverBaseline.constant_cross b o.graph.physical
    o.donor hR hO l m o.refL (oddIndex h)
  rw [lift_comm _ _ _ _ c d h0 i j]
  change CubicReduction.eval
    (CubicReduction.mapCoeff f (crossCoeff (EtaArchive.actualSource b) v l m h i j)) c d=_
  rw [mapped_reduce f _ _ c d hz]
  change CubicReduction.eval (CubicReduction.mapCoeff f (leftReduced b v l m h i j)) c d=_
  rw [mapped_five f _ (left_five o hq h i j)]
  simp [liftFive,leftMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem right_lift (f : K →+* A) {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    CommutatorIdentities.cross (liftAffine f (evenAffine b l false) c d)
      (liftAffine f (inverseAffine b m true) c d)
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d)=
      liftFive f (rightMatrix b v l m h) c d := by
  ext i j
  have h0 := SourceReceiverBaseline.constant_cross b o.graph.physical
    o.donor hR hO m l o.refR (oddIndex h)
  rw [lift_comm _ _ _ _ c d h0 i j]
  change CubicReduction.eval
    (CubicReduction.mapCoeff f (RightChartNumeratorTransport.rightCross (EtaArchive.actualSource b) v l m h i j)) c d=_
  rw [mapped_reduce f _ _ c d hz]
  change CubicReduction.eval (CubicReduction.mapCoeff f (rightReduced b v l m h i j)) c d=_
  rw [mapped_five f _ (right_five o hq h i j)]
  simp [liftFive,rightMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

/-- The actual affine-inverse pair transports to any commutative
ring via the field-to-ring homomorphism. The inverses themselves
are mapped constants; no inverse in the target ring is introduced. -/
theorem reference_lift (f : K →+* A) (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (c : A) (hd : (D b.physical 1).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0) (hL : (ActualAffineInverse.Lfull b x).det≠0) :
    let H := (refR b x).map f+c • (refU b x).map f
    let J := (refJ0 b x).map f+c • (refJ1 b x).map f
    let q := AffineReferenceInverse.q (f (refS b x)) (f (refB b x)) c
    H*J=q • (1 : Mat8 A) ∧ J*H=q • (1 : Mat8 A) := by
  dsimp only
  let M := refA b x
  let B := refR b x
  let I := refJ0 b x
  have ha := ActualAffineInverse.actual_quadratic b u x hd hc hr hR hL
  have hma := congrArg (fun Z : M8 (K:=K) => Z.map f) ha
  have hm : M.map f*M.map f=f (refS b x) • M.map f-
      f (refB b x) • (1 : Mat8 A) := by
    simpa [M,Matrix.map_mul,Matrix.map_sub,Matrix.map_smul] using hma
  have hBI : B.map f*I.map f=1 := by
    have h := congrArg (fun Z : M8 (K:=K) => Z.map f)
      (PhysicalReference.reference_inverse b x hR)
    simpa [B,I,Matrix.map_mul] using h
  have hIB : I.map f*B.map f=1 := by
    have h := congrArg (fun Z : M8 (K:=K) => Z.map f)
      (PhysicalReference.reference_inverse_left b x hR)
    simpa [B,I,Matrix.map_mul] using h
  have hU : M*B=refU b x := by
    dsimp only [M,B]
    rw [refA,cache_eq,mul_assoc,PhysicalReference.reference_inverse_left b x hR,mul_one]
  have hH : AffineReferenceInverse.H (M.map f) (B.map f) c=
      B.map f+c • (refU b x).map f := by
    rw [AffineReferenceInverse.H,Matrix.add_mul,one_mul,Matrix.smul_mul,← Matrix.map_mul,hU]
  have hJ : AffineReferenceInverse.J (M.map f) (I.map f) (f (refS b x)) c=
      I.map f+c • (refJ1 b x).map f := by
    simp only [AffineReferenceInverse.J,refJ1,cache_eq,M,I,
      Matrix.map_mul,Matrix.map_sub,Matrix.map_smul,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,add_smul,one_smul]
    module
  rw [← hH,← hJ]
  exact ⟨AffineReferenceInverse.left _ _ _ _ _ _ hm hBI,
    AffineReferenceInverse.right _ _ _ _ _ _ hm hIB⟩

section Quotient
open MvPolynomial
variable (K)

def cubicPoly (q : CubicReduction.Coeff K) : MvPolynomial (Fin 2) K :=
  CubicReduction.eval (CubicReduction.mapCoeff MvPolynomial.C q) (MvPolynomial.X 0) (MvPolynomial.X 1)

def cubicIdeal (q : CubicReduction.Coeff K) : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {cubicPoly K q}

abbrev Coordinate (q : CubicReduction.Coeff K) :=
  MvPolynomial (Fin 2) K ⧸ cubicIdeal K q

def constants (q : CubicReduction.Coeff K) : K →+* Coordinate K q :=
  (Ideal.Quotient.mk (cubicIdeal K q)).comp MvPolynomial.C

def coord (q : CubicReduction.Coeff K) (i : Fin 2) : Coordinate K q :=
  Ideal.Quotient.mk (cubicIdeal K q) (MvPolynomial.X i)

theorem cubic_zero (q : CubicReduction.Coeff K) :
    CubicReduction.eval (CubicReduction.mapCoeff (constants K q) q)
      (coord K q 0) (coord K q 1)=0 := by
  have h : Ideal.Quotient.mk (cubicIdeal K q) (cubicPoly K q)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa [cubicPoly,constants,coord,CubicReduction.eval,CubicReduction.mapCoeff] using h

end Quotient

/-- Exact root swap of the reduced five-term remainders in the
actual cubic quotient. No characteristic-polynomial equality or
rank-injectivity hypothesis is needed for these sixteen rows. -/
theorem quotient_swap {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) :
    let q := chartCoeff b l m
    let f := constants K q
    let c := coord K q 0
    let d := coord K q 1
    let Hm := (refR b m).map f+d • (refU b m).map f
    let Jl := (refJ0 b l).map f+c • (refJ1 b l).map f
    let ql := AffineReferenceInverse.q (f (refS b l)) (f (refB b l)) c
    let qm := AffineReferenceInverse.q (f (refS b m)) (f (refB b m)) d
    (Hm*Jl)*liftFive f (rightMatrix b v l m h) c d*(Jl*Hm)=
      -(ql*qm) • liftFive f (leftMatrix b v l m h) c d := by
  dsimp only
  let q := chartCoeff b l m
  let f := constants K q
  let c := coord K q 0
  let d := coord K q 1
  have hz := cubic_zero K q
  have hleft := left_lift f o hq hR hO h c d hz
  have hright := right_lift f o hq hR hO h c d hz
  simp [liftAffine,evenAffine,inverseAffine] at hleft hright
  rw [← hleft,← hright]
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  obtain ⟨hl1,hl2⟩ := reference_lift f b o.graph.physical l c
    hd hc o.r o.refL o.gramL
  obtain ⟨hm1,hm2⟩ := reference_lift f b o.graph.physical m d
    hd hc o.r o.refR o.gramR
  exact CrossProjectorBinding.full_root_swap _ _ _ _ _ _ _
    hl2 hl1 hm1 hm2

/-- Parity survives base change even when the target ring has zero
divisors. No invertibility of a parity or chart coordinate is used. -/
theorem even_lift_add (f : K →+* A) (B C : M8 (K:=K)) (t : A)
    (hB : CubicBalance.even B) (hC : CubicBalance.even C) :
    CrossProjectorBinding.Even8 (B.map f+t • C.map f) := by
  intro i j hij
  simp [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,hB i j hij,hC i j hij]

/-- The root-swap portion of the actual 160-column operator is
already zero in the cubic quotient. This identifies the precise
sixteen rows that are valid before the common-characteristic-
polynomial certificate and the derivative rows are established. -/
theorem quotient_swap_rows {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h g : Fin 2) :
    let q := chartCoeff b l m
    let f := constants K q
    let c := coord K q 0
    let d := coord K q 1
    let a := (CrossPolynomialOperator.physicalData b l m).map f
    let el := liftFive f (leftMatrix b v l m h) c d
    let em := liftFive f (rightMatrix b v l m h) c d
    (CrossPolynomialOperator.sample a g c d).q •
      CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g)+
      (CrossPolynomialOperator.sample a g c d).K.mulVec
        (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0 := by
  dsimp only
  let q := chartCoeff b l m
  let f := constants K q
  let c := coord K q 0
  let d := coord K q 1
  let a := (CrossPolynomialOperator.physicalData b l m).map f
  let el := liftFive f (leftMatrix b v l m h) c d
  let em := liftFive f (rightMatrix b v l m h) c d
  change (CrossPolynomialOperator.sample a g c d).q •
      CrossProjectorBinding.vec (CrossProjectorBinding.offBlock el g)+
      (CrossPolynomialOperator.sample a g c d).K.mulVec
        (CrossProjectorBinding.vec (CrossProjectorBinding.offBlock em g))=0
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hHm : CrossProjectorBinding.Even8 (CrossPolynomialOperator.H a.right d) := by
    change CrossProjectorBinding.Even8
      ((refR b m).map f+d • (refU b m).map f)
    exact even_lift_add f _ _ d (SourceAffineBinding.reference_even b m)
      (PhysicalParityTransport.refU_even b o.graph.physical m hd o.gramR)
  have hJl : CrossProjectorBinding.Even8 (CrossPolynomialOperator.J a.left c) := by
    change CrossProjectorBinding.Even8
      ((refJ0 b l).map f+c • (refJ1 b l).map f)
    exact even_lift_add f _ _ c
      (CubicBalance.even_inv (SourceAffineBinding.reference_even b l) o.refL)
      (PhysicalParityTransport.refJ1_even b o.graph.physical l hd o.refL o.gramL)
  apply CrossProjectorBinding.swap_row a g c d el em hHm hJl
  have hs := quotient_swap o hq hR hO h
  have hlq : CrossPolynomialOperator.q a.left c=
      AffineReferenceInverse.q (f (refS b l)) (f (refB b l)) c := by
    change 1+f (refS b l)*c+f (refB b l)*c*c=_
    unfold AffineReferenceInverse.q
    ring
  have hmq : CrossPolynomialOperator.q a.right d=
      AffineReferenceInverse.q (f (refS b m)) (f (refB b m)) d := by
    change 1+f (refS b m)*d+f (refB b m)*d*d=_
    unfold AffineReferenceInverse.q
    ring
  rw [hlq,hmq]
  exact hs

end Brent.Paper2.Nonlinear.Receiving.ActualCrossQuotient
