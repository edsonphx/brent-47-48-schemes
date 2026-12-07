import Brent.Paper2.Nonlinear.ActualCrossSpectralRows
import Brent.Paper2.Nonlinear.OddRulingCoefficient

/-! development contributor: actual odd remainder with the common c²d pivot.
The chart index does not change the coordinate order. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows
open PhysicalReference (refR refU refJ0 refJ1)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

def oddLeft (b : GraphBase K) (v : Input K) (l m : K) (i j : Fin 8) :=
  CubicReduction.reduce (oddOddCoeff (EtaArchive.actualSource b) v l m i j)
    (chartCoeff b l m)

def oddRight (b : GraphBase K) (v : Input K) (l m : K) (i j : Fin 8) :=
  CubicReduction.reduce (RightChartNumeratorTransport.rightOdd (EtaArchive.actualSource b) v l m i j)
    (chartCoeff b l m)

theorem left_support {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd ≠ 0)
    (i j : Fin 8) :
    (oddLeft b v l m i j).ccd = 0 ∧ (oddLeft b v l m i j).ddd = 0 := by
  refine ⟨CubicReduction.leading_zero _ _ hp, ?_⟩
  simp [oddLeft,CubicReduction.reduce,CubicReduction.subtractMultiple,
    RightChartNumeratorTransport.leftOdd_ddd,(cubic_coeffs o).2.1]

theorem right_support {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd ≠ 0)
    (i j : Fin 8) :
    (oddRight b v l m i j).ccd = 0 ∧ (oddRight b v l m i j).ccc = 0 := by
  refine ⟨CubicReduction.leading_zero _ _ hp, ?_⟩
  simp [oddRight,CubicReduction.reduce,CubicReduction.subtractMultiple,
    RightChartNumeratorTransport.rightOdd_ccc,(cubic_coeffs o).1]

def oddMatrix (b : GraphBase K) (v : Input K) (l m : K)
    (ch : Fin 2) (k : Fin 7) : M8 (K:=K) :=
  fun i j => CubicReduction.vector
    (if ch=0 then oddLeft b v l m i j else oddRight b v l m i j) ch.val k

def liftSeven (f : K →+* A) (B : Fin 7 → M8 (K:=K))
    (ch : Fin 2) (c d : A) : Mat8 A :=
  ∑ k : Fin 7, OddJetCoefficient.mon c d ch.val k • (B k).map f

theorem mapped_left_basis (f : K →+* A) (n : CubicReduction.Coeff K)
    (c d : A) (hm : n.ccd=0) (ho : n.ddd=0) :
    CubicReduction.eval (CubicReduction.mapCoeff f n) c d =
      ∑ k : Fin 7, OddJetCoefficient.mon c d 0 k * f (CubicReduction.vector n 0 k) := by
  simp [CubicReduction.eval,CubicReduction.mapCoeff,CubicReduction.vector,
    OddJetCoefficient.mon,Fin.sum_univ_succ,hm,ho] <;> ring

theorem mapped_right_basis (f : K →+* A) (n : CubicReduction.Coeff K)
    (c d : A) (hm : n.ccd=0) (ho : n.ccc=0) :
    CubicReduction.eval (CubicReduction.mapCoeff f n) c d =
      ∑ k : Fin 7, OddJetCoefficient.mon c d 1 k * f (CubicReduction.vector n 1 k) := by
  simp [CubicReduction.eval,CubicReduction.mapCoeff,CubicReduction.vector,
    OddJetCoefficient.mon,Fin.sum_univ_succ,hm,ho] <;> ring

def numerator (f : K →+* A) (b : GraphBase K) (v : Input K) (l m : K)
    (ch : Fin 2) (c d : A) : Mat8 A :=
  CommutatorIdentities.odd
    (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
    (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 1) c d)
    (if ch=0 then referenceJ f b l c else referenceJ f b m d)

theorem left_lift_odd (f : K →+* A) {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (c d : A) (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    numerator f b v l m 0 c d = liftSeven f (oddMatrix b v l m 0) 0 c d := by
  have h0 := SourceReceiverBaseline.constant_odd b o.graph.physical
    o.donor hR hO l o.refL 2 3
  have hj : referenceJ f b l c=liftAffine f (inverseAffine b l false) c d := by
    simp [referenceJ,liftAffine,inverseAffine]
  ext i j
  simp only [numerator,if_true,hj]
  change (CommutatorIdentities.cross
    (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
    (liftAffine f (inverseAffine b l false) c d)
    (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 1) c d)) i j=_
  rw [lift_comm _ _ _ _ c d h0 i j]
  change CubicReduction.eval (CubicReduction.mapCoeff f
    (oddOddCoeff (EtaArchive.actualSource b) v l m i j)) c d=_
  rw [mapped_reduce f _ _ c d hz]
  change CubicReduction.eval (CubicReduction.mapCoeff f (oddLeft b v l m i j)) c d=_
  rw [mapped_left_basis f _ c d (left_support o hp i j).1 (left_support o hp i j).2]
  simp [liftSeven,oddMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem right_lift_odd (f : K →+* A) {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (c d : A) (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    numerator f b v l m 1 c d = liftSeven f (oddMatrix b v l m 1) 1 c d := by
  have h0 := SourceReceiverBaseline.constant_odd b o.graph.physical
    o.donor hR hO m o.refR 2 3
  have hj : referenceJ f b m d=liftAffine f (inverseAffine b m true) c d := by
    simp [referenceJ,liftAffine,inverseAffine]
  ext i j
  simp only [numerator,show (1 : Fin 2)≠0 by decide,if_false,hj]
  change (CommutatorIdentities.cross
    (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
    (liftAffine f (inverseAffine b m true) c d)
    (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 1) c d)) i j=_
  rw [lift_comm _ _ _ _ c d h0 i j]
  change CubicReduction.eval (CubicReduction.mapCoeff f
    (RightChartNumeratorTransport.rightOdd (EtaArchive.actualSource b) v l m i j)) c d=_
  rw [mapped_reduce f _ _ c d hz]
  change CubicReduction.eval (CubicReduction.mapCoeff f (oddRight b v l m i j)) c d=_
  rw [mapped_right_basis f _ c d (right_support o hp i j).1 (right_support o hp i j).2]
  simp [liftSeven,oddMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    show (1 : Fin 2)≠0 by decide]

end Brent.Paper2.Nonlinear.Receiving.OddInterior
