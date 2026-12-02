import Brent.Paper2.Nonlinear.Agent79JetProjectorMoving
import Brent.Paper2.Nonlinear.Agent71SingleAxisJetPolynomialLift

/-! The moving spectral pair in the actual polynomial cubic quotient.
Only identities valid at *all* constant chart points are lifted by
dual_poly_ext. The determinant difference is imposed in the quotient
itself, not inferred from evaluations on a finite set. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary
open Agent59JetSpectral
open Agent79JetProjector (moving_trace_pair gap_map_ring)
open Agent71SingleAxisJet (JP constantDual dual_poly_ext)
open CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR rulingRatio)
open Agent25SpectralTrace (traceGap)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def atPoint (a : Fin 2 → K) : JP K →+* DualNumber K :=
  MvPolynomial.eval (fun i => constantDual (a i))

theorem atPoint_ref (r : Ref (DualNumber K)) (a : Fin 2 → K) :
    (r.map MvPolynomial.C).map (atPoint a)=r := by
  cases r
  simp [Ref.map,atPoint,Matrix.map_map]
  all_goals try (ext i j; simp [Matrix.map_apply,atPoint])

theorem atPoint_X (a : Fin 2 → K) (i : Fin 2) :
    atPoint a (MvPolynomial.X i)=constantDual (a i) := by
  simp [atPoint]

theorem atPoint_H (r : Ref (DualNumber K)) (a : Fin 2 → K) (i : Fin 2) :
    (H (r.map MvPolynomial.C) (MvPolynomial.X i)).map (atPoint a)=
      H r (constantDual (a i)) := by
  rw [map_H,atPoint_ref,atPoint_X]

theorem atPoint_J (r : Ref (DualNumber K)) (a : Fin 2 → K) (i : Fin 2) :
    (J (r.map MvPolynomial.C) (MvPolynomial.X i)).map (atPoint a)=
      J r (constantDual (a i)) := by
  rw [map_J,atPoint_ref,atPoint_X]

theorem atPoint_q (r : Ref (DualNumber K)) (a : Fin 2 → K) (i : Fin 2) :
    atPoint a (q (r.map MvPolynomial.C) (MvPolynomial.X i))=
      q r (constantDual (a i)) := by
  rw [map_q,atPoint_ref,atPoint_X]

/-- The two reference identities, parity, and balance are exact
polynomial identities, before passage to any cubic quotient. -/
theorem polynomial_reference (b : GraphBase K) (u : UnitOpen b.physical)
    (x dx : K) (i : Fin 2)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    let r := (movingRef b x dx).map (MvPolynomial.C : DualNumber K →+* JP K)
    let c := (MvPolynomial.X i : JP K)
    Even8 (H r c) ∧ Even8 (J r c) ∧
      H r c*J r c=q r c • (1 : CrossPolynomialOperator.M (JP K) 8) ∧
      J r c*H r c=q r c • (1 : CrossPolynomialOperator.M (JP K) 8) ∧
      ringBalanced (H r c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j k hjk
    apply dual_poly_ext
    intro a
    change ((H _ _).map (atPoint a)) j k=atPoint a 0
    rw [atPoint_H,map_zero]
    exact (moving_reference_even b u x dx (constantDual (a i)) hd hR hL).1 j k hjk
  · intro j k hjk
    apply dual_poly_ext
    intro a
    change ((J _ _).map (atPoint a)) j k=atPoint a 0
    rw [atPoint_J,map_zero]
    exact (moving_reference_even b u x dx (constantDual (a i)) hd hR hL).2 j k hjk
  · ext j k
    apply dual_poly_ext
    intro a
    change ((H _ _*J _ _).map (atPoint a)) j k=
      ((_ • (1 : CrossPolynomialOperator.M (JP K) 8)).map (atPoint a)) j k
    rw [Matrix.map_mul,atPoint_H,atPoint_J,Matrix.map_smul,atPoint_q,Matrix.map_one]
    exact congrArg (fun A : Jet8 K => A j k)
      (moving_inverse_pair b u x dx (constantDual (a i)) hd hc hr hR hL).1
  · ext j k
    apply dual_poly_ext
    intro a
    change ((J _ _*H _ _).map (atPoint a)) j k=
      ((_ • (1 : CrossPolynomialOperator.M (JP K) 8)).map (atPoint a)) j k
    rw [Matrix.map_mul,atPoint_H,atPoint_J,Matrix.map_smul,atPoint_q,Matrix.map_one]
    exact congrArg (fun A : Jet8 K => A j k)
      (moving_inverse_pair b u x dx (constantDual (a i)) hd hc hr hR hL).2
  · unfold ringBalanced
    apply dual_poly_ext
    intro a
    change atPoint a (block (H _ _) 0).det=atPoint a (block (H _ _) 1).det
    simp only [RingHom.map_det,map_block,atPoint_H]
    exact moving_reference_balance b u x dx (constantDual (a i)) hd hc hr hR hL

/-- The actual normalized moving trace pair is polynomial, rather
than just an assertion in the dual numbers at physical points. -/
theorem polynomial_traces {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    let a := (movingData b (rulingRatio b) l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)
    traceGap (H a.right (MvPolynomial.X 1)*J a.left (MvPolynomial.X 0))=0 ∧
      traceGap (H a.left (MvPolynomial.X 0)*J a.right (MvPolynomial.X 1))=0 := by
  dsimp only [Data.map]
  constructor
  · apply dual_poly_ext
    intro t
    change atPoint t _=atPoint t 0
    rw [← gap_map_ring,Matrix.map_mul,atPoint_H,atPoint_J,map_zero]
    exact (moving_trace_pair o hO hs hp (constantDual (t 0)) (constantDual (t 1))).1
  · apply dual_poly_ext
    intro t
    change atPoint t _=atPoint t 0
    rw [← gap_map_ring,Matrix.map_mul,atPoint_H,atPoint_J,map_zero]
    exact (moving_trace_pair o hO hs hp (constantDual (t 0)) (constantDual (t 1))).2

section Map
variable {T : Type*} [CommRing T]

theorem even_map (f : JP K →+* T) (A : CrossPolynomialOperator.M (JP K) 8)
    (h : Even8 A) : Even8 (A.map f) := by
  intro i j hij
  change f (A i j)=0
  rw [h i j hij,map_zero]

theorem mapped_reference (f : JP K →+* T)
    (b : GraphBase K) (u : UnitOpen b.physical)
    (x dx : K) (i : Fin 2)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    let r := ((movingRef b x dx).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X i)
    Even8 (H r c) ∧ Even8 (J r c) ∧
      H r c*J r c=q r c • (1 : CrossPolynomialOperator.M T 8) ∧
      J r c*H r c=q r c • (1 : CrossPolynomialOperator.M T 8) ∧
      ringBalanced (H r c) := by
  obtain ⟨heH,heJ,hiH,hiJ,hB⟩ :=
    polynomial_reference b u x dx i hd hc hr hR hL
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [map_H] using even_map f _ heH
  · simpa only [map_J] using even_map f _ heJ
  · simpa only [Matrix.map_mul,map_H,map_J,Matrix.map_smul,map_q,Matrix.map_one]
      using congrArg (fun A : CrossPolynomialOperator.M (JP K) 8 => A.map f) hiH
  · simpa only [Matrix.map_mul,map_H,map_J,Matrix.map_smul,map_q,Matrix.map_one]
      using congrArg (fun A : CrossPolynomialOperator.M (JP K) 8 => A.map f) hiJ
  · exact (by
      unfold ringBalanced at hB ⊢
      simpa only [RingHom.map_det,map_block,map_H] using congrArg f hB)

/-- Full physical spectral pair over an arbitrary target of the actual
dual polynomial ring in which the moving determinant cubic vanishes.
In particular the target may be the nonreduced cubic quotient. -/
theorem mapped_physical_pair (f : JP K →+* T)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hz : f (polyCubic (movingData b (rulingRatio b) l m))=0) :
    let a := ((movingData b (rulingRatio b) l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
      (J a.left c) (J a.right d) (q a.left c) (q a.right d) := by
  let p := rulingRatio b
  let a := ((movingData b p l m).map
    (MvPolynomial.C : DualNumber K →+* JP K)).map f
  let c := f (MvPolynomial.X 0)
  let d := f (MvPolynomial.X 1)
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  obtain ⟨el,ejl,il,jl,bl⟩ := mapped_reference f b o.graph.physical
    l (rootDot p l m) 0 hd hc o.r o.refL o.gramL
  obtain ⟨em,ejm,im,jm,bm⟩ := mapped_reference f b o.graph.physical
    m (rootDot p m l) 1 hd hc o.r o.refR o.gramR
  have ht := polynomial_traces o hO hs hp
  have htL : traceGap (H a.right d*J a.left c)=0 := by
    have e := congrArg f ht.1
    rw [← gap_map_ring,Matrix.map_mul,map_H,map_J,map_zero] at e
    exact e
  have htM : traceGap (H a.left c*J a.right d)=0 := by
    have e := congrArg f ht.2
    rw [← gap_map_ring,Matrix.map_mul,map_H,map_J,map_zero] at e
    exact e
  have hgap : cubic a c d=0 := by
    rw [← cubic_map]
    exact hz
  change WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
    (J a.left c) (J a.right d) (q a.left c) (q a.right d)
  refine ⟨el,em,ejl,ejm,il,jl,im,jm,bl,bm,?_,sub_eq_zero.mp htL,sub_eq_zero.mp htM⟩
  unfold cubic at hgap
  rw [SmallDet.det4_eq,SmallDet.det4_eq] at hgap
  have e : (block (H a.right d) 0-block (H a.left c) 0).det=
      (block (H a.right d) 1-block (H a.left c) 1).det := sub_eq_zero.mp hgap
  rw [show block (H a.left c) 0-block (H a.right d) 0=
      -(block (H a.right d) 0-block (H a.left c) 0) by abel,
    show block (H a.left c) 1-block (H a.right d) 1=
      -(block (H a.right d) 1-block (H a.left c) 1) by abel,
    Matrix.det_neg,Matrix.det_neg,e]

end Map

def movingIdeal (b : GraphBase K) (p l m : K) : Ideal (JP K) :=
  Ideal.span {polyCubic (movingData b p l m)}

abbrev MovingQuotient (b : GraphBase K) (p l m : K) :=
  JP K ⧸ movingIdeal b p l m

/-- The exact moving cubic quotient has both physical spectral traces,
both inverse identities and determinant equality, unconditionally on
the already specified physical open chart. No spectral weight is
cancelled in this ring. -/
theorem quotient_physical_pair {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    let p := rulingRatio b
    let f := Ideal.Quotient.mk (movingIdeal b p l m)
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
      (J a.left c) (J a.right d) (q a.left c) (q a.right d) := by
  dsimp only
  apply mapped_physical_pair _ o hO hs hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

end
end Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
