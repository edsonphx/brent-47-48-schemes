import Brent.Paper2.Nonlinear.Agent104DerivativeClosurePair

/-! Actual cross numerators in the same moving determinant quotient.
The raw cross identities hold on the entire polynomial plane. Only
the explicit subtraction of the moving cubic is passed to the quotient. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary
open Agent59JetSpectral
open Agent40CrossDerivative (raw_left_eval raw_right_eval)
open Agent71SingleAxisJet (JP constantDual dual_poly_ext moving_cubic_polynomial_binding)
open CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def coefficientPoly (n : CubicReduction.Coeff (DualNumber K)) : JP K :=
  CubicReduction.eval (CubicReduction.mapCoeff MvPolynomial.C n)
    (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem atPoint_coefficientPoly (n : CubicReduction.Coeff (DualNumber K))
    (a : Fin 2 → K) :
    atPoint a (coefficientPoly n)=
      CubicReduction.eval n (constantDual (a 0)) (constantDual (a 1)) := by
  have hn : CubicReduction.mapCoeff (atPoint a)
      (CubicReduction.mapCoeff MvPolynomial.C n)=n := by
    cases n
    simp [CubicReduction.mapCoeff,atPoint]
  rw [coefficientPoly,CubicReduction.map_eval,hn,atPoint_X,atPoint_X]

def polynomialOdd (b : GraphBase K) (p l m : K) (h : Fin 2) :
    CrossPolynomialOperator.M (JP K) 8 :=
  ringAffine (fun k => (movingOddAffine b p l m h k).map
    (MvPolynomial.C : DualNumber K →+* JP K))
    (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem atPoint_odd (b : GraphBase K) (p l m : K) (h : Fin 2)
    (a : Fin 2 → K) :
    (polynomialOdd b p l m h).map (atPoint a)=
      ringAffine (movingOddAffine b p l m h)
        (constantDual (a 0)) (constantDual (a 1)) := by
  have he (k : Fin 3) : ((movingOddAffine b p l m h k).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map (atPoint a)=
      movingOddAffine b p l m h k := by
    ext i j
    simp [Matrix.map_apply,atPoint]
  simp only [polynomialOdd,ringAffine,Matrix.map_add,Matrix.map_smul,he,atPoint_X]

theorem cross_map {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (A B N : CrossPolynomialOperator.M S 8) :
    (CommutatorIdentities.cross A B N).map f=
      CommutatorIdentities.cross (A.map f) (B.map f) (N.map f) := by
  simp [CommutatorIdentities.cross,Matrix.map_sub,Matrix.map_mul]

theorem polynomial_raw_left (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hl : (refR b l).det≠0) (h : Fin 2) :
    let a := (movingData b p l m).map (MvPolynomial.C : DualNumber K →+* JP K)
    CommutatorIdentities.cross (H a.right (MvPolynomial.X 1))
      (J a.left (MvPolynomial.X 0)) (polynomialOdd b p l m h)=
      fun i j => coefficientPoly (movingRaw b p l m h 0 i j) := by
  dsimp only [Data.map]
  ext i j
  apply dual_poly_ext
  intro t
  change ((CommutatorIdentities.cross _ _ _).map (atPoint t)) i j=
    atPoint t (coefficientPoly (movingRaw b p l m h 0 i j))
  rw [cross_map,atPoint_H,atPoint_J,atPoint_odd,atPoint_coefficientPoly]
  have e := raw_left_eval b u hδ hR hO p l m hl h
    (constantDual (t 0)) (constantDual (t 1)) i j
  simpa [ringAffine,movingEvenAffine,movingInverseAffine,movingData,
    movingRef,H,J] using e

theorem polynomial_raw_right (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hm : (refR b m).det≠0) (h : Fin 2) :
    let a := (movingData b p l m).map (MvPolynomial.C : DualNumber K →+* JP K)
    CommutatorIdentities.cross (H a.left (MvPolynomial.X 0))
      (J a.right (MvPolynomial.X 1)) (polynomialOdd b p l m h)=
      fun i j => coefficientPoly (movingRaw b p l m h 1 i j) := by
  dsimp only [Data.map]
  ext i j
  apply dual_poly_ext
  intro t
  change ((CommutatorIdentities.cross _ _ _).map (atPoint t)) i j=
    atPoint t (coefficientPoly (movingRaw b p l m h 1 i j))
  rw [cross_map,atPoint_H,atPoint_J,atPoint_odd,atPoint_coefficientPoly]
  have e := raw_right_eval b u hδ hR hO p l m hm h
    (constantDual (t 0)) (constantDual (t 1)) i j
  simpa [ringAffine,movingEvenAffine,movingInverseAffine,movingData,
    movingRef,H,J] using e

/-- The pivot multiplier, including its dual component, is retained
in the exact polynomial identity. It disappears only because the
specified ring map annihilates the moving determinant polynomial. -/
theorem polynomial_reduction (n q : CubicReduction.Coeff (DualNumber K)) :
    coefficientPoly n=
      MvPolynomial.C (n.ccd*scalarJetInv q.ccd.fst q.ccd.snd) *
        coefficientPoly q + coefficientPoly (reduceJet n q) := by
  have e := CubicReduction.exact_reduction
    (CubicReduction.mapCoeff (MvPolynomial.C : DualNumber K →+* JP K) n)
    (CubicReduction.mapCoeff MvPolynomial.C q)
    (MvPolynomial.C (n.ccd*scalarJetInv q.ccd.fst q.ccd.snd))
    (MvPolynomial.X 0) (MvPolynomial.X 1)
  rw [← CubicReduction.map_reduction] at e
  exact e

section Target
variable {T : Type*} [CommRing T]

theorem mapped_reduction (f : JP K →+* T)
    (n q : CubicReduction.Coeff (DualNumber K))
    (hz : f (coefficientPoly q)=0) :
    f (coefficientPoly (reduceJet n q))=f (coefficientPoly n) := by
  have e := congrArg f (polynomial_reduction n q)
  rw [map_add,map_mul,hz,mul_zero,zero_add] at e
  exact e.symm

def mappedReduced (f : JP K →+* T) (b : GraphBase K)
    (p l m : K) (h s : Fin 2) : CrossPolynomialOperator.M T 8 :=
  fun i j => f (coefficientPoly (movingReduced b p l m h s i j))

theorem mapped_actual_crosses (f : JP K →+* T)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hz : f (polyCubic (movingData b (rulingRatio b) l m))=0)
    (h : Fin 2) :
    let p := rulingRatio b
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    let N := (polynomialOdd b p l m h).map f
    mappedReduced f b p l m h 0=CommutatorIdentities.cross
      (H a.right d) (J a.left c) N ∧
    mappedReduced f b p l m h 1=CommutatorIdentities.cross
      (H a.left c) (J a.right d) N := by
  let p := rulingRatio b
  have hc : polyCubic (movingData b p l m)=
      coefficientPoly (movingCubic b p l m) :=
    moving_cubic_polynomial_binding b o.graph.physical o.donor o.Qunit
      o.intertwiner p l m o.distinct hs hp o.gramL o.gramR
  have hC : f (coefficientPoly (movingCubic b p l m))=0 := by
    rw [← hc]
    exact hz
  have eL := congrArg (fun A : CrossPolynomialOperator.M (JP K) 8 => A.map f)
    (polynomial_raw_left b o.graph.physical o.donor hR hO p l m o.refL h)
  have eM := congrArg (fun A : CrossPolynomialOperator.M (JP K) 8 => A.map f)
    (polynomial_raw_right b o.graph.physical o.donor hR hO p l m o.refR h)
  dsimp only [Data.map] at eL eM
  rw [cross_map,map_H,map_J] at eL eM
  dsimp only
  constructor
  · ext i j
    have e := congrArg (fun A : CrossPolynomialOperator.M T 8 => A i j) eL
    change _=f (coefficientPoly (movingRaw b p l m h 0 i j)) at e
    exact (mapped_reduction f _ _ hC).trans e.symm
  · ext i j
    have e := congrArg (fun A : CrossPolynomialOperator.M T 8 => A i j) eM
    change _=f (coefficientPoly (movingRaw b p l m h 1 i j)) at e
    exact (mapped_reduction f _ _ hC).trans e.symm

/-- The 16 swap and 32 weighted spectral equations for the actual
reduced cross matrices in the moving polynomial quotient. The
algebraic identities are the original swap and weighted projector
theorems, now applied over the quotient instead of DualNumber K. -/
theorem mapped_actual_interior (f : JP K →+* T)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hz : f (polyCubic (movingData b (rulingRatio b) l m))=0)
    (h g : Fin 2) :
    let p := rulingRatio b
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    let s := sample a g c d
    let w := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
    let L := vec (offBlock (mappedReduced f b p l m h 0) g)
    let M := vec (offBlock (mappedReduced f b p l m h 1) g)
    s.q • L+s.K.mulVec M=0 ∧
      w • s.P.mulVec L=0 ∧ w • s.Q.mulVec M=0 := by
  let p := rulingRatio b
  let a := ((movingData b p l m).map
    (MvPolynomial.C : DualNumber K →+* JP K)).map f
  let c := f (MvPolynomial.X 0)
  let d := f (MvPolynomial.X 1)
  let N := (polynomialOdd b p l m h).map f
  have pair := mapped_physical_pair f o hO hs hp hz
  obtain ⟨hL,hM⟩ := mapped_actual_crosses f o hR hO hs hp hz h
  dsimp only
  constructor
  · apply swap_row _ _ _ _ _ _ pair.evenB pair.evenJ
    rw [hL,hM]
    exact full_root_swap _ _ _ _ N _ _ pair.JH pair.HJ pair.BI pair.IB
  · rw [hL,hM]
    exact WeightedCrossProjector.both_weighted_projectors pair g N

end Target

theorem quotient_actual_interior {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (h g : Fin 2) :
    let p := rulingRatio b
    let f := Ideal.Quotient.mk (movingIdeal b p l m)
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    let s := sample a g c d
    let w := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
    let L := vec (offBlock (mappedReduced f b p l m h 0) g)
    let M := vec (offBlock (mappedReduced f b p l m h 1) g)
    s.q • L+s.K.mulVec M=0 ∧
      w • s.P.mulVec L=0 ∧ w • s.Q.mulVec M=0 := by
  dsimp only
  apply mapped_actual_interior _ o hR hO hs hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

end
end Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
