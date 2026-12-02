import Brent.Paper2.Nonlinear.OddInteriorGraph

/-! development contributor: evaluate the actual moving-root coefficient matrices
in arbitrary target rings, including the cubic quotient over dual
numbers. The graph inputs below are precisely source parity,
baseline commutation, pure cubic support, affine inversion and
cross compatibility, not assumptions on the odd interior rows. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open scoped BigOperators
open PhysicalSource OddJetCoefficients OddJetClearing
open CrossPolynomialOperator (H J q)
open CrossProjectorBinding (Even8)
noncomputable section

variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

def graphReference (b : GraphBase K) (p l m : K) :
    CrossPolynomialOperator.Ref (DualNumber K) :=
  let r := refJet b p l m
  let u := Ujet b p l m
  let j0 := J0jet b l (MovingRulingRootJets.velocity p l m)
  let j1 := J1jet b l (MovingRulingRootJets.velocity p l m)
  let a := u*j0
  let s := (⟨(2 : K)⁻¹,0⟩ : DualNumber K)*
    (∑ i : Fin 4,a (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))
  let beta := (s • a-a*a) 0 0
  ⟨r,u,j0,j1,s,beta⟩

def graphSample (f : DualNumber K →+* A) (b : GraphBase K) (p l m : K)
    (c d : A) : OddJetCoefficient.Sample A :=
  let L := (graphReference b p l m).map f
  let M := (graphReference b p m l).map f
  interiorSample (H L c) (H M d) (J L c) (J M d) (q M d) c d

def graphMapped (f : DualNumber K →+* A) (b : GraphBase K) (p l m : K) :
    Fin 2 → Fin 7 → B8 (A:=A) :=
  fun ch k => (graphCoefficients b p l m ch k).map f

theorem graphMapped_pack (f : DualNumber K →+* A) (b : GraphBase K) (p l m : K) :
    pack (graphMapped f b p l m)=fun j => f (graphPacked b p l m j) := rfl

theorem graph_J_left (f : DualNumber K →+* A) (b : GraphBase K) (p l m : K)
    (c d : A) : jetAffine f (inverseAffineJet b p l m 0) c d=
      J ((graphReference b p l m).map f) c := by
  simp [jetAffine,inverseAffineJet,J,graphReference,CrossPolynomialOperator.Ref.map]

theorem graph_J_right (f : DualNumber K →+* A) (b : GraphBase K) (p l m : K)
    (c d : A) : jetAffine f (inverseAffineJet b p l m 1) c d=
      J ((graphReference b p m l).map f) d := by
  simp [jetAffine,inverseAffineJet,J,graphReference,CrossPolynomialOperator.Ref.map]

theorem graph_eval_reduced (f : DualNumber K →+* A) (b : GraphBase K) (p l m : K)
    (hp : (cubicJet b p l m).ccd.fst≠0)
    (hl : (cubicJet b p l m).ccc=0) (hm : (cubicJet b p l m).ddd=0)
    (h0 : ∀ ch : Fin 2,
      physicalOddAffine b p l m 0 0*inverseAffineJet b p l m ch 0*
        physicalOddAffine b p l m 1 0=
      physicalOddAffine b p l m 1 0*inverseAffineJet b p l m ch 0*
        physicalOddAffine b p l m 0 0)
    (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (cubicJet b p l m)) c d=0)
    (ch : Fin 2) :
    evalSeven (graphSample f b p l m c d) (graphMapped f b p l m) ch=
      CommutatorIdentities.odd
        (jetAffine f (physicalOddAffine b p l m 0) c d)
        (jetAffine f (physicalOddAffine b p l m 1) c d)
        (jetAffine f (inverseAffineJet b p l m ch) c d) := by
  ext i j
  rw [jet_comm_expand _ _ _ _ _ _ (h0 ch)]
  change _=CubicReduction.eval
    (CubicReduction.mapCoeff f (oddCoeffJet b p l m ch i j)) c d
  have hr : CubicReduction.eval
      (CubicReduction.mapCoeff f (oddCoeffJet b p l m ch i j)) c d=
      CubicReduction.eval (CubicReduction.mapCoeff f (actualReduced b p l m ch i j)) c d := by
    unfold actualReduced reduceJet
    rw [CubicReduction.map_reduction]
    exact CubicReduction.on_cubic _ _ _ _ _ hz
  rw [hr]
  have hs := graph_actual_reduced_support b p l m hp hl hm i j
  fin_cases ch
  · have h1 : (CubicReduction.mapCoeff f (actualReduced b p l m 0 i j)).ccd=0 := by
      simp [CubicReduction.mapCoeff,hs.1]
    have h2 : (CubicReduction.mapCoeff f (actualReduced b p l m 0 i j)).ddd=0 := by
      simp [CubicReduction.mapCoeff,hs.2.1]
    rw [CubicReduction.left_basis _ c d h1 h2]
    simp [evalSeven,graphSample,interiorSample,graphMapped,graphCoefficients,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
      CubicReduction.vector,CubicReduction.mapCoeff,Fin.sum_univ_succ] <;> ring
  · have h1 : (CubicReduction.mapCoeff f (actualReduced b p l m 1 i j)).ccd=0 := by
      simp [CubicReduction.mapCoeff,hs.2.2.1]
    have h2 : (CubicReduction.mapCoeff f (actualReduced b p l m 1 i j)).ccc=0 := by
      simp [CubicReduction.mapCoeff,hs.2.2.2]
    rw [CubicReduction.right_basis _ c d h1 h2]
    simp [evalSeven,graphSample,interiorSample,graphMapped,graphCoefficients,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
      CubicReduction.vector,CubicReduction.mapCoeff,Fin.sum_univ_succ] <;> ring

/-- The actual graph interior constraints in the cubic quotient.
The four cross equations may be supplied by the cross-jet theorem;
no centralizer or odd trace equation is a premise. -/
theorem graph_actual_point_rows (f : DualNumber K →+* A)
    (b : GraphBase K) (p l m : K)
    (hp : (cubicJet b p l m).ccd.fst≠0)
    (hl : (cubicJet b p l m).ccc=0) (hm : (cubicJet b p l m).ddd=0)
    (h0 : ∀ ch : Fin 2,
      physicalOddAffine b p l m 0 0*inverseAffineJet b p l m ch 0*
        physicalOddAffine b p l m 1 0=
      physicalOddAffine b p l m 1 0*inverseAffineJet b p l m ch 0*
        physicalOddAffine b p l m 0 0)
    (hN : ∀ h k,Odd8 (physicalOddAffine b p l m h k))
    (hJ : ∀ ch k,Even8 (inverseAffineJet b p l m ch k))
    (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (cubicJet b p l m)) c d=0)
    (hHl : Even8 (H ((graphReference b p l m).map f) c))
    (hHm : Even8 (H ((graphReference b p m l).map f) d))
    (hInv : H ((graphReference b p m l).map f) d*
      J ((graphReference b p m l).map f) d=
      q ((graphReference b p m l).map f) d • (1 : B8 (A:=A)))
    (hcL : ∀ h : Fin 2,CommutatorIdentities.cross
      (H ((graphReference b p m l).map f) d)
      (J ((graphReference b p l m).map f) c)
      (jetAffine f (physicalOddAffine b p l m h) c d)=0)
    (hcM : ∀ h : Fin 2,CommutatorIdentities.cross
      (H ((graphReference b p l m).map f) c)
      (J ((graphReference b p m l).map f) d)
      (jetAffine f (physicalOddAffine b p l m h) c d)=0) :
    (pointMatrix (graphSample f b p l m c d)).mulVec
      (fun j => f (graphPacked b p l m j))=0 := by
  rw [← graphMapped_pack]
  let L := (graphReference b p l m).map f
  let M := (graphReference b p m l).map f
  let N (h : Fin 2) := jetAffine f (physicalOddAffine b p l m h) c d
  have hJl : Even8 (J L c) := by
    rw [← graph_J_left f b p l m c d]
    exact affine_even f _ (hJ 0) c d
  have hJm : Even8 (J M d) := by
    rw [← graph_J_right f b p l m c d]
    exact affine_even f _ (hJ 1) c d
  change (pointMatrix (interiorSample (H L c) (H M d) (J L c) (J M d)
    (q M d) c d)).mulVec (pack (graphMapped f b p l m))=0
  apply rows_of_evaluations _ _ _ _ (N 0) (N 1) _ _ _ _
    hHm hHl hJl hJm hInv (hcL 0) (hcL 1) (hcM 0) (hcM 1)
  · intro ch k
    exact even8_map f (graph_coeff_even b p l m hN hJ ch k)
  · have e := graph_eval_reduced f b p l m hp hl hm h0 c d hz 0
    rwa [graph_J_left] at e
  · have e := graph_eval_reduced f b p l m hp hl hm h0 c d hz 1
    rwa [graph_J_right] at e

end
end Brent.Paper2.Nonlinear.Receiving.OddInterior
