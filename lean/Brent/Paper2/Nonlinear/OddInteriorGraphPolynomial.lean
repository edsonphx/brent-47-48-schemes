import Brent.Paper2.Nonlinear.OddInteriorGraphBinding

/-! development contributor: polynomial first-jet interface for the moving cubic.
The coefficient ring is dual numbers; no field instance or
cancellation of nilpotents is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open scoped BigOperators
open MvPolynomial
open PhysicalSource OddJetCoefficients
open CrossPolynomialOperator (H J q)
open CrossProjectorBinding (Even8)
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

abbrev GP (K : Type*) := MvPolynomial (Fin 2) (DualNumber K)
abbrev P (K : Type*) := MvPolynomial (Fin 2) K

def graphCubicPoly (b : GraphBase K) (p l m : K) : GP K :=
  CubicReduction.eval (CubicReduction.mapCoeff MvPolynomial.C (cubicJet b p l m))
    (MvPolynomial.X 0) (MvPolynomial.X 1)

def graphCubicIdeal (b : GraphBase K) (p l m : K) : Ideal (GP K) :=
  Ideal.span {graphCubicPoly b p l m}

abbrev GraphCoordinate (b : GraphBase K) (p l m : K) :=
  GP K ⧸ graphCubicIdeal b p l m

def graphConstants (b : GraphBase K) (p l m : K) :
    DualNumber K →+* GraphCoordinate b p l m :=
  (Ideal.Quotient.mk (graphCubicIdeal b p l m)).comp MvPolynomial.C

def graphCoord (b : GraphBase K) (p l m : K) (i : Fin 2) :
    GraphCoordinate b p l m :=
  Ideal.Quotient.mk (graphCubicIdeal b p l m) (MvPolynomial.X i)

theorem graph_cubic_zero (b : GraphBase K) (p l m : K) :
    CubicReduction.eval (CubicReduction.mapCoeff (graphConstants b p l m)
      (cubicJet b p l m)) (graphCoord b p l m 0) (graphCoord b p l m 1)=0 := by
  have h : Ideal.Quotient.mk (graphCubicIdeal b p l m) (graphCubicPoly b p l m)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa [graphCubicPoly,graphConstants,graphCoord,CubicReduction.eval,
    CubicReduction.mapCoeff] using h

def graphPolyRow (b : GraphBase K) (p l m : K) (i : Fin 104) (j : Fin 448) : GP K :=
  OddJetCoefficient.pointRow
    (graphSample MvPolynomial.C b p l m (MvPolynomial.X 0) (MvPolynomial.X 1)) i j

theorem graph_sample_map {A B : Type*} [CommRing A] [CommRing B]
    (f : DualNumber K →+* A) (g : A →+* B) (b : GraphBase K)
    (p l m : K) (c d : A) :
    OddJetCoefficient.mapSample g (graphSample f b p l m c d)=
      graphSample (g.comp f) b p l m (g c) (g d) := by
  -- Only the two reference pencils are used by genericSample.
  -- Its two diagonal coordinates do not enter any interior row.
  let a : CrossPolynomialOperator.Data (DualNumber K) :=
    ⟨graphReference b p l m,graphReference b p m l,0,0⟩
  change OddJetCoefficient.mapSample g (genericSample (a.map f) c d)=
    genericSample (a.map (g.comp f)) (g c) (g d)
  rw [genericSample_map,CrossPolynomialOperator.map_map_data]

theorem graph_poly_row_quotient (b : GraphBase K) (p l m : K)
    (i : Fin 104) (j : Fin 448) :
    Ideal.Quotient.mk (graphCubicIdeal b p l m) (graphPolyRow b p l m i j)=
      OddJetCoefficient.pointRow
        (graphSample (graphConstants b p l m) b p l m
          (graphCoord b p l m 0) (graphCoord b p l m 1)) i j := by
  rw [graphPolyRow,OddJetCoefficient.map_pointRow,graph_sample_map]
  rfl

/-- Exact polynomial division certificate for the physical jet
vector, not an inference from the graph witness samples. The premise
is supplied by graph_actual_point_rows. -/
theorem graph_interior_divisibility (b : GraphBase K) (p l m : K)
    (h : (pointMatrix (graphSample (graphConstants b p l m) b p l m
      (graphCoord b p l m 0) (graphCoord b p l m 1))).mulVec
      (fun j => graphConstants b p l m (graphPacked b p l m j))=0)
    (i : Fin 104) :
    graphCubicPoly b p l m ∣
      ∑ j : Fin 448,MvPolynomial.C (graphPacked b p l m j)*graphPolyRow b p l m i j := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he := congrFun h i
  change Ideal.Quotient.mk (graphCubicIdeal b p l m)
    (∑ j : Fin 448,MvPolynomial.C (graphPacked b p l m j)*graphPolyRow b p l m i j)=0
  simp only [map_sum,map_mul,graph_poly_row_quotient]
  simpa [pointMatrix,Matrix.mulVec,dotProduct,graphConstants,mul_comm] using he

/-- Embed coefficient jets into the dual numbers over the polynomial
ring, with c and d held as formal indeterminates. -/
def coeffToPolyJet : DualNumber K →+* DualNumber (P K) where
  toFun x := ⟨MvPolynomial.C x.fst,MvPolynomial.C x.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' := by intro x y; apply TrivSqZeroExt.ext <;> simp
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,map_add,map_mul]

def polynomialToJet : GP K →+* DualNumber (P K) :=
  MvPolynomial.eval₂Hom coeffToPolyJet
    (fun i => (⟨MvPolynomial.X i,0⟩ : DualNumber (P K)))

def polynomialJetAt : JetAt (GP K) (P K) where
  value := {
    toFun := fun a => (polynomialToJet a).fst
    map_one' := by simp
    map_zero' := by simp
    map_add' := by intro a b; simp
    map_mul' := by intro a b; simp [TrivSqZeroExt.fst_mul] }
  tangent := {
    toFun := fun a => (polynomialToJet a).snd
    map_zero' := by simp
    map_add' := by intro a b; simp }
  product := by
    intro a b
    simp [DualNumber.snd_mul,smul_eq_mul,mul_comm,add_comm]

@[simp] theorem polyJet_value_C (a : DualNumber K) :
    (polynomialJetAt (K:=K)).value (MvPolynomial.C a)=MvPolynomial.C a.fst := by
  change (polynomialToJet (MvPolynomial.C a)).fst=_
  simp [polynomialToJet,coeffToPolyJet]

@[simp] theorem polyJet_tangent_C (a : DualNumber K) :
    (polynomialJetAt (K:=K)).tangent (MvPolynomial.C a)=MvPolynomial.C a.snd := by
  change (polynomialToJet (MvPolynomial.C a)).snd=_
  simp [polynomialToJet,coeffToPolyJet]

theorem graph_polyJet_value_eq (a : GP K) :
    (polynomialJetAt (K:=K)).value a=
      MvPolynomial.map (dualJetAt (K:=K)).value a := by
  have h : (polynomialJetAt (K:=K)).value=
      MvPolynomial.map (dualJetAt (K:=K)).value := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [dualJetAt]
    · intro i
      change (polynomialToJet (MvPolynomial.X i)).fst=_
      simp [polynomialToJet]
  exact congrArg (fun f : GP K →+* P K => f a) h


/-- Exact coefficient extraction for the common c²d pivot. The
specialized cubic cannot vanish when the constant part of its
mixed coefficient is nonzero. No finite-point test is used. -/
theorem graph_cubic_pivot_coefficient (b : GraphBase K) (p l m : K) :
    MvPolynomial.coeff
      ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1) +
        Finsupp.single 1 1)
      (MvPolynomial.map (dualJetAt (K:=K)).value (graphCubicPoly b p l m)) =
        (cubicJet b p l m).ccd.fst := by
  classical
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let e := (u+u)+v
  have hu : u≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have hv : v≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have huu : u+u≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 1) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have huv : u+v≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have hvv : v+v≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have huuu : (u+u)+u≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have huvv : u+(v+v)≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  have hvvv : (v+v)+v≠e := by
    intro h
    have h' := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    norm_num [u,v,e,Finsupp.add_apply,Finsupp.single_apply] at h'
  change MvPolynomial.coeff e
    (MvPolynomial.map (dualJetAt (K:=K)).value (graphCubicPoly b p l m)) = _
  simp only [graphCubicPoly,CubicReduction.eval,CubicReduction.mapCoeff,
    map_add,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]
  simp only [pow_succ,pow_zero,one_mul,MvPolynomial.C_apply,MvPolynomial.X,
    MvPolynomial.monomial_mul,zero_add,mul_one,MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial]
  change
    (if u=e then _ else 0) + (if v=e then _ else 0) +
    (if u+u=e then _ else 0) + (if u+v=e then _ else 0) +
    (if v+v=e then _ else 0) + (if (u+u)+u=e then _ else 0) +
    (if (u+u)+v=e then _ else 0) + (if u+(v+v)=e then _ else 0) +
    (if (v+v)+v=e then _ else 0) = _
  simp only [if_neg hu,if_neg hv,if_neg huu,if_neg huv,if_neg hvv,
    if_neg huuu,if_pos (show (u+u)+v=e from rfl),if_neg huvv,if_neg hvvv,
    zero_add,add_zero] <;> rfl

theorem graph_cubic_nonzero_of_pivot (b : GraphBase K) (p l m : K)
    (hp : (cubicJet b p l m).ccd.fst≠0) :
    MvPolynomial.map (dualJetAt (K:=K)).value (graphCubicPoly b p l m)≠0 := by
  intro h
  have hc := graph_cubic_pivot_coefficient b p l m
  rw [h,MvPolynomial.coeff_zero] at hc
  exact hp hc.symm


/-- development contributor: the derivative polynomial row lies in the ideal of
the specialized cubic. Constant-vector elimination is used here,
and nonzero specialized cubic is the only cancellation premise. -/
theorem graph_derivative_divisibility (b : GraphBase K) (p l m : K)
    (h : (pointMatrix (graphSample (graphConstants b p l m) b p l m
      (graphCoord b p l m 0) (graphCoord b p l m 1))).mulVec
      (fun j => graphConstants b p l m (graphPacked b p l m j))=0)
    (hC : MvPolynomial.map (dualJetAt (K:=K)).value
      (graphCubicPoly b p l m)≠0)
    (h0 : ∀ j,(graphPacked b p l m j).fst=0) (i : Fin 104) :
    MvPolynomial.map (dualJetAt (K:=K)).value (graphCubicPoly b p l m) ∣
      ∑ j : Fin 448,MvPolynomial.C (derivativeVector b p l m j)*
        MvPolynomial.map (dualJetAt (K:=K)).value (graphPolyRow b p l m i j) := by
  have e := jet_divisibility_constant_zero (polynomialJetAt (K:=K))
    (graphCubicPoly b p l m) (graphPolyRow b p l m i)
    (fun j => MvPolynomial.C (graphPacked b p l m j))
    (graph_interior_divisibility b p l m h i)
    (by rwa [graph_polyJet_value_eq])
    (fun j => by simp [h0 j])
  simp only [polyJet_tangent_C,graph_polyJet_value_eq,graphPacked_snd] at e
  have hv (j : Fin 448) : (graphPacked b p l m j).snd=derivativeVector b p l m j :=
    congrFun (graphPacked_snd b p l m) j
  simpa only [hv] using e


/-- The nonzero-specialized-cubic premise in the derivative
contraction is supplied by the very same pivot unit already needed
for the physical coefficient reduction. -/
theorem graph_derivative_divisibility_of_pivot (b : GraphBase K) (p l m : K)
    (h : (pointMatrix (graphSample (graphConstants b p l m) b p l m
      (graphCoord b p l m 0) (graphCoord b p l m 1))).mulVec
      (fun j => graphConstants b p l m (graphPacked b p l m j))=0)
    (hp : (cubicJet b p l m).ccd.fst≠0)
    (h0 : ∀ j,(graphPacked b p l m j).fst=0) (i : Fin 104) :
    MvPolynomial.map (dualJetAt (K:=K)).value (graphCubicPoly b p l m) ∣
      ∑ j : Fin 448,MvPolynomial.C (derivativeVector b p l m j)*
        MvPolynomial.map (dualJetAt (K:=K)).value (graphPolyRow b p l m i j) :=
  graph_derivative_divisibility b p l m h
    (graph_cubic_nonzero_of_pivot b p l m hp) h0 i

end
end Brent.Paper2.Nonlinear.Receiving.OddInterior
