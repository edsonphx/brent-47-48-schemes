import Brent.Paper2.FieldModelGeometry
import Brent.Paper2.BinaryOrbit.IndependentRelations
import Brent.BinaryScheme.ParameterRigidity
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Selected-equation comparison and square-zero lifting for the actual
48-term Brent point, uniformly under every field-valued coefficient map
from the local integers at three. The proof of the subsystem comparison
uses the full free-coordinate chart, not an unsupported implication from
regularity to formal smoothness. Adapted from the existing binary
selected-equation infrastructure. -/

namespace Brent.Paper2.PublicationSmoothness
open IsLocalRing MvPolynomial
open Brent.Paper2.BinaryOrbit (spanFinrank_le_of_independent_relations)
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K]

abbrev Poly48 := MvPolynomial (Variable Vertex Term48) K
abbrev Eq48 := EquationIndex Vertex

def ambientMark (q : Decomposition K Vertex Term48) : Ideal (Poly48 (K:=K)) :=
  RingHom.ker (eval q.coordinates)

instance ambientMark_prime (q : Decomposition K Vertex Term48) :
    (ambientMark q).IsPrime := RingHom.ker_isPrime _

abbrev AmbientLocal (q : Decomposition K Vertex Term48) :=
  Localization.AtPrime (ambientMark q)

private theorem ambient_units (q : Decomposition K Vertex Term48) (hq : q.Solves)
    (s : (ambientMark q).primeCompl) :
    IsUnit (toPointLocalRing q hq (s : Poly48 (K:=K))) := by
  rw [toPointLocalRing_apply]
  exact IsLocalization.map_units (PointLocalRing q hq)
    (⟨Ideal.Quotient.mk _ (s : Poly48 (K:=K)),s.property⟩ :
      (pointIdeal q hq).primeCompl)

def ambientToPoint (q : Decomposition K Vertex Term48) (hq : q.Solves) :
    AmbientLocal q →+* PointLocalRing q hq :=
  IsLocalization.lift (M := (ambientMark q).primeCompl)
    (g := (toPointLocalRing q hq).toRingHom) (ambient_units q hq)

theorem ambientToPoint_algebraMap (q : Decomposition K Vertex Term48) (hq : q.Solves)
    (g : Poly48 (K:=K)) :
    ambientToPoint q hq (algebraMap _ (AmbientLocal q) g) = toPointLocalRing q hq g :=
  IsLocalization.lift_eq _ _

theorem ambientToPoint_surjective (q : Decomposition K Vertex Term48) (hq : q.Solves) :
    Function.Surjective (ambientToPoint q hq) := by
  intro z
  obtain ⟨b,t,rfl⟩ := IsLocalization.exists_mk'_eq (pointIdeal q hq).primeCompl z
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (t : CoordinateRing K Vertex Term48)
  have hs' : s ∈ (ambientMark q).primeCompl := by
    intro h
    apply t.property
    rw [← hs]
    exact h
  let t' : (ambientMark q).primeCompl := ⟨s,hs'⟩
  refine ⟨IsLocalization.mk' (AmbientLocal q) a t',?_⟩
  apply (IsLocalization.lift_mk'_spec (ambient_units q hq) _ _ _).mpr
  change algebraMap _ (PointLocalRing q hq) (Ideal.Quotient.mk _ a) =
    algebraMap _ (PointLocalRing q hq) (Ideal.Quotient.mk _ s) *
      IsLocalization.mk' (PointLocalRing q hq) b t
  rw [ha,hs]
  exact (IsLocalization.mk'_spec' (PointLocalRing q hq) b t).symm

def selectedEquation (e : Eq48) : Poly48 (K:=K) :=
  equation K Vertex Term48 e.1 e.2.1 e.2.2

def selectedIdeal (q : Decomposition K Vertex Term48) (_hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) : Ideal (AmbientLocal q) :=
  Ideal.span (Set.range fun i =>
    algebraMap _ (AmbientLocal q) (selectedEquation (K:=K) (eqn i)))

theorem selectedIdeal_le_maximal (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) :
    selectedIdeal q hq eqn ≤ maximalIdeal (AmbientLocal q) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  apply Ideal.mem_map_of_mem
  change eval q.coordinates (selectedEquation (K:=K) (eqn i)) = 0
  rw [selectedEquation,eval_equation,hq _ _ _,sub_self]

abbrev SelectedLocal (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) :=
  AmbientLocal q ⧸ selectedIdeal q hq eqn

instance selectedLocal_nontrivial (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) : Nontrivial (SelectedLocal q hq eqn) :=
  Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal (AmbientLocal q)).ne_top
      (selectedIdeal_le_maximal q hq eqn))

instance selectedLocal_isLocalRing (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) : IsLocalRing (SelectedLocal q hq eqn) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

def toSelected (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) :
    Poly48 (K:=K) →ₐ[K] SelectedLocal q hq eqn :=
  (Ideal.Quotient.mkₐ K (selectedIdeal q hq eqn)).comp
    (IsScalarTower.toAlgHom K (Poly48 (K:=K)) (AmbientLocal q))

theorem toSelected_equation_zero (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) (i : Fin n) :
    toSelected q hq eqn (selectedEquation (K:=K) (eqn i)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

private theorem selectedIdeal_le_ker (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) :
    selectedIdeal q hq eqn ≤ RingHom.ker (ambientToPoint q hq) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ambientToPoint q hq (algebraMap _ (AmbientLocal q)
    (selectedEquation (K:=K) (eqn i))) = 0
  rw [ambientToPoint_algebraMap,toPointLocalRing_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (show selectedEquation (K:=K) (eqn i) ∈
      brentIdeal K Vertex Term48 from Ideal.subset_span ⟨eqn i,rfl⟩),map_zero]

def selectedToPoint (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) :
    SelectedLocal q hq eqn →+* PointLocalRing q hq :=
  Ideal.Quotient.lift _ (ambientToPoint q hq)
    (fun _ h => selectedIdeal_le_ker q hq eqn h)

theorem selectedToPoint_surjective (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) : Function.Surjective (selectedToPoint q hq eqn) := by
  intro z
  obtain ⟨a,rfl⟩ := ambientToPoint_surjective q hq z
  exact ⟨Ideal.Quotient.mk _ a,rfl⟩

theorem selected_maximalIdeal (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48) :
    maximalIdeal (SelectedLocal q hq eqn) =
      (ambientMark q).map (toSelected q hq eqn) := by
  let φ := Ideal.Quotient.mk (selectedIdeal q hq eqn)
  have hsurj : Function.Surjective φ := Ideal.Quotient.mk_surjective
  letI : IsLocalHom φ := IsLocalHom.of_surjective φ hsurj
  have hmap : (maximalIdeal (AmbientLocal q)).map φ =
      maximalIdeal (SelectedLocal q hq eqn) := by
    rw [← maximalIdeal_comap φ,Ideal.map_comap_of_surjective φ hsurj]
  rw [← hmap,← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_map]
  rfl

/-- Bound the actual selected local quotient using the selected rows,
not the rank of all equations in the full quotient. -/
theorem selected_spanFinrank_le (q : Decomposition K Vertex Term48) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq48)
    (hli : LinearIndependent K (fun (i : Fin n) (x : Variable Vertex Term48) => q.jacobianColumn x
      (eqn i).1 (eqn i).2.1 (eqn i).2.2)) :
    (maximalIdeal (SelectedLocal q hq eqn)).spanFinrank ≤ 2304-n := by
  classical
  let A := SelectedLocal q hq eqn
  let φ := toSelected q hq eqn
  let M := ambientMark q
  let m := maximalIdeal A
  let y : Variable Vertex Term48 → A := fun x => φ (X x-C (q.coordinates x))
  have hmM : m = M.map φ := selected_maximalIdeal q hq eqn
  have hMs : M = Ideal.span (Set.range fun x => X x-C (q.coordinates x)) :=
    ker_eval_eq_span _
  have hmy : m = Ideal.span (Set.range y) := by
    rw [hmM,hMs,Ideal.map_span,← Set.range_comp]
    rfl
  have hT : ∀ x, q.translated.coordinates x ∈ M := by
    intro x
    rw [Decomposition.translated_coordinates,hMs]
    exact Ideal.subset_span ⟨x,rfl⟩
  have hu (s : Term48) (a : MatEntry) : q.translated.u s a ∈ M := hT (s,.u,a)
  have hv (s : Term48) (a : MatEntry) : q.translated.v s a ∈ M := hT (s,.v,a)
  have hw (s : Term48) (a : MatEntry) : q.translated.w s a ∈ M := hT (s,.w,a)
  have hsq : ∀ g ∈ M^2, φ g ∈ m^2 := by
    intro g hg
    rw [hmM,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hg
  have hmul : ∀ {a b : Poly48 (K:=K)}, a ∈ M → b ∈ M → a*b ∈ M^2 :=
    fun ha hb => by rw [pow_two]; exact Ideal.mul_mem_mul ha hb
  have hlin (i : Fin n) :
      φ ((q.map C).jacobianEntry q.translated (eqn i).1 (eqn i).2.1 (eqn i).2.2)
        ∈ m^2 := by
    let a := (eqn i).1
    let b := (eqn i).2.1
    let c := (eqn i).2.2
    have hQ : (q.map C).quadraticEntry q.translated a b c ∈ M^2 := by
      simp only [Decomposition.quadraticEntry]
      refine Ideal.sum_mem _ fun s _ => ?_
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_right _ _ (hmul (hu s a) (hv s b))
      · rw [mul_right_comm]
        exact Ideal.mul_mem_right _ _ (hmul (hu s a) (hw s c))
      · rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (hmul (hv s b) (hw s c))
    have hE : q.translated.entry a b c ∈ M^2 := by
      simp only [Decomposition.entry]
      exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_right _ _ (hmul (hu s a) (hv s b))
    have hz : φ (equation K Vertex Term48 a b c) = 0 :=
      toSelected_equation_zero q hq eqn i
    have h := congrArg φ (Decomposition.equation_eq_expansion hq a b c)
    rw [hz,map_add,map_add] at h
    have he : φ ((q.map C).jacobianEntry q.translated a b c) =
        -φ ((q.map C).quadraticEntry q.translated a b c)-φ (q.translated.entry a b c) := by
      linear_combination -h
    change φ ((q.map C).jacobianEntry q.translated a b c) ∈ m^2
    rw [he]
    exact Ideal.sub_mem _ (Ideal.neg_mem _ (hsq _ hQ)) (hsq _ hE)
  let r : Fin n → Variable Vertex Term48 → K := fun i x =>
    q.jacobianColumn x (eqn i).1 (eqn i).2.1 (eqn i).2.2
  have hrel (i : Fin n) : Fintype.linearCombination K y (r i) ∈ m^2 := by
    convert hlin i using 1
    rw [Fintype.linearCombination_apply,Decomposition.jacobianEntry_eq_sum,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Decomposition.translated_coordinates,Decomposition.jacobianColumn_map,map_mul,
      Algebra.smul_def,mul_comm,← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    rfl
  have h := spanFinrank_le_of_independent_relations y hmy r hli hrel
  rwa [variable_count_48] at h


end
end Brent.Paper2.PublicationSmoothness

namespace Brent.Paper2.PublicationSmoothness
open scoped BigOperators

noncomputable section

variable {B : Type} [CommRing B]

def correctionOf (v : Variable Vertex Term48 → B) :
    Decomposition B Vertex Term48 where
  u s a := v (s,.u,a)
  v s a := v (s,.v,a)
  w s a := v (s,.w,a)

@[simp] theorem correctionOf_coordinates (v : Variable Vertex Term48 → B)
    (x : Variable Vertex Term48) : (correctionOf v).coordinates x = v x := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

private theorem square_zero_mul (I : Ideal B) (hI : I^2 = ⊥)
    {a b : B} (ha : a ∈ I) (hb : b ∈ I) : a*b=0 := by
  have h : a*b ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha hb
  rw [hI] at h
  exact Ideal.mem_bot.mp h

/-- The actual cubic Taylor expansion has no higher terms when every
correction coordinate belongs to a square-zero ideal. -/
theorem entry_square_zero (d : Decomposition B Vertex Term48)
    (I : Ideal B) (hI : I^2 = ⊥)
    (v : Variable Vertex Term48 → B) (hv : ∀ x, v x ∈ I)
    (a b c : MatEntry) :
    (d.line (correctionOf v) 1).entry a b c =
      d.entry a b c + d.jacobianEntry (correctionOf v) a b c := by
  have hu (s : Term48) : (correctionOf v).u s a ∈ I := hv _
  have hv' (s : Term48) : (correctionOf v).v s b ∈ I := hv _
  have hw (s : Term48) : (correctionOf v).w s c ∈ I := hv _
  have hQ : d.quadraticEntry (correctionOf v) a b c = 0 := by
    unfold Decomposition.quadraticEntry
    apply Finset.sum_eq_zero
    intro s _
    have h1 := square_zero_mul I hI (hu s) (hv' s)
    have h2 := square_zero_mul I hI (hu s) (hw s)
    have h3 := square_zero_mul I hI (hv' s) (hw s)
    rw [h1,zero_mul,mul_right_comm ((correctionOf v).u s a) (d.v s b),
      h2,zero_mul,mul_assoc,h3,mul_zero]
    simp
  have hC : (correctionOf v).entry a b c = 0 := by
    unfold Decomposition.entry
    apply Finset.sum_eq_zero
    intro s _
    rw [square_zero_mul I hI (hu s) (hv' s),zero_mul]
  rw [Decomposition.entry_line,hQ,hC]
  ring

def selectedMinor {n : Nat} (d : Decomposition B Vertex Term48)
    (eqn : Fin n → Eq48) (col : Fin n → Variable Vertex Term48) :
    Matrix (Fin n) (Fin n) B :=
  Matrix.of fun i j => d.jacobianColumn (col j)
    (eqn i).1 (eqn i).2.1 (eqn i).2.2

def selectedResidual {n : Nat} (d : Decomposition B Vertex Term48)
    (eqn : Fin n → Eq48) (i : Fin n) : B :=
  d.entry (eqn i).1 (eqn i).2.1 (eqn i).2.2 -
    matrixMultiplicationEntry B (eqn i).1 (eqn i).2.1 (eqn i).2.2

/-- No injectivity assumption on the column selector is needed for this
linear identity. Repeated indices are summed, not overwritten. -/
theorem selected_correction_linear {n : Nat}
    (d : Decomposition B Vertex Term48) (eqn : Fin n → Eq48)
    (col : Fin n → Variable Vertex Term48) (w : Fin n → B) (i : Fin n) :
    d.jacobianEntry
      (correctionOf (fun x => ∑ j, if x = col j then w j else 0))
      (eqn i).1 (eqn i).2.1 (eqn i).2.2 =
    (selectedMinor d eqn col).mulVec w i := by
  classical
  rw [Decomposition.jacobianEntry_eq_sum]
  simp only [correctionOf_coordinates,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change (∑ j, w j * d.jacobianColumn (col j)
    (eqn i).1 (eqn i).2.1 (eqn i).2.2) = _
  simp only [selectedMinor,Matrix.mulVec,dotProduct,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- A unit actual Jacobian minor corrects arbitrary selected-equation
residuals in a square-zero ideal, preserving the lifted coordinates
modulo that ideal. No restriction on characteristic or ramification. -/
theorem square_zero_correct_selected {n : Nat}
    (d : Decomposition B Vertex Term48) (eqn : Fin n → Eq48)
    (col : Fin n → Variable Vertex Term48)
    (I : Ideal B) (hI : I^2 = ⊥)
    (hres : ∀ i, selectedResidual d eqn i ∈ I)
    (hdet : IsUnit (selectedMinor d eqn col).det) :
    ∃ e : Decomposition B Vertex Term48,
      (∀ x, e.coordinates x - d.coordinates x ∈ I) ∧
      ∀ i, selectedResidual e eqn i = 0 := by
  classical
  let M := selectedMinor d eqn col
  let w : Fin n → B := M⁻¹.mulVec (fun i => -selectedResidual d eqn i)
  have hw (j : Fin n) : w j ∈ I := by
    change (∑ i, M⁻¹ j i * (-selectedResidual d eqn i)) ∈ I
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.neg_mem _ (hres i))
  have hMw : M.mulVec w = fun i => -selectedResidual d eqn i := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hdet,Matrix.one_mulVec]
  let v : Variable Vertex Term48 → B :=
    fun x => ∑ j, if x = col j then w j else 0
  have hv (x : Variable Vertex Term48) : v x ∈ I := by
    apply Ideal.sum_mem
    intro j _
    split_ifs <;> first | exact hw j | exact Ideal.zero_mem _
  let e := d.line (correctionOf v) 1
  refine ⟨e,?_,?_⟩
  · intro x
    have he : e.coordinates x - d.coordinates x = v x := by
      rcases x with ⟨s,m,a⟩
      cases m <;> simp [e,Decomposition.line,Decomposition.coordinates,correctionOf]
    rw [he]
    exact hv x
  · intro i
    have hlin := selected_correction_linear d eqn col w i
    change d.jacobianEntry (correctionOf v) (eqn i).1 (eqn i).2.1
      (eqn i).2.2 = M.mulVec w i at hlin
    rw [hMw] at hlin
    change e.entry (eqn i).1 (eqn i).2.1 (eqn i).2.2 -
      matrixMultiplicationEntry B (eqn i).1 (eqn i).2.1 (eqn i).2.2 = 0
    rw [show e = d.line (correctionOf v) 1 from rfl,
      entry_square_zero d I hI v hv,hlin]
    unfold selectedResidual
    ring

end
end Brent.Paper2.PublicationSmoothness

namespace Brent.Paper2.PublicationSmoothness
open MvPolynomial
open scoped BigOperators
noncomputable section

section Evaluation
variable {R S : Type} [CommRing R] [CommRing S]

def genericFactors (R : Type) [CommRing R] :
    Decomposition (MvPolynomial (Variable Vertex Term48) R) Vertex Term48 :=
  correctionOf X

theorem map_correctionOf (h : R →+* S) (v : Variable Vertex Term48 → R) :
    (correctionOf v).map h = correctionOf (fun x => h (v x)) := by
  rfl

theorem correctionOf_self (d : Decomposition R Vertex Term48) :
    correctionOf d.coordinates = d := by
  cases d
  rfl

theorem selectedResidual_map {n : Nat} (h : R →+* S)
    (d : Decomposition R Vertex Term48) (eqn : Fin n → Eq48) (i : Fin n) :
    selectedResidual (d.map h) eqn i = h (selectedResidual d eqn i) := by
  simp [selectedResidual,Decomposition.entry,Decomposition.map,
    matrixMultiplicationEntry,apply_ite h,map_sum,map_mul]

theorem selectedMinor_map {n : Nat} (h : R →+* S)
    (d : Decomposition R Vertex Term48) (eqn : Fin n → Eq48)
    (col : Fin n → Variable Vertex Term48) :
    selectedMinor (d.map h) eqn col = (selectedMinor d eqn col).map h := by
  ext i j
  exact Decomposition.jacobianColumn_map h d (col j)
    (eqn i).1 (eqn i).2.1 (eqn i).2.2

theorem selectedMinor_det_map {n : Nat} (h : R →+* S)
    (d : Decomposition R Vertex Term48) (eqn : Fin n → Eq48)
    (col : Fin n → Variable Vertex Term48) :
    (selectedMinor (d.map h) eqn col).det = h (selectedMinor d eqn col).det := by
  rw [selectedMinor_map,← h.map_det]

theorem genericResidual {n : Nat} (eqn : Fin n → Eq48) (i : Fin n) :
    selectedResidual (genericFactors R) eqn i =
      equation R Vertex Term48 (eqn i).1 (eqn i).2.1 (eqn i).2.2 := by
  simp [genericFactors,correctionOf,selectedResidual,Decomposition.entry,equation,
    matrixMultiplicationEntry,apply_ite (C : R →+* MvPolynomial _ R)]

end Evaluation

section LocalLifting
variable {K : Type} [Field K]
variable (q : Decomposition K Vertex Term48) (hq : q.Solves)
variable {n : Nat} (eqn : Fin n → Eq48)
variable (col : Fin n → Variable Vertex Term48)

private def selectedDetPolynomial : Poly48 (K:=K) :=
  (selectedMinor (genericFactors K) eqn col).det

private theorem eval_selectedDet :
    eval q.coordinates (selectedDetPolynomial eqn col) = (selectedMinor q eqn col).det := by
  have h : (genericFactors K).map (eval q.coordinates) = q := by
    rw [genericFactors,map_correctionOf]
    simp only [eval_X]
    exact correctionOf_self q
  rw [selectedDetPolynomial,← selectedMinor_det_map,h]

private theorem selectedDet_unit (hdet : (selectedMinor q eqn col).det ≠ 0) :
    IsUnit (toSelected q hq eqn (selectedDetPolynomial eqn col)) := by
  have hs : selectedDetPolynomial eqn col ∈ (ambientMark q).primeCompl := by
    intro hm
    change eval q.coordinates (selectedDetPolynomial eqn col) = 0 at hm
    rw [eval_selectedDet] at hm
    exact hdet hm
  exact (IsLocalization.map_units (AmbientLocal q)
    (⟨selectedDetPolynomial eqn col,hs⟩ : (ambientMark q).primeCompl)).map
      (Ideal.Quotient.mk (selectedIdeal q hq eqn))

private theorem selected_denominator_unit (s : (ambientMark q).primeCompl) :
    IsUnit (toSelected q hq eqn (s : Poly48 (K:=K))) :=
  (IsLocalization.map_units (AmbientLocal q) s).map
    (Ideal.Quotient.mk (selectedIdeal q hq eqn))

/-- The full infinitesimal lifting property of the selected local quotient.
A lift of the polynomial coordinates is corrected in the square-zero ideal;
the corrected values preserve every denominator inverted at the mark. -/
theorem selected_formallySmooth
    (hdet : (selectedMinor q eqn col).det ≠ 0) :
    Algebra.FormallySmooth K (SelectedLocal q hq eqn) := by
  classical
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI F
  let Q := Ideal.Quotient.mkₐ K I
  let Fpoly := F.comp (toSelected q hq eqn)
  obtain ⟨G,hG⟩ := Algebra.FormallySmooth.comp_surjective K
    (Poly48 (K:=K)) I hI Fpoly
  have hG' (a : Poly48 (K:=K)) : Q (G a) = Fpoly a :=
    AlgHom.congr_fun hG a
  let d := (genericFactors K).map G.toRingHom
  have hnil : IsNilpotent I := ⟨2,by simpa using hI⟩
  have hres (i : Fin n) : selectedResidual d eqn i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q (selectedResidual d eqn i) = 0
    rw [show selectedResidual d eqn i = G (selectedResidual (genericFactors K) eqn i)
      from selectedResidual_map G.toRingHom _ _ _,
      hG',genericResidual]
    change F (toSelected q hq eqn (selectedEquation (K:=K) (eqn i))) = 0
    rw [toSelected_equation_zero,map_zero]
  have hdetG : IsUnit (selectedMinor d eqn col).det := by
    apply hnil.isUnit_quotient_mk_iff.mp
    change IsUnit (Q (selectedMinor d eqn col).det)
    rw [show (selectedMinor d eqn col).det = G (selectedDetPolynomial eqn col)
      from selectedMinor_det_map G.toRingHom _ _ _,hG']
    exact (selectedDet_unit q hq eqn col hdet).map F
  obtain ⟨e,he,hsol⟩ := square_zero_correct_selected d eqn col I hI hres hdetG
  let E : Poly48 (K:=K) →ₐ[K] B := aeval e.coordinates
  have hE : Q.comp E = Fpoly := by
    apply MvPolynomial.algHom_ext
    intro x
    change Q (E (X x)) = Fpoly (X x)
    rw [show E (X x) = e.coordinates x from aeval_X _ _,← hG']
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hd : d.coordinates x = G (X x) := by
      rcases x with ⟨s,m,a⟩
      cases m <;> rfl
    rw [← hd]
    exact he x
  have hE' (a : Poly48 (K:=K)) : Q (E a) = Fpoly a :=
    AlgHom.congr_fun hE a
  have hEs (s : (ambientMark q).primeCompl) : IsUnit (E s) := by
    apply hnil.isUnit_quotient_mk_iff.mp
    change IsUnit (Q (E s))
    rw [hE']
    exact (selected_denominator_unit q hq eqn s).map F
  let Eloc : AmbientLocal q →+* B :=
    IsLocalization.lift (M := (ambientMark q).primeCompl)
      (g := E.toRingHom) hEs
  have hEloc (a : Poly48 (K:=K)) :
      Eloc (algebraMap _ (AmbientLocal q) a) = E a :=
    IsLocalization.lift_eq hEs a
  let ElocA : AmbientLocal q →ₐ[K] B :=
    { Eloc with commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply K (Poly48 (K:=K)) (AmbientLocal q),
          hEloc, E.commutes] }
  have hker : selectedIdeal q hq eqn ≤ RingHom.ker Eloc := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Eloc (algebraMap _ (AmbientLocal q) (selectedEquation (K:=K) (eqn i))) = 0
    rw [hEloc]
    have htable : (genericFactors K).map E.toRingHom = e := by
      rw [genericFactors,map_correctionOf]
      change correctionOf (fun x => E (X x)) = e
      simp only [show ∀ x, E (X x) = e.coordinates x from fun x => aeval_X _ _]
      exact correctionOf_self e
    have hh := selectedResidual_map E.toRingHom (genericFactors K) eqn i
    rw [htable,genericResidual,hsol i] at hh
    exact hh.symm
  let L : SelectedLocal q hq eqn →ₐ[K] B :=
    Ideal.Quotient.liftₐ _ ElocA (fun a ha => hker ha)
  refine ⟨L,?_⟩
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Q (Eloc a) = F (Ideal.Quotient.mk _ a)
  have hloc : Q.toRingHom.comp Eloc =
      F.toRingHom.comp (Ideal.Quotient.mk (selectedIdeal q hq eqn)) := by
    apply IsLocalization.ringHom_ext (ambientMark q).primeCompl
    apply RingHom.ext
    intro b
    change Q (Eloc (algebraMap _ (AmbientLocal q) b)) =
      F (Ideal.Quotient.mk _ (algebraMap _ (AmbientLocal q) b))
    rw [hEloc,hE']
    rfl
  exact RingHom.congr_fun hloc a

/-- The canonical quotient comparison is an algebra map, not just an
abstract ring isomorphism. -/
def selectedToPointAlg : SelectedLocal q hq eqn →ₐ[K] PointLocalRing q hq :=
  { selectedToPoint q hq eqn with
    commutes' := fun c => by
      change ambientToPoint q hq (algebraMap K (AmbientLocal q) c) =
        algebraMap K (PointLocalRing q hq) c
      rw [IsScalarTower.algebraMap_apply K (Poly48 (K:=K)) (AmbientLocal q),
        ambientToPoint_algebraMap,(toPointLocalRing q hq).commutes] }

theorem selectedToPointAlg_apply (a : SelectedLocal q hq eqn) :
    selectedToPointAlg q hq eqn a = selectedToPoint q hq eqn a := rfl

end LocalLifting


open Brent.Formal Brent.Paper2.Formal IsLocalRing
open MvPowerSeries (constantCoeff)

/-- The same full-jet comparison applies to the actual 48-term ring. -/
theorem surjection_injective_of_full_jet
    {A B k σ : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Field k] [Fintype σ] [DecidableEq σ]
    (r : A →+* B) (hr : Function.Surjective r)
    (g : B →+* MvPowerSeries σ k)
    (hres : ∀ b : B, MvPowerSeries.constantCoeff (g b) = 0 ↔ b ∈ maximalIdeal B)
    (z : σ → B) (hz : IdLinear (fun i => g (z i)))
    (hdim : Module.finrank (ResidueField A) (CotangentSpace A) ≤ Fintype.card σ) :
    Function.Injective r := by
  letI : IsLocalHom r := IsLocalHom.of_surjective r hr
  let f := g.comp r
  have hres' (a : A) : MvPowerSeries.constantCoeff (f a) = 0 ↔ a ∈ maximalIdeal A := by
    change MvPowerSeries.constantCoeff (g (r a)) = 0 ↔ _
    rw [hres]
    change a ∈ (maximalIdeal B).comap r ↔ _
    rw [maximalIdeal_comap]
  choose y hy using fun i => hr (z i)
  have hjet : IdLinear (fun i => f (y i)) := by
    have he : (fun i => f (y i)) = (fun i => g (z i)) := by
      funext i
      change g (r (y i)) = g (z i)
      rw [hy i]
    rwa [he]
  have hinj := Brent.BinaryScheme.ParameterRigidity.injective_of_full_jet f hres' y hjet hdim
  intro a b hab
  apply hinj
  change g (r a) = g (r b)
  rw [hab]


/-- Independence of the selected rows follows by restricting them
to the columns of the actual invertible minor. -/
theorem selected_rows_independent {K : Type} [Field K]
    (q : Decomposition K Vertex Term48)
    (eqn : Fin 2153 → E48) (col : Fin 2153 → V48)
    (hu : IsUnit (minorAt q col eqn).det) :
    LinearIndependent K (fun (i : Fin 2153) (x : V48) =>
      q.jacobianColumn x (eqn i).1 (eqn i).2.1 (eqn i).2.2) := by
  classical
  have hrow : LinearIndependent K (minorAt q col eqn).row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  apply Fintype.linearIndependent_iff.mp hrow w _ i
  funext j
  have h := congrFun hw (col j)
  simpa [minorAt, Matrix.row, Matrix.submatrix, Pi.smul_apply] using h

/-- The source chart supplies actual translated-coordinate lifts of all
151 free parameters. Therefore the selected local equations give the
full local ring, not merely a quotient with the same tangent rank. -/
theorem baseChange_formallySmooth {K : Type} [Field K]
    (rho : Integral.R0 →+* K) :
    Algebra.FormallySmooth K
      (PointLocalRing (Integral.dpsR0.map rho)
        (Decomposition.solves_map rho Integral.dpsR0_solves)) := by
  classical
  let q := Integral.dpsR0.map rho
  let hq : q.Solves := Decomposition.solves_map rho Integral.dpsR0_solves
  obtain ⟨col,eqn,hcol,_,hu⟩ := Integral.exists_unit_minor
  have huK : IsUnit (minorAt q col eqn).det :=
    IntegralConsequences.minor_unit_map rho Integral.dpsR0 col eqn hu
  let f0 := IntegralPrimeModels.toRat IntegralPrimeModels.P3
  have hd : (Fintype.card (Free col) : WithBot ℕ∞) ≤
      ringKrullDim (AhatAt (Integral.dpsR0.map f0)) := by
    rw [Integral.card_free col hcol,show Integral.dpsR0.map f0 = dps48 Rat
      from IntegralPrimeModels.original_mark_rat]
    exact IntegralConsequences.actual_rational_formal_lower
  obtain ⟨b,hb,hab,hba,hz⟩ := IntegralConsequences.residuals_vanish f0
    (IntegralPrimeModels.toRat_injective IntegralPrimeModels.P3)
    Integral.dpsR0 Integral.dpsR0_solves col hcol eqn hu hd
  obtain ⟨hba',_⟩ := inverse_tuple_baseChange rho
    (newCoord Integral.dpsR0 col hcol eqn) b
    (constantCoeff_newCoord Integral.dpsR0 Integral.dpsR0_solves col hcol eqn)
    hb hba hab
  rw [show (fun i => MvPowerSeries.map rho (newCoord Integral.dpsR0 col hcol eqn i)) =
    newCoord q col hcol eqn from funext
      (IntegralConsequences.newCoord_map rho Integral.dpsR0 col hcol eqn)] at hba'
  have hz' (j : E48) : IntegralConsequences.residual q col
      (fun x => MvPowerSeries.map rho (b x)) j = 0 := by
    rw [← IntegralConsequences.residual_map rho Integral.dpsR0 col b hb, hz j, map_zero]
  let e := IntegralConsequences.equiv_of_residual_zero q hq col hcol eqn huK
    (fun x => MvPowerSeries.map rho (b x))
    (IntegralConsequences.centered_map rho b hb) hba' hz'
  letI : Nontrivial (AhatAt q) := FieldModelGeometry.quotient_nontrivial q hq
  letI : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  let g := e.toRingHom.comp (FieldModelGeometry.pull q hq)
  letI : IsLocalHom g := RingHom.isLocalHom_comp _ _
  have hres (a : PointLocalRing q hq) :
      MvPowerSeries.constantCoeff (g a) = 0 ↔ a ∈ maximalIdeal (PointLocalRing q hq) := by
    rw [mem_maximalIdeal, ← isUnit_map_iff g a,
      MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp
  let y : Free col → PointLocalRing q hq := fun i =>
    GermFamily.coord q hq (freeEmb col i)
  have hy (i : Free col) : g (y i) = MvPowerSeries.X i := by
    change e (FieldModelGeometry.pull q hq
      (GermFamily.coord q hq (freeEmb col i))) = _
    rw [FieldModelGeometry.pull_centered]
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change _ = IntegralConsequences.freeLift q hq col hcol eqn (MvPowerSeries.X i)
    simp only [IntegralConsequences.freeLift,AlgHom.comp_apply,
      MvPowerSeries.rename_X,MvPowerSeries.substAlgHom_X,newCoord_free]
  have hjet : IdLinear (fun i => g (y i)) := by
    intro i
    rw [hy,sub_self]
    exact LowZero.zero 2
  let r := selectedToPoint q hq eqn
  have hs := selectedToPoint_surjective q hq eqn
  have hbound := selected_spanFinrank_le q hq eqn
    (selected_rows_independent q eqn col huK)
  have hdim : Module.finrank (ResidueField (SelectedLocal q hq eqn))
      (CotangentSpace (SelectedLocal q hq eqn)) ≤ Fintype.card (Free col) := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      Integral.card_free col hcol]
    exact hbound
  have hi := surjection_injective_of_full_jet r hs g hres y hjet hdim
  have hdet : (selectedMinor q eqn col).det ≠ 0 := huK.ne_zero
  letI := selected_formallySmooth q hq eqn col hdet
  exact Algebra.FormallySmooth.of_equiv
    (AlgEquiv.ofBijective (selectedToPointAlg q hq eqn) ⟨hi,hs⟩)

theorem baseChange_smoothAt {K : Type} [Field K] (rho : Integral.R0 →+* K) :
    Algebra.IsSmoothAt K
      (pointIdeal (Integral.dpsR0.map rho)
        (Decomposition.solves_map rho Integral.dpsR0_solves)) :=
  baseChange_formallySmooth rho

theorem rational_smoothAt :
    Algebra.IsSmoothAt Rat (pointIdeal (dps48 Rat) dps48_rat_solves) := by
  simpa only [IntegralPrimeModels.original_mark_rat] using
    baseChange_smoothAt (IntegralPrimeModels.toRat IntegralPrimeModels.P3)

theorem special_smoothAt :
    Algebra.IsSmoothAt (ZMod 3) (pointIdeal FieldModelGeometry.special
      FieldModelGeometry.special_solves) := by
  simpa only [Integral.dpsR0_mod3] using baseChange_smoothAt Integral.rho3


/-- Smoothness at the base-changed rational mark over every extension,
including the algebraic closure. The mark is transported componentwise. -/
theorem rational_extension_smoothAt {K : Type} [Field K] [Algebra Rat K] :
    Algebra.IsSmoothAt K
      (pointIdeal ((dps48 Rat).map (algebraMap Rat K))
        (Decomposition.solves_map (algebraMap Rat K) dps48_rat_solves)) := by
  let f := IntegralPrimeModels.toRat IntegralPrimeModels.P3
  let rho := (algebraMap Rat K).comp f
  have hm : Integral.dpsR0.map rho = (dps48 Rat).map (algebraMap Rat K) := by
    rw [← IntegralPrimeModels.original_mark_rat]
    apply Decomposition.eq_of_components <;> rfl
  simpa only [hm] using baseChange_smoothAt rho

theorem rational_algebraicClosure_smoothAt :
    Algebra.IsSmoothAt (AlgebraicClosure Rat)
      (pointIdeal ((dps48 Rat).map (algebraMap Rat (AlgebraicClosure Rat)))
        (Decomposition.solves_map (algebraMap Rat (AlgebraicClosure Rat))
          dps48_rat_solves)) :=
  rational_extension_smoothAt

theorem special_extension_smoothAt {K : Type} [Field K] [Algebra (ZMod 3) K] :
    Algebra.IsSmoothAt K
      (pointIdeal (FieldModelGeometry.special.map (algebraMap (ZMod 3) K))
        (Decomposition.solves_map (algebraMap (ZMod 3) K)
          FieldModelGeometry.special_solves)) := by
  let rho := (algebraMap (ZMod 3) K).comp Integral.rho3
  have hm : Integral.dpsR0.map rho =
      FieldModelGeometry.special.map (algebraMap (ZMod 3) K) := by
    rw [← Integral.dpsR0_mod3]
    apply Decomposition.eq_of_components <;> rfl
  simpa only [hm] using baseChange_smoothAt rho

theorem special_algebraicClosure_smoothAt :
    Algebra.IsSmoothAt (AlgebraicClosure (ZMod 3))
      (pointIdeal (FieldModelGeometry.special.map
          (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))))
        (Decomposition.solves_map
          (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))
          FieldModelGeometry.special_solves)) :=
  special_extension_smoothAt

end
end Brent.Paper2.PublicationSmoothness
