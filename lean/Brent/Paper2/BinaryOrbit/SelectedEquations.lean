import Brent.Paper2.BinaryOrbit.IndependentRelations
import Brent.Paper2.BinaryOrbit.LocalGeometry
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic.LinearCombination

/-! The selected subsystem is formed in the ACTUAL ambient polynomial
localization, before taking its quotient. The comparison to the ordered
Brent local ring is surjective. Full first-jet rigidity upgrades the
embedding-dimension bound to an isomorphism. -/
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme IsLocalRing MvPolynomial
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K]

abbrev Poly47 := MvPolynomial (Variable Vertex Term47) K
abbrev Eq47 := EquationIndex Vertex

def ambientMark (q : Decomposition K Vertex Term47) : Ideal (Poly47 (K:=K)) :=
  RingHom.ker (eval q.coordinates)

instance ambientMark_prime (q : Decomposition K Vertex Term47) :
    (ambientMark q).IsPrime := RingHom.ker_isPrime _

abbrev AmbientLocal (q : Decomposition K Vertex Term47) :=
  Localization.AtPrime (ambientMark q)

private theorem ambient_units (q : Decomposition K Vertex Term47) (hq : q.Solves)
    (s : (ambientMark q).primeCompl) :
    IsUnit (toPointLocalRing q hq (s : Poly47 (K:=K))) := by
  rw [toPointLocalRing_apply]
  exact IsLocalization.map_units (PointLocalRing q hq)
    (⟨Ideal.Quotient.mk _ (s : Poly47 (K:=K)),s.property⟩ :
      (pointIdeal q hq).primeCompl)

def ambientToPoint (q : Decomposition K Vertex Term47) (hq : q.Solves) :
    AmbientLocal q →+* PointLocalRing q hq :=
  IsLocalization.lift (M := (ambientMark q).primeCompl)
    (g := (toPointLocalRing q hq).toRingHom) (ambient_units q hq)

theorem ambientToPoint_algebraMap (q : Decomposition K Vertex Term47) (hq : q.Solves)
    (g : Poly47 (K:=K)) :
    ambientToPoint q hq (algebraMap _ (AmbientLocal q) g) = toPointLocalRing q hq g :=
  IsLocalization.lift_eq _ _

theorem ambientToPoint_surjective (q : Decomposition K Vertex Term47) (hq : q.Solves) :
    Function.Surjective (ambientToPoint q hq) := by
  intro z
  obtain ⟨b,t,rfl⟩ := IsLocalization.exists_mk'_eq (pointIdeal q hq).primeCompl z
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (t : CoordinateRing K Vertex Term47)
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

def selectedEquation (e : Eq47) : Poly47 (K:=K) :=
  equation K Vertex Term47 e.1 e.2.1 e.2.2

def selectedIdeal (q : Decomposition K Vertex Term47) (_hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) : Ideal (AmbientLocal q) :=
  Ideal.span (Set.range fun i =>
    algebraMap _ (AmbientLocal q) (selectedEquation (K:=K) (eqn i)))

theorem selectedIdeal_le_maximal (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) :
    selectedIdeal q hq eqn ≤ maximalIdeal (AmbientLocal q) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  apply Ideal.mem_map_of_mem
  change eval q.coordinates (selectedEquation (K:=K) (eqn i)) = 0
  rw [selectedEquation,eval_equation,hq _ _ _,sub_self]

abbrev SelectedLocal (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) :=
  AmbientLocal q ⧸ selectedIdeal q hq eqn

instance selectedLocal_nontrivial (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) : Nontrivial (SelectedLocal q hq eqn) :=
  Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal (AmbientLocal q)).ne_top
      (selectedIdeal_le_maximal q hq eqn))

instance selectedLocal_isLocalRing (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) : IsLocalRing (SelectedLocal q hq eqn) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

def toSelected (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) :
    Poly47 (K:=K) →ₐ[K] SelectedLocal q hq eqn :=
  (Ideal.Quotient.mkₐ K (selectedIdeal q hq eqn)).comp
    (IsScalarTower.toAlgHom K (Poly47 (K:=K)) (AmbientLocal q))

theorem toSelected_equation_zero (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) (i : Fin n) :
    toSelected q hq eqn (selectedEquation (K:=K) (eqn i)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

private theorem selectedIdeal_le_ker (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) :
    selectedIdeal q hq eqn ≤ RingHom.ker (ambientToPoint q hq) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ambientToPoint q hq (algebraMap _ (AmbientLocal q)
    (selectedEquation (K:=K) (eqn i))) = 0
  rw [ambientToPoint_algebraMap,toPointLocalRing_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (show selectedEquation (K:=K) (eqn i) ∈
      brentIdeal K Vertex Term47 from Ideal.subset_span ⟨eqn i,rfl⟩),map_zero]

def selectedToPoint (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) :
    SelectedLocal q hq eqn →+* PointLocalRing q hq :=
  Ideal.Quotient.lift _ (ambientToPoint q hq)
    (fun _ h => selectedIdeal_le_ker q hq eqn h)

theorem selectedToPoint_surjective (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) : Function.Surjective (selectedToPoint q hq eqn) := by
  intro z
  obtain ⟨a,rfl⟩ := ambientToPoint_surjective q hq z
  exact ⟨Ideal.Quotient.mk _ a,rfl⟩

theorem selected_maximalIdeal (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47) :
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
theorem selected_spanFinrank_le (q : Decomposition K Vertex Term47) (hq : q.Solves)
    {n : Nat} (eqn : Fin n → Eq47)
    (hli : LinearIndependent K (fun (i : Fin n) (x : Variable Vertex Term47) => q.jacobianColumn x
      (eqn i).1 (eqn i).2.1 (eqn i).2.2)) :
    (maximalIdeal (SelectedLocal q hq eqn)).spanFinrank ≤ 2256-n := by
  classical
  let A := SelectedLocal q hq eqn
  let φ := toSelected q hq eqn
  let M := ambientMark q
  let m := maximalIdeal A
  let y : Variable Vertex Term47 → A := fun x => φ (X x-C (q.coordinates x))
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
  have hu (s : Term47) (a : MatEntry) : q.translated.u s a ∈ M := hT (s,.u,a)
  have hv (s : Term47) (a : MatEntry) : q.translated.v s a ∈ M := hT (s,.v,a)
  have hw (s : Term47) (a : MatEntry) : q.translated.w s a ∈ M := hT (s,.w,a)
  have hsq : ∀ g ∈ M^2, φ g ∈ m^2 := by
    intro g hg
    rw [hmM,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hg
  have hmul : ∀ {a b : Poly47 (K:=K)}, a ∈ M → b ∈ M → a*b ∈ M^2 :=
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
    have hz : φ (equation K Vertex Term47 a b c) = 0 :=
      toSelected_equation_zero q hq eqn i
    have h := congrArg φ (Decomposition.equation_eq_expansion hq a b c)
    rw [hz,map_add,map_add] at h
    have he : φ ((q.map C).jacobianEntry q.translated a b c) =
        -φ ((q.map C).quadraticEntry q.translated a b c)-φ (q.translated.entry a b c) := by
      linear_combination -h
    change φ ((q.map C).jacobianEntry q.translated a b c) ∈ m^2
    rw [he]
    exact Ideal.sub_mem _ (Ideal.neg_mem _ (hsq _ hQ)) (hsq _ hE)
  let r : Fin n → Variable Vertex Term47 → K := fun i x =>
    q.jacobianColumn x (eqn i).1 (eqn i).2.1 (eqn i).2.2
  have hrel (i : Fin n) : Fintype.linearCombination K y (r i) ∈ m^2 := by
    convert hlin i using 1
    rw [Fintype.linearCombination_apply,Decomposition.jacobianEntry_eq_sum,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Decomposition.translated_coordinates,Decomposition.jacobianColumn_map,map_mul,
      Algebra.smul_def,mul_comm,← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    rfl
  have h := spanFinrank_le_of_independent_relations y hmy r hli hrel
  rwa [variable_count_47] at h

/-- Select 2117 genuinely independent equations, find a nonzero square
Jacobian minor, and identify their actual localized quotient with the
full marked Brent ring. This is the local equation-system conclusion
needed before invoking the smoothness criterion. -/
theorem binary_selected_local_equations (f : ZMod 2 →+* K) (p : BinaryPoint) :
    ∃ eqn : Fin 2117 → Eq47, ∃ col : Fin 2117 → Variable Vertex Term47,
      (Matrix.of (fun i j => (binaryOver f p).jacobianColumn (col j)
        (eqn i).1 (eqn i).2.1 (eqn i).2.2)).det ≠ 0 ∧
      Function.Bijective (selectedToPoint (binaryOver f p) (binaryOver_solves f p) eqn) := by
  classical
  let q := binaryOver f p
  let hq := binaryOver_solves f p
  let J : Matrix Eq47 (Variable Vertex Term47) K := fun e x =>
    q.jacobianColumn x e.1 e.2.1 e.2.2
  have hJ : J.rank = 2117 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact binaryOver_jacobian_rank f p
  obtain ⟨eqn,hli⟩ := Census.Minors.exists_independent_subfamily J.row
    (n := 2117) (by rw [← Matrix.rank_eq_finrank_span_row,hJ])
  let N : Matrix (Fin 2117) (Variable Vertex Term47) K := J.submatrix eqn id
  have hN : LinearIndependent K N.row := hli
  have hNrank : N.rank = 2117 := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hN,Fintype.card_fin]
  obtain ⟨col,hcol⟩ := Census.Minors.exists_independent_subfamily N.col
    (n := 2117) (by rw [← Matrix.rank_eq_finrank_span_cols,hNrank])
  have hS : LinearIndependent K (N.submatrix id col).col := hcol
  have hu := Matrix.linearIndependent_cols_iff_isUnit.mp hS
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  let r := selectedToPoint q hq eqn
  have hsurj : Function.Surjective r := selectedToPoint_surjective q hq eqn
  have hbound := selected_spanFinrank_le q hq eqn hli
  have hdim : Module.finrank (ResidueField (SelectedLocal q hq eqn))
      (CotangentSpace (SelectedLocal q hq eqn)) ≤ 139 := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact hbound
  have hinj : Function.Injective r := binary_subsystem_injective f p r hsurj hdim
  refine ⟨eqn,col,?_,hinj,hsurj⟩
  exact hdet

end
end Brent.Paper2.BinaryOrbit
