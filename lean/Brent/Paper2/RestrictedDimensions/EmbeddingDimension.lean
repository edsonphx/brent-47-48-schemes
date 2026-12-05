import Brent.Paper2.RestrictedDimensions.RestrictedScheme
import Brent.EmbeddingDimension

/-! Item 7: Nakayama and the height theorem for the original restricted
coordinate quotient, with its arbitrary marked partial tensor. Adapted from
Brent.EmbeddingDimension; no assumption that twelve summands solve the full
matrix multiplication problem. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.Early.RationalFamilies MvPolynomial
open scoped BigOperators
noncomputable section

variable {k : Type*} [Field k]

/-- Taylor expansion of an actual Brent equation at a solution. -/
theorem restrictedEquation_eq_expansion (p : Decomposition k (Fin 4) (Fin 12))
    (a b c : Entry) :
    restrictedEquation p a b c = (p.map C).jacobianEntry p.translated a b c +
      (p.map C).quadraticEntry p.translated a b c + p.translated.entry a b c := by
  have h := Decomposition.entry_line (p.map C) p.translated 1 a b c
  have hgen : ((p.map C).line p.translated 1).entry a b c =
      ∑ s, X (s, Mode.u, a) * X (s, Mode.v, b) * X (s, Mode.w, c) := by
    simp [Decomposition.entry, Decomposition.line, Decomposition.map, Decomposition.translated]
  rw [hgen, Decomposition.entry_map] at h
  rw [restrictedEquation, h]
  ring


/-- The structure map from the polynomial ring to the local ring. -/
noncomputable def toRestrictedLocalRing (p : Decomposition k (Fin 4) (Fin 12)) :
    MvPolynomial (RestrictedVariable) k →ₐ[k] RestrictedLocalRing p :=
  (IsScalarTower.toAlgHom k (RestrictedRing p) (RestrictedLocalRing p)).comp
    (Ideal.Quotient.mkₐ k (restrictedIdeal p))

theorem maximalIdeal_restrictedLocalRing (p : Decomposition k (Fin 4) (Fin 12)) :
    IsLocalRing.maximalIdeal (RestrictedLocalRing p) =
      (RingHom.ker (eval p.coordinates)).map (toRestrictedLocalRing p) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  have hP : restrictedMarkIdeal p =
      (RingHom.ker (eval p.coordinates)).map (Ideal.Quotient.mk (restrictedIdeal p)) := by
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (restrictedMarkIdeal p),
      restrictedMarkIdeal, RingHom.comap_ker] <;> rfl
  conv_lhs => arg 2; rw [hP]
  rw [Ideal.map_map]
  rfl

theorem toRestrictedLocalRing_apply (p : Decomposition k (Fin 4) (Fin 12))
    (g : MvPolynomial (RestrictedVariable) k) :
    toRestrictedLocalRing p g =
      algebraMap (RestrictedRing p) (RestrictedLocalRing p) (Ideal.Quotient.mk _ g) :=
  rfl


private theorem maximalIdeal_spanFinrank_le_of_span_sup_sq
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {n : ℕ} (f : Fin n → A) (hf : ∀ i, f i ∈ IsLocalRing.maximalIdeal A)
    (hgen : IsLocalRing.maximalIdeal A ≤
      Ideal.span (Set.range f) ⊔ (IsLocalRing.maximalIdeal A) ^ 2) :
    (IsLocalRing.maximalIdeal A).spanFinrank ≤ (n : ℕ∞) := by
  let m := IsLocalRing.maximalIdeal A
  let I : Ideal A := Ideal.span (Set.range f)
  have hI : I ≤ m := Ideal.span_le.mpr (Set.range_subset_iff.mpr hf)
  have hfirst : m ^ 1 ≤ I ⊔ m ^ (1 + 1) := by
    simpa only [pow_one] using hgen
  have hpow : m ^ 1 ≤ I := maximalIdeal_pow_le_of_le_sup_pow_succ (A := A) I 1 hfirst
  have hm : m ≤ I := by simpa only [pow_one] using hpow
  have hcard : (Set.range f).encard ≤ (n : ℕ∞) := by
    rw [← Set.image_univ]
    simpa using Set.encard_image_le f Set.univ
  change (m.spanFinrank : ℕ∞) ≤ (n : ℕ∞)
  rw [le_antisymm hm hI]
  exact (Submodule.spanFinrank_span_le_encard (Set.range f)).trans hcard

set_option maxHeartbeats 1000000 in
/-- The Jacobian bounds the number of generators of the maximal ideal
at the marked Brent solution. -/
theorem restrictedMaximalIdeal_spanFinrank_le (p : Decomposition k (Fin 4) (Fin 12)) :
    (IsLocalRing.maximalIdeal (RestrictedLocalRing p)).spanFinrank ≤
      ((Fintype.card (RestrictedVariable) -
        Module.finrank k (Submodule.span k (Set.range fun x : RestrictedVariable =>
          fun e : EquationIndex (Fin 4) => p.jacobianColumn x e.1 e.2.1 e.2.2)) : ℕ) : ℕ∞) := by
  classical
  set A := RestrictedLocalRing p
  set φ := toRestrictedLocalRing p
  set M := RingHom.ker (eval p.coordinates)
  set m := IsLocalRing.maximalIdeal A
  let y : RestrictedVariable → A := fun x => φ (X x - C (p.coordinates x))
  have hmM : m = M.map φ := maximalIdeal_restrictedLocalRing p
  have hMs : M = Ideal.span (Set.range fun x => X x - C (p.coordinates x)) :=
    ker_eval_eq_span _
  have hmy : m = Ideal.span (Set.range y) := by
    rw [hmM, hMs, Ideal.map_span, ← Set.range_comp]
    rfl
  -- Translated coordinates lie in the ideal of the point.
  have hT : ∀ x, p.translated.coordinates x ∈ M := by
    intro x
    rw [Decomposition.translated_coordinates, hMs]
    exact Ideal.subset_span ⟨x, rfl⟩
  have hTu : ∀ s a, p.translated.u s a ∈ M := fun s a => hT (s, .u, a)
  have hTv : ∀ s a, p.translated.v s a ∈ M := fun s a => hT (s, .v, a)
  have hTw : ∀ s a, p.translated.w s a ∈ M := fun s a => hT (s, .w, a)
  have hsq : ∀ g ∈ M ^ 2, φ g ∈ m ^ 2 := by
    intro g hg
    rw [hmM, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hg
  have hmul : ∀ {f g : MvPolynomial (RestrictedVariable) k}, f ∈ M → g ∈ M → f * g ∈ M ^ 2 :=
    fun hf hg => by rw [pow_two]; exact Ideal.mul_mem_mul hf hg
  -- The linearized equations vanish modulo the square of the maximal ideal.
  have hlin : ∀ e : EquationIndex (Fin 4),
      φ ((p.map C).jacobianEntry p.translated e.1 e.2.1 e.2.2) ∈ m ^ 2 := by
    rintro ⟨a, b, c⟩
    have hmem : restrictedEquation p a b c ∈ restrictedIdeal p := Ideal.subset_span ⟨(a, b, c), rfl⟩
    have hQ : (p.map C).quadraticEntry p.translated a b c ∈ M ^ 2 := by
      simp only [Decomposition.quadraticEntry]
      refine Ideal.sum_mem _ fun s _ => ?_
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_right _ _ (hmul (hTu s a) (hTv s b))
      · rw [mul_right_comm]; exact Ideal.mul_mem_right _ _ (hmul (hTu s a) (hTw s c))
      · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hmul (hTv s b) (hTw s c))
    have hE : p.translated.entry a b c ∈ M ^ 2 := by
      simp only [Decomposition.entry]
      exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_right _ _ (hmul (hTu s a) (hTv s b))
    have hJ : (p.map C).jacobianEntry p.translated a b c ∈ restrictedIdeal p ⊔ M ^ 2 := by
      have h : (p.map C).jacobianEntry p.translated a b c = restrictedEquation p a b c -
          (p.map C).quadraticEntry p.translated a b c - p.translated.entry a b c := by
        rw [restrictedEquation_eq_expansion p]; ring
      rw [h]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mem_sup_left hmem) (Ideal.mem_sup_right hQ))
        (Ideal.mem_sup_right hE)
    have hcomap : restrictedIdeal p ⊔ M ^ 2 ≤ (m ^ 2).comap φ := by
      refine sup_le (Ideal.span_le.mpr ?_) fun g hg => hsq g hg
      rintro _ ⟨⟨a', b', c'⟩, rfl⟩
      have hmem' : restrictedEquation p a' b' c' ∈ restrictedIdeal p :=
        Ideal.subset_span ⟨(a', b', c'), rfl⟩
      change φ (restrictedEquation p a' b' c') ∈ m ^ 2
      rw [toRestrictedLocalRing_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem', map_zero]
      exact Ideal.zero_mem _
    exact hcomap hJ
  -- Linear combinations of the translated coordinates.
  let Ψ : (RestrictedVariable → k) →ₗ[k] A := Fintype.linearCombination k y
  have hΨ : ∀ c, Ψ c ∈ m := by
    intro c
    rw [hmy, Fintype.linearCombination_apply]
    exact Ideal.sum_mem _ fun x _ =>
      Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
  let r : EquationIndex (Fin 4) → RestrictedVariable → k := fun e x => p.jacobianColumn x e.1 e.2.1 e.2.2
  have hΨr : ∀ e, Ψ (r e) ∈ m ^ 2 := by
    intro e
    convert hlin e using 1
    rw [Fintype.linearCombination_apply, Decomposition.jacobianEntry_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Decomposition.translated_coordinates, Decomposition.jacobianColumn_map, map_mul,
      Algebra.smul_def, mul_comm, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  set Rs := Submodule.span k (Set.range r)
  have hrank : Module.finrank k Rs = Module.finrank k (Submodule.span k (Set.range
      fun x : RestrictedVariable => fun e : EquationIndex (Fin 4) => p.jacobianColumn x e.1 e.2.1 e.2.2)) := by
    let Mat : Matrix (RestrictedVariable) (EquationIndex (Fin 4)) k :=
      fun x e => p.jacobianColumn x e.1 e.2.1 e.2.2
    exact (Mat.rank_eq_finrank_span_cols).symm.trans Mat.rank_eq_finrank_span_row
  obtain ⟨Cs, hC⟩ := exists_isCompl Rs
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  let b := Module.finBasis k Cs
  let f : Fin (Module.finrank k Cs) → A := fun i => Ψ (b i)
  have hgen : m ≤ Ideal.span (Set.range f) ⊔ m ^ 2 := by
    refine hmy.le.trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : (Pi.single x 1 : RestrictedVariable → k) ∈ Rs ⊔ Cs := by
      rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
    have hy : y x = Ψ v + Ψ u := by
      rw [← map_add, add_comm, huv, Fintype.linearCombination_apply_single, one_smul]
    rw [SetLike.mem_coe, hy]
    apply Submodule.add_mem_sup
    · have key : ∀ z ∈ Submodule.span k (Set.range b),
          Ψ (z : RestrictedVariable → k) ∈ Ideal.span (Set.range f) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          exact Ideal.subset_span ⟨i, rfl⟩
        | zero => rw [Submodule.coe_zero, map_zero]; exact Ideal.zero_mem _
        | add z w _ _ hz hw => rw [Submodule.coe_add, map_add]; exact Ideal.add_mem _ hz hw
        | smul c z _ hz =>
          rw [Submodule.coe_smul, map_smul]; exact Submodule.smul_of_tower_mem _ _ hz
      exact key ⟨v, hv⟩ (b.mem_span _)
    · clear huv hy
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨e, rfl⟩ := hz
        exact hΨr e
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add z w _ _ hz hw => rw [map_add]; exact Ideal.add_mem _ hz hw
      | smul c z _ hz => rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ hz
  have hbound : m.spanFinrank ≤ (Module.finrank k Cs : ℕ∞) :=
    maximalIdeal_spanFinrank_le_of_span_sup_sq (A := A) f (fun i => hΨ (b i)) hgen
  refine hbound.trans (ENat.coe_le_coe.mpr ?_)
  omega

/-- The local Krull dimension is at most the number of variables
minus the rank of the Jacobian. -/
theorem restrictedLocalDimension_le (p : Decomposition k (Fin 4) (Fin 12)) :
    ringKrullDim (RestrictedLocalRing p) ≤
      ((Fintype.card (RestrictedVariable) -
        Module.finrank k (Submodule.span k (Set.range fun x : RestrictedVariable =>
          fun e : EquationIndex (Fin 4) => p.jacobianColumn x e.1 e.2.1 e.2.2)) : ℕ) : WithBot ℕ∞) :=
  (ringKrullDim_le_spanFinrank_maximalIdeal (RestrictedLocalRing p)).trans
    (WithBot.coe_le_coe.mpr (restrictedMaximalIdeal_spanFinrank_le p))

/-- A matching dimension lower bound makes the marked Brent local ring regular. -/
theorem restrictedLocalRing_regular (p : Decomposition k (Fin 4) (Fin 12))
    (h : ((Fintype.card (RestrictedVariable) -
        Module.finrank k (Submodule.span k (Set.range fun x : RestrictedVariable =>
          fun e : EquationIndex (Fin 4) => p.jacobianColumn x e.1 e.2.1 e.2.2)) : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (RestrictedLocalRing p)) :
    IsRegularLocalRing (RestrictedLocalRing p) :=
  IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (RestrictedLocalRing p)
    ((WithBot.coe_le_coe.mpr (restrictedMaximalIdeal_spanFinrank_le p)).trans h)


/-- A 551-rank lower certificate suffices for the actual local upper bound. -/
theorem restricted_dimension_upper_of_rank
    (p : Decomposition k (Fin 4) (Fin 12))
    (hr : 551 ≤ (restrictedJacobian p).rank) :
    ringKrullDim (RestrictedLocalRing p) ≤ 25 := by
  have h := restrictedLocalDimension_le p
  have hrank : Module.finrank k (Submodule.span k (Set.range
      (fun x : RestrictedVariable => fun e : EquationIndex (Fin 4) =>
        p.jacobianColumn x e.1 e.2.1 e.2.2))) = (restrictedJacobian p).rank :=
    (Matrix.rank_eq_finrank_span_cols (restrictedJacobian p)).symm
  rw [restricted_variable_count, hrank] at h
  refine h.trans ?_
  exact WithBot.coe_le_coe.mpr (ENat.coe_le_coe.mpr (by omega))

end
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.restrictedEquation_eq_expansion
#print axioms Brent.Paper2.RestrictedDimensions.restrictedMaximalIdeal_spanFinrank_le
#print axioms Brent.Paper2.RestrictedDimensions.restricted_dimension_upper_of_rank
