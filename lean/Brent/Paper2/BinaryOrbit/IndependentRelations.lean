import Brent.EmbeddingDimension
import Mathlib.Algebra.Module.SpanRankOperations

/-! A selected collection of independent linearized equations bounds
the embedding dimension of any actual local quotient. This is the
abstract version of the existing Brent embedding-dimension argument. -/
namespace Brent.Paper2.BinaryOrbit
open IsLocalRing
open scoped BigOperators

theorem spanFinrank_le_of_independent_relations
    {A k σ ι : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Field k] [Algebra k A] [Fintype σ] [DecidableEq σ] [Fintype ι]
    (y : σ → A) (hmy : maximalIdeal A = Ideal.span (Set.range y))
    (r : ι → σ → k) (hli : LinearIndependent k r)
    (hrel : ∀ i, Fintype.linearCombination k y (r i) ∈ (maximalIdeal A)^2) :
    (maximalIdeal A).spanFinrank ≤ Fintype.card σ - Fintype.card ι := by
  classical
  let m := maximalIdeal A
  let Ψ : (σ → k) →ₗ[k] A := Fintype.linearCombination k y
  have hΨ : ∀ c, Ψ c ∈ m := by
    intro c
    rw [show m = Ideal.span (Set.range y) from hmy,Fintype.linearCombination_apply]
    exact Ideal.sum_mem _ fun x _ =>
      Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x,rfl⟩)
  let Rs := Submodule.span k (Set.range r)
  have hrank : Module.finrank k Rs = Fintype.card ι := finrank_span_eq_card hli
  obtain ⟨Cs,hC⟩ := exists_isCompl Rs
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fintype_fun_eq_card,hrank] at hdim
  let b := Module.finBasis k Cs
  let f : Fin (Module.finrank k Cs) → A := fun i => Ψ (b i)
  let I : Ideal A := Ideal.span (Set.range f)
  have hI : I ≤ m := Ideal.span_le.mpr
    (Set.range_subset_iff.mpr fun i => hΨ (b i))
  have hgen : m ≤ I ⊔ m^2 := by
    refine hmy.le.trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨x,rfl⟩
    have hx : (Pi.single x 1 : σ → k) ∈ Rs ⊔ Cs := by
      rw [hC.sup_eq_top]
      trivial
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hx
    have hy : y x = Ψ v + Ψ u := by
      rw [← map_add,add_comm,huv,Fintype.linearCombination_apply_single,one_smul]
    rw [SetLike.mem_coe,hy]
    apply Submodule.add_mem_sup
    · have key : ∀ z ∈ Submodule.span k (Set.range b),
          Ψ (z : σ → k) ∈ I := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i,rfl⟩ := hz
          exact Ideal.subset_span ⟨i,rfl⟩
        | zero => rw [Submodule.coe_zero,map_zero]; exact Ideal.zero_mem _
        | add z w _ _ hz hw => rw [Submodule.coe_add,map_add]; exact Ideal.add_mem _ hz hw
        | smul c z _ hz =>
          rw [Submodule.coe_smul,map_smul]
          exact Submodule.smul_of_tower_mem _ _ hz
      exact key ⟨v,hv⟩ (b.mem_span _)
    · clear huv hy
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        exact hrel i
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add z w _ _ hz hw => rw [map_add]; exact Ideal.add_mem _ hz hw
      | smul c z _ hz => rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ hz
  have hfirst : m^1 ≤ I ⊔ m^(1+1) := by simpa only [pow_one] using hgen
  have hpow : m^1 ≤ I := maximalIdeal_pow_le_of_le_sup_pow_succ I 1 hfirst
  have heq : m = I := le_antisymm (by simpa only [pow_one] using hpow) hI
  have hc : (Set.range f).encard ≤ (Module.finrank k Cs : ℕ∞) := by
    rw [← Set.image_univ]
    simpa using Set.encard_image_le f Set.univ
  have hbound : (m.spanFinrank : ℕ∞) ≤ (Module.finrank k Cs : ℕ∞) := by
    rw [heq]
    exact (Submodule.spanFinrank_span_le_encard (Set.range f)).trans hc
  have hdim' : Module.finrank k Cs = Fintype.card σ - Fintype.card ι := by omega
  rw [hdim'] at hbound
  exact ENat.coe_le_coe.mp hbound

end Brent.Paper2.BinaryOrbit
