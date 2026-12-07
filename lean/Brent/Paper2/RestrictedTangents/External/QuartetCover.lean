import Brent.Paper2.RestrictedTangents.External.QuartetCoverData
import Brent.Paper2.RestrictedTangents.External.Soundness

/-! Finite combinatorial reduction of item 9. The only linear-algebra
premise is the explicit stationary-quartet implication supplied by the
rank certificate. -/
namespace Brent.Paper2.RestrictedTangents.External

def externalTerms : Finset (Fin 48) := Finset.univ \ core

theorem external_card : externalTerms.card = 32 := by decide +kernel

theorem external_partition :
    externalTerms = line 0 ∪ line 1 ∪ line 2 ∪ line 3 := by
  decide +kernel

theorem cover_five (i : Fin 4) :
    ∀ T ∈ (line i).powersetCard 5, ∃ F ∈ quartets i, F ⊆ T := by
  fin_cases i <;> decide +kernel

theorem quartet_shape (i : Fin 4) :
    ∀ F ∈ quartets i, F.card = 4 ∧ F ⊆ line i := by
  fin_cases i <;> decide +kernel

theorem line_external (i : Fin 4) : line i ⊆ externalTerms := by
  fin_cases i <;> decide +kernel

theorem some_line_five (S : Finset (Fin 48)) (hS : S ⊆ externalTerms)
    (hc : 17 ≤ S.card) : ∃ i : Fin 4, 5 ≤ (S ∩ line i).card := by
  classical
  by_contra hn
  push_neg at hn
  have he : S = (S ∩ line 0) ∪ (S ∩ line 1) ∪
      (S ∩ line 2) ∪ (S ∩ line 3) := by
    ext s
    constructor
    · intro hs
      have h := hS hs
      rw [external_partition] at h
      simpa only [Finset.mem_union, Finset.mem_inter, hs, true_and] using h
    · simp only [Finset.mem_union, Finset.mem_inter]
      tauto
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h01 := Finset.card_union_le (S ∩ line 0) (S ∩ line 1)
  have h012 := Finset.card_union_le ((S ∩ line 0) ∪ (S ∩ line 1)) (S ∩ line 2)
  have h0123 := Finset.card_union_le
    ((S ∩ line 0) ∪ (S ∩ line 1) ∪ (S ∩ line 2)) (S ∩ line 3)
  rw [← he] at h0123
  omega

theorem stationary_quartet (S : Finset (Fin 48)) (hS : S ⊆ externalTerms)
    (hc : 17 ≤ S.card) : ∃ (i : Fin 4) (F : Finset (Fin 48)),
      F ∈ quartets i ∧ F ⊆ S := by
  obtain ⟨i, hi⟩ := some_line_five S hS hc
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hi
  have hsub : T ⊆ line i :=
    hT.trans Finset.inter_subset_right
  have hm : T ∈ (line i).powersetCard 5 :=
    Finset.mem_powersetCard.mpr ⟨hsub,hTc⟩
  obtain ⟨F,hF,hFT⟩ := cover_five i T hm
  exact ⟨i,F,hF,hFT.trans (hT.trans Finset.inter_subset_left)⟩

theorem small_support_has_stationary_quartet (M : Finset (Fin 48))
    (hM : M ⊆ externalTerms) (hc : M.card < 16) :
    ∃ (i : Fin 4) (F : Finset (Fin 48)), F ∈ quartets i ∧
      F ⊆ externalTerms \ M := by
  apply stationary_quartet _ Finset.sdiff_subset
  rw [Finset.card_sdiff_of_subset hM, external_card]
  omega

/-- The logical bridge from the linear algebra certificate to the
manuscript's lower bound. Applies to every tangent representative. -/
theorem support_lower_bound {V : Type*} (support : V → Finset (Fin 48))
    (known : V → Prop) (tangent : V → Prop)
    (hsub : ∀ v, support v ⊆ externalTerms)
    (hquartet : ∀ v, tangent v → ∀ (i : Fin 4) (F : Finset (Fin 48)),
      F ∈ quartets i → F ⊆ externalTerms \ support v → known v)
    (v : V) (hv : tangent v) (hn : ¬ known v) : 16 ≤ (support v).card := by
  by_contra h
  obtain ⟨i,F,hF,hstat⟩ := small_support_has_stationary_quartet
    (support v) (hsub v) (by omega)
  exact hn (hquartet v hv i F hF hstat)

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.support_lower_bound
