import Brent.Paper2.RestrictedTangents.External.Projection
import Brent.Paper2.RestrictedTangents.External.QuartetCover
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Linear algebra on the 55 coefficient parameters. The projection
on a stationary quartet has the same kernel as the projection on all
32 external terms, once the latter's rank upper bound is established.
This formulation does not conflate the full tangent space with its
quotient by term scalings. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent.PackedRank
open scoped BigOperators

abbrev F3 := ZMod 3

def expand (B : Basis55) (a : Fin 55 → F3) (x : Fin 2304) : F3 :=
  ∑ i, value 3 (B i) x.val * a i

theorem projection_apply (B : Basis55) (F : Finset (Fin 48))
    (a : Fin 55 → F3) (x : Fin 2304) :
    ((projection B F).mulVecLin a) x =
      if coordinateTerm x ∈ F then expand B a x else 0 := by
  by_cases h : coordinateTerm x ∈ F <;>
    simp [projection, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, expand,h]

theorem mem_projection_kernel (B : Basis55) (F : Finset (Fin 48))
    (a : Fin 55 → F3) :
    a ∈ LinearMap.ker (projection B F).mulVecLin ↔
      ∀ x : Fin 2304, coordinateTerm x ∈ F → expand B a x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    have hh := congrFun h x
    simpa [projection_apply,hx] using hh
  · intro h
    funext x
    rw [projection_apply]
    by_cases hx : coordinateTerm x ∈ F
    · simpa [hx] using h x hx
    · simp [hx]

theorem projection_kernel_antitone (B : Basis55) {F G : Finset (Fin 48)}
    (h : F ⊆ G) :
    LinearMap.ker (projection B G).mulVecLin ≤
      LinearMap.ker (projection B F).mulVecLin := by
  intro a ha
  apply (mem_projection_kernel B F a).mpr
  intro x hx
  exact (mem_projection_kernel B G a).mp ha x (h hx)

theorem projection_rank_add_nullity (B : Basis55) (F : Finset (Fin 48)) :
    (projection B F).rank +
      Module.finrank F3 (LinearMap.ker (projection B F).mulVecLin) = 55 := by
  have h := (projection B F).mulVecLin.finrank_range_add_finrank_ker
  simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

theorem projection_rank_le_51 (B : Basis55) (F : Finset (Fin 48))
    (coreDirections : Fin 4 → Fin 55 → F3)
    (hi : LinearIndependent F3 coreDirections)
    (hz : ∀ j x, coordinateTerm x ∈ F → expand B (coreDirections j) x = 0) :
    (projection B F).rank ≤ 51 := by
  have hle : Submodule.span F3 (Set.range coreDirections) ≤
      LinearMap.ker (projection B F).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem_projection_kernel B F _).mpr (hz j)
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hdim
  have h := projection_rank_add_nullity B F
  omega

theorem equal_projection_kernels (B : Basis55) {F G : Finset (Fin 48)}
    (h : F ⊆ G) (hf : 51 ≤ (projection B F).rank)
    (hg : (projection B G).rank ≤ 51) :
    LinearMap.ker (projection B F).mulVecLin =
      LinearMap.ker (projection B G).mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (projection_kernel_antitone B h)
  have hF := projection_rank_add_nullity B F
  have hG := projection_rank_add_nullity B G
  omega

theorem stationary_forces_external_zero (B : Basis55)
    {F : Finset (Fin 48)} (hF : F ⊆ externalTerms)
    (hf : 51 ≤ (projection B F).rank)
    (hg : (projection B externalTerms).rank ≤ 51)
    (a : Fin 55 → F3)
    (hzero : ∀ x, coordinateTerm x ∈ F → expand B a x = 0) :
    ∀ x, coordinateTerm x ∈ externalTerms → expand B a x = 0 := by
  have hmem := (mem_projection_kernel B F a).mpr hzero
  rw [equal_projection_kernels B hF hf hg] at hmem
  exact (mem_projection_kernel B externalTerms a).mp hmem

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.stationary_forces_external_zero
