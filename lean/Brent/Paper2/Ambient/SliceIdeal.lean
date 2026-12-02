import Brent.Paper2.Ambient.NormalSlice

/-! Exact two-sided embedding of the core residuals into the
restricted ambient residuals. A left inverse suffices; the tensor
embedding need not be square. -/
namespace Brent.Paper2.Ambient.SliceIdeal
open Closure

variable {R S ι κ : Type*} [CommRing R] [CommRing S]
  [Fintype ι] [Fintype κ]

theorem map_equations (q : R →+* S) (f : ι → R) :
    (equationsIdeal f).map q=equationsIdeal (q ∘ f) := by
  rw [equationsIdeal,Ideal.map_span,← Set.range_comp] <;> rfl

theorem equality_of_two_sided (f : ι → S) (c : κ → S)
    (E : Matrix ι κ S) (L : Matrix κ ι S)
    (he : f=E.mulVec c) (hl : c=L.mulVec f) :
    equationsIdeal f=equationsIdeal c := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [he]
    exact matrix_combination_mem _ _ _ (mem_equationsIdeal c) i
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [hl]
    exact matrix_combination_mem _ _ _ (mem_equationsIdeal f) j

theorem map_eq_of_embedding (q : R →+* S) (f : ι → R) (c : κ → S)
    (E : Matrix ι κ S) (L : Matrix κ ι S)
    (he : q ∘ f=E.mulVec c) (hl : c=L.mulVec (q ∘ f)) :
    (equationsIdeal f).map q=equationsIdeal c := by
  rw [map_equations]
  exact equality_of_two_sided (q ∘ f) c E L he hl

end Brent.Paper2.Ambient.SliceIdeal
