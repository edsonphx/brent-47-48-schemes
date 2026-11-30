import Brent.Formal.MonomialIdeal
import Brent.Paper2.Closure

/-! Setting the normal coordinates to zero is a split quotient.
This module extracts an exact linear combination of the normal
variables whenever a projected residual vanishes on that slice.
No Taylor truncation is used to infer ideal membership. -/
namespace Brent.Paper2.Ambient.NormalSlice
open Brent.Formal MvPowerSeries

variable {k σ ν : Type} [CommRing k] [Fintype σ] [Fintype ν]

abbrev S := MvPowerSeries (σ ⊕ ν) k
def sourceEmbedding : σ ↪ σ ⊕ ν := ⟨Sum.inl,Sum.inl_injective⟩

noncomputable def restrict : S (k:=k) (σ:=σ) (ν:=ν) →+* MvPowerSeries σ k :=
  (killCompl (R:=k) (sourceEmbedding (σ:=σ) (ν:=ν))).toRingHom

noncomputable def normal (i : ν) : S (k:=k) (σ:=σ) (ν:=ν) := X (Sum.inr i)

theorem range_complement :
    (Set.range (sourceEmbedding (σ:=σ) (ν:=ν)))ᶜ = Set.range (Sum.inr : ν → σ ⊕ ν) := by
  ext x
  cases x <;> simp [sourceEmbedding]

theorem ker_restrict :
    RingHom.ker (restrict (k:=k) (σ:=σ) (ν:=ν)) =
      Closure.equationsIdeal (normal (k:=k) (σ:=σ) (ν:=ν)) := by
  rw [restrict,ker_killCompl,range_complement]
  unfold Closure.equationsIdeal normal
  congr 1
  ext f
  simp [Set.mem_image,Set.mem_range]
  constructor
  · rintro ⟨x,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨Sum.inr i,⟨i,rfl⟩,rfl⟩

theorem restrict_surjective :
    Function.Surjective (restrict (k:=k) (σ:=σ) (ν:=ν)) :=
  killCompl_surjective sourceEmbedding

theorem mem_normal_of_restrict_zero (f : S (k:=k) (σ:=σ) (ν:=ν))
    (hf : restrict f=0) : f∈Closure.equationsIdeal (normal (k:=k) (σ:=σ) (ν:=ν)) := by
  rw [← ker_restrict]
  exact hf

end Brent.Paper2.Ambient.NormalSlice
