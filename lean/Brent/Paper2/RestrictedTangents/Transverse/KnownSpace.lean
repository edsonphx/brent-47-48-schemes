import Brent.Paper2.RestrictedTangents.Transverse.QuarterChecks
import Brent.Paper2.RestrictedTangents.Transverse.TwoChecks

/-! Relate the selected rank witness to the entire numbered symmetry
differential. This does not identify the four chart velocities with
the full restricted core kernel; that is a separate audit obligation. -/
namespace Brent.Paper2.RestrictedTangents.Transverse
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.BinaryScheme

noncomputable section

def fullOrbit (t : Rat) : Submodule Rat (V → Rat) :=
  Submodule.span Rat (Set.range (Orbit.coefficient (point Lwh.family t)))

def selectedOrbit (t : Rat) (dir : Fin 141 → Orbit.Generator 48) :
    Submodule Rat (V → Rat) :=
  Submodule.span Rat (Set.range (Orbit.coefficient (point Lwh.family t) ∘ dir))

def orbitIncl (i : Fin 141) : Fin 147 := ⟨i.val, by omega⟩

theorem selected_independent (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    LinearIndependent Rat (Orbit.coefficient (point Lwh.family t) ∘ dir) := by
  have hc := h.comp orbitIncl (fun i j hij => Fin.ext (congrArg Fin.val hij))
  have he : rows t dir ∘ orbitIncl =
      Orbit.coefficient (point Lwh.family t) ∘ dir := by
    funext i x
    simp [Function.comp_def, orbitIncl, rows, i.isLt]
  rwa [he] at hc

theorem selectedOrbit_eq_fullOrbit (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    selectedOrbit t dir = fullOrbit t := by
  apply Submodule.eq_of_le_of_finrank_le
  · unfold selectedOrbit fullOrbit
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨dir i,rfl⟩
  · unfold selectedOrbit fullOrbit
    rw [finrank_span_eq_card (selected_independent t dir h), Fintype.card_fin,
      ← orbitDifferential_range]
    exact SymmetryClassification.orbit_rank_le_141 _

theorem fullOrbit_rank (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    Module.finrank Rat (fullOrbit t) = 141 := by
  rw [← selectedOrbit_eq_fullOrbit t dir h]
  exact (finrank_span_eq_card (selected_independent t dir h)).trans (Fintype.card_fin 141)

theorem quarter_orbit_rank : Module.finrank Rat (fullOrbit (1/4)) = 141 :=
  fullOrbit_rank _ _ Quarter.combined_independent

theorem two_orbit_rank : Module.finrank Rat (fullOrbit 2) = 141 :=
  fullOrbit_rank _ _ Two.combined_independent

end
end Brent.Paper2.RestrictedTangents.Transverse

#print axioms Brent.Paper2.RestrictedTangents.Transverse.quarter_orbit_rank
#print axioms Brent.Paper2.RestrictedTangents.Transverse.two_orbit_rank
