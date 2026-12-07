import Brent.Paper2.Geometry.MarkedLocalPullback
import Brent.Paper2.Geometry.AnchoredRecovery

/-! Final composition expressed in terms of actual ordered Brent
families, not arbitrary maps with a prescribed dimension. All local
maps, coordinate witnesses and divisor compatibility are constructed
from the families. The two families themselves, the full-rank minor
and a separating polynomial remain explicit geometric obligations. -/
namespace Brent.Paper2.Geometry.OrderedFamilyComposition
open Brent.Formal MvPowerSeries
open DPS48FinalComposition MarkedLocalPullback

noncomputable def formalPull
    (d : Decomposition B Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, constantCoeff (d.coordinates x) = (dps48 Rat).coordinates x) :
    DPS48LocalRing →+* B :=
  pull MvPowerSeries.C constantCoeff (fun c => constantCoeff_C c)
    (fun _ h => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)) d hd hm

theorem formalPull_centered
    (d : Decomposition B Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, constantCoeff (d.coordinates x) = (dps48 Rat).coordinates x)
    (x : V48) :
    formalPull d hd hm (GermFamily.coord (dps48 Rat) dps48_rat_solves x) =
      d.coordinates x - MvPowerSeries.C ((dps48 Rat).coordinates x) := by
  exact pull_centered _ _ _ _ d hd hm x

theorem dimension_of_ordered_families
    {T D : Type} [CommRing T] [IsDomain T] [CommRing D] [IsDomain D]
    (f : Rat →+* T) (ρ : T →+* Rat)
    (hf : ∀ c, ρ (f c) = c)
    (hu : ∀ x : T, ρ x ≠ 0 → IsUnit x)
    (dB : Decomposition B Vertex Term48) (hB : dB.Solves)
    (mB : ∀ x, constantCoeff (dB.coordinates x) = (dps48 Rat).coordinates x)
    (dC : Decomposition T Vertex Term48) (hC : dC.Solves)
    (mC : ∀ x, ρ (dC.coordinates x) = (dps48 Rat).coordinates x)
    (sel : Fin 150 → V48)
    (hJ : IsUnit (linPart (fun i => dB.coordinates (sel i) -
      MvPowerSeries.C ((dps48 Rat).coordinates (sel i)))))
    (r : T →+* D) (j : B →+* D) (hj : Function.Injective j)
    (hc : ∀ c : Rat, r (f c) = j (MvPowerSeries.C c))
    (hx : ∀ x : V48, r (dC.coordinates x) = j (dB.coordinates x))
    (p : MvPolynomial V48 Rat)
    (hpB : poly MvPowerSeries.C dB p = 0)
    (hpC : poly f dC p ≠ 0) :
    ringKrullDim DPS48LocalRing = 151 := by
  let b := formalPull dB hB mB
  let a := pull f ρ hf hu dC hC mC
  let z := fun i => GermFamily.coord (dps48 Rat) dps48_rat_solves (sel i)
  have hb (i : Fin 150) : b (z i) =
      dB.coordinates (sel i) - MvPowerSeries.C ((dps48 Rat).coordinates (sel i)) :=
    formalPull_centered dB hB mB (sel i)
  have h0 : ∀ i, constantCoeff (b (z i)) = 0 := by
    intro i
    rw [hb,map_sub,constantCoeff_C,mB,sub_self]
  have hlin : IsUnit (linPart (fun i => b (z i))) := by
    rw [funext hb]
    exact hJ
  have hcompat : r.comp a = j.comp b := by
    apply ext_from_coordinates
    · intro c
      change r (a _) = j (b _)
      dsimp only [a,b,formalPull]
      rw [pull_algebraMap,pull_algebraMap]
      simpa [quotient,poly] using hc c
    · intro x
      change r (a _) = j (b _)
      dsimp only [a,b,formalPull]
      rw [pull_algebraMap,pull_algebraMap]
      simpa [quotient,poly] using hx x
  let w : DPS48LocalRing := algebraMap _ DPS48LocalRing
    (Ideal.Quotient.mk (brentIdeal Rat Vertex Term48) p)
  have hwB : b w = 0 := by
    change formalPull dB hB mB (algebraMap _ DPS48LocalRing
      (Ideal.Quotient.mk _ p)) = 0
    rw [formalPull,pull_algebraMap]
    exact hpB
  have hwC : a w ≠ 0 := by
    change pull f ρ hf hu dC hC mC (algebraMap _ DPS48LocalRing
      (Ideal.Quotient.mk _ p)) ≠ 0
    rw [pull_algebraMap]
    exact hpC
  exact dimension_of_family_and_arc b a z h0 hlin r j hj hcompat w hwB hwC

end Brent.Paper2.Geometry.OrderedFamilyComposition
