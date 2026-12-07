import Brent.Paper2.TensorSlices.DPS
import Brent.Paper2.DPS48Coordinates
import Brent.Paper2.GermCoordinates

/-! Exact maps out of the original marked ordered Brent local ring.
Unlike GermFamily.pull, the target can be any rational coefficient ring
with a residue map and unit lifting. This includes formal parameter
rings and local domains on ordered spectral covers. Naturality is
proved on the localization, not just on the polynomial generators. -/
namespace Brent.Paper2.Geometry.MarkedLocalPullback
open MvPolynomial
open scoped BigOperators

variable {R : Type} [CommRing R]

noncomputable def poly (f : Rat →+* R)
    (d : Decomposition R Vertex Term48) : MvPolynomial V48 Rat →+* R :=
  eval₂Hom f d.coordinates

theorem poly_equation (f : Rat →+* R)
    (d : Decomposition R Vertex Term48) (hd : d.Solves) (e : E48) :
    poly f d (equation Rat Vertex Term48 e.1 e.2.1 e.2.2) = 0 := by
  have hs := hd e.1 e.2.1 e.2.2
  simp only [poly,equation,map_sub,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C]
  rw [sub_eq_zero]
  simp only [Decomposition.entry] at hs
  convert hs using 1
  simp [matrixMultiplicationEntry,apply_ite f]

noncomputable def quotient (f : Rat →+* R)
    (d : Decomposition R Vertex Term48) (hd : d.Solves) :
    CoordinateRing Rat Vertex Term48 →+* R :=
  Ideal.Quotient.lift _ (poly f d) (by
    have hle : brentIdeal Rat Vertex Term48 ≤ RingHom.ker (poly f d) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact poly_equation f d hd e
    exact fun _ hx => hle hx)

theorem residue_quotient (f : Rat →+* R) (ρ : R →+* Rat)
    (hf : ∀ c, ρ (f c) = c)
    (d : Decomposition R Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, ρ (d.coordinates x) = (dps48 Rat).coordinates x) :
    ρ.comp (quotient f d hd) = pointEvaluation (dps48 Rat) dps48_rat_solves := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [quotient,poly,pointEvaluation,hf]
  · intro x
    simp [quotient,poly,pointEvaluation,hm]

theorem denominator_unit (f : Rat →+* R) (ρ : R →+* Rat)
    (hf : ∀ c, ρ (f c) = c)
    (hu : ∀ x : R, ρ x ≠ 0 → IsUnit x)
    (d : Decomposition R Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, ρ (d.coordinates x) = (dps48 Rat).coordinates x)
    (s : (pointIdeal (dps48 Rat) dps48_rat_solves).primeCompl) :
    IsUnit (quotient f d hd s) := by
  apply hu
  rw [← RingHom.comp_apply,residue_quotient f ρ hf d hd hm]
  exact s.2

noncomputable def pull (f : Rat →+* R) (ρ : R →+* Rat)
    (hf : ∀ c, ρ (f c) = c)
    (hu : ∀ x : R, ρ x ≠ 0 → IsUnit x)
    (d : Decomposition R Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, ρ (d.coordinates x) = (dps48 Rat).coordinates x) :
    DPS48LocalRing →+* R :=
  IsLocalization.lift (M := (pointIdeal (dps48 Rat) dps48_rat_solves).primeCompl)
    (denominator_unit f ρ hf hu d hd hm)

theorem pull_algebraMap (f : Rat →+* R) (ρ : R →+* Rat)
    (hf : ∀ c, ρ (f c) = c)
    (hu : ∀ x : R, ρ x ≠ 0 → IsUnit x)
    (d : Decomposition R Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, ρ (d.coordinates x) = (dps48 Rat).coordinates x)
    (p : CoordinateRing Rat Vertex Term48) :
    pull f ρ hf hu d hd hm (algebraMap _ DPS48LocalRing p) =
      quotient f d hd p :=
  IsLocalization.lift_eq _ _

theorem pull_centered (f : Rat →+* R) (ρ : R →+* Rat)
    (hf : ∀ c, ρ (f c) = c)
    (hu : ∀ x : R, ρ x ≠ 0 → IsUnit x)
    (d : Decomposition R Vertex Term48) (hd : d.Solves)
    (hm : ∀ x, ρ (d.coordinates x) = (dps48 Rat).coordinates x) (x : V48) :
    pull f ρ hf hu d hd hm (GermFamily.coord (dps48 Rat) dps48_rat_solves x) =
      d.coordinates x - f ((dps48 Rat).coordinates x) := by
  rw [GermFamily.coord,pull_algebraMap]
  simp [quotient,poly]

/-- Two pullbacks to a commutative ring agree if they agree on all original
ordered coordinates and on rational constants. Denominators do not
introduce any further comparison condition. -/
theorem ext_from_coordinates {D : Type} [CommRing D]
    (F G : DPS48LocalRing →+* D)
    (hc : ∀ c : Rat,
      F (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk (brentIdeal Rat Vertex Term48) (C c : MvPolynomial V48 Rat))) =
      G (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk (brentIdeal Rat Vertex Term48) (C c : MvPolynomial V48 Rat))))
    (hx : ∀ x : V48,
      F (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk (brentIdeal Rat Vertex Term48) (X x : MvPolynomial V48 Rat))) =
      G (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk (brentIdeal Rat Vertex Term48) (X x : MvPolynomial V48 Rat)))) :
    F = G := by
  have hq : F.comp (algebraMap (CoordinateRing Rat Vertex Term48) DPS48LocalRing) =
      G.comp (algebraMap (CoordinateRing Rat Vertex Term48) DPS48LocalRing) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      exact hc c
    · intro x
      exact hx x
  exact IsLocalization.ringHom_ext
    (pointIdeal (dps48 Rat) dps48_rat_solves).primeCompl hq

end Brent.Paper2.Geometry.MarkedLocalPullback
