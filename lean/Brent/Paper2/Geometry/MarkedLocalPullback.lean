import Brent.Paper2.Geometry.DPS48FinalComposition
import Brent.Paper2.GermFamily
import Brent.Paper2.Ambient.FixedCoreEquations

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

/-- Two pullbacks to a domain agree if they agree on all original
ordered coordinates and on rational constants. Denominators do not
introduce any further comparison condition. -/
theorem ext_from_coordinates {D : Type} [CommRing D] [IsDomain D]
    (F G : DPS48LocalRing →+* D)
    (hc : ∀ c : Rat,
      F (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk _ (C c))) =
      G (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk _ (C c))))
    (hx : ∀ x : V48,
      F (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk _ (X x))) =
      G (algebraMap _ DPS48LocalRing (Ideal.Quotient.mk _ (X x)))) :
    F = G := by
  have hq : F.comp (algebraMap (CoordinateRing Rat Vertex Term48) DPS48LocalRing) =
      G.comp (algebraMap (CoordinateRing Rat Vertex Term48) DPS48LocalRing) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      exact hc c
    · intro x
      exact hx x
  have he (p : CoordinateRing Rat Vertex Term48) :
      F (algebraMap _ DPS48LocalRing p) = G (algebraMap _ DPS48LocalRing p) :=
    DFunLike.congr_fun hq p
  ext y
  obtain ⟨⟨p,s⟩,rfl⟩ := IsLocalization.mk'_surjective
    (pointIdeal (dps48 Rat) dps48_rat_solves).primeCompl y
  have hs := IsLocalization.mk'_spec DPS48LocalRing p s
  have hF := congrArg F hs
  have hG := congrArg G hs
  rw [map_mul,he,he] at hF
  rw [map_mul] at hG
  have hu : IsUnit (G (algebraMap _ DPS48LocalRing
      (s : CoordinateRing Rat Vertex Term48))) :=
    (IsLocalization.map_units DPS48LocalRing s).map G
  exact mul_right_cancel₀ hu.ne_zero (hF.trans hG.symm)

/-- The fixed-base exact core identity gives a marked local map
whenever an actual compatible ordered tuple is supplied. This does
not assert the moving five-base or six-base transfer. -/
theorem fixed_core_family_solves (f : Rat →+* R)
    (x : Ambient.MarkedEmbedding.Tuple R)
    (h : Ambient.MarkedEmbedding.coreTensor x =
      Ambient.MarkedEmbedding.coreTensor (Ambient.MarkedEmbedding.markedTuple f)) :
    (Ambient.MarkedEmbedding.liftTuple f x).Solves :=
  (Ambient.MarkedEmbedding.lift_solves_iff f x).mpr h

end Brent.Paper2.Geometry.MarkedLocalPullback
