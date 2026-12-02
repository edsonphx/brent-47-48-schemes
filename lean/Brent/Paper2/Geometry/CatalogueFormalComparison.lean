import Brent.Paper2.Geometry.MarkedRingPullback
import Brent.Paper2.Geometry.MarkedDimensionComparison
import Brent.Paper2.Formal.CenteredEquations
import Brent.Formal.PowerSeriesDimension

/-! The actual centred equations of the ordered catalogue, not a
surrogate formal germ. A system of parameters in its marked local ring
extends to a system of parameters in the centred quotient. -/
namespace Brent.Paper2.Geometry.CatalogueFormalComparison

open MvPowerSeries IsLocalRing
open Brent.Paper2.Formal

abbrev S := MvPowerSeries V48 Rat
noncomputable abbrev J : Ideal S := idealAt (dps48 Rat)
noncomputable abbrev Q := AhatAt (dps48 Rat)

theorem ideal_le_kernel : J ≤ RingHom.ker (constantCoeff : S →+* Rat) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  exact constantCoeff_eqAt dps48_rat_solves e

noncomputable def residue : Q →+* Rat :=
  Ideal.Quotient.lift J constantCoeff (fun _ h => ideal_le_kernel h)

noncomputable def constants : Rat →+* Q := (Ideal.Quotient.mk J).comp C

theorem residue_constants (c : Rat) : residue (constants c)=c := by
  simp [residue,constants]

theorem unit_of_residue (a : Q) (ha : residue a≠0) : IsUnit a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : constantCoeff p≠0 := ha
  exact (isUnit_iff_constantCoeff.mpr (Ne.isUnit hp)).map (Ideal.Quotient.mk J)

noncomputable def universal : Decomposition Q Vertex Term48 :=
  ofCoords (fun x => Ideal.Quotient.mk J (C ((dps48 Rat).coordinates x)+X x))

theorem universal_coordinates (x : V48) :
    universal.coordinates x=Ideal.Quotient.mk J (C ((dps48 Rat).coordinates x)+X x) := by
  obtain ⟨s,m,i⟩ := x
  cases m <;> rfl

theorem universal_mark (x : V48) :
    residue (universal.coordinates x)=(dps48 Rat).coordinates x := by
  rw [universal_coordinates]
  simp [residue]

theorem universal_solves : universal.Solves := by
  intro a b c
  have h : Ideal.Quotient.mk J (eqAt (dps48 Rat) (a,b,c))=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(a,b,c),rfl⟩)
  rw [eqAt,← RingHom.comp_apply,MvPolynomial.comp_eval₂Hom,
    eval₂_equation_gen] at h
  change universal.entry a b c - constants (matrixMultiplicationEntry Rat a b c)=0 at h
  have he : constants (matrixMultiplicationEntry Rat a b c)=
      matrixMultiplicationEntry Q a b c := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  rw [he] at h
  exact sub_eq_zero.mp h

noncomputable def pull : DPS48LocalRing →+* Q :=
  MarkedLocalPullback.pull constants residue residue_constants unit_of_residue
    universal universal_solves universal_mark

theorem pull_centered (x : V48) :
    pull (GermFamily.coord (dps48 Rat) dps48_rat_solves x)=Ideal.Quotient.mk J (X x) := by
  rw [pull,MarkedLocalPullback.pull_centered,universal_coordinates,constants,
    RingHom.comp_apply,map_add,add_sub_cancel_left]

instance : Nontrivial Q := Function.Surjective.nontrivial
  (f:=residue) (fun c => ⟨constants c,residue_constants c⟩)

theorem maximal_le_variables :
    maximalIdeal Q ≤ Ideal.span (Set.range (fun x : V48 => Ideal.Quotient.mk J (X x))) := by
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : p ∈ maximalIdeal S := by
    rw [mem_maximalIdeal] at ha ⊢
    intro hu
    exact ha (hu.map (Ideal.Quotient.mk J))
  have h := Brent.Formal.maximalIdeal_le_span_X V48 Rat hp
  have hm := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) h
  rw [Ideal.map_span,← Set.range_comp] at hm
  exact hm

theorem maximal_extension :
    (maximalIdeal DPS48LocalRing).map pull=maximalIdeal Q := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap,mem_maximalIdeal] at *
    obtain ⟨⟨p,s⟩,rfl⟩ := IsLocalization.mk'_surjective
      (pointIdeal (dps48 Rat) dps48_rat_solves).primeCompl a
    intro hu
    have he := IsLocalization.mk'_spec DPS48LocalRing p s
    have hsu := IsLocalization.map_units DPS48LocalRing s
    have hp : ¬ IsUnit (algebraMap _ DPS48LocalRing p) := by
      intro hp
      apply ha
      have hprod : IsUnit (IsLocalization.mk' DPS48LocalRing p s *
          algebraMap _ DPS48LocalRing (s : CoordinateRing Rat Vertex Term48)) := by
        rw [he]
        exact hp
      exact isUnit_of_mul_isUnit_left hprod
    have hz : pointEvaluation (dps48 Rat) dps48_rat_solves p=0 := by
      have hm : algebraMap _ DPS48LocalRing p ∈ maximalIdeal DPS48LocalRing :=
        (mem_maximalIdeal _).mpr hp
      rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff DPS48LocalRing
        (pointIdeal (dps48 Rat) dps48_rat_solves)] at hm
    have hm := congrArg (residue ∘ pull) he
    simp only [Function.comp_apply,map_mul] at hm
    have hres (z : CoordinateRing Rat Vertex Term48) :
        residue (pull (algebraMap _ DPS48LocalRing z)) =
          pointEvaluation (dps48 Rat) dps48_rat_solves z := by
      rw [pull,MarkedLocalPullback.pull_algebraMap]
      exact DFunLike.congr_fun
        (MarkedLocalPullback.residue_quotient constants residue residue_constants
          universal universal_solves universal_mark) z
    rw [hres,hz] at hm
    exact (hu.map residue).ne_zero
      ((mul_eq_zero.mp hm).resolve_right (by rw [hres]; exact s.2))
  · refine maximal_le_variables.trans ?_
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [← pull_centered]
    exact Ideal.mem_map_of_mem _ (GermFamily.coord_mem (dps48 Rat) dps48_rat_solves x)

/-- Actual catalogue comparison: a lower bound on the centered
formal quotient is a lower bound at the original rational point. -/
theorem dimension_le : ringKrullDim Q ≤ ringKrullDim DPS48LocalRing :=
  MarkedDimensionComparison.dim_le pull maximal_extension

end Brent.Paper2.Geometry.CatalogueFormalComparison
