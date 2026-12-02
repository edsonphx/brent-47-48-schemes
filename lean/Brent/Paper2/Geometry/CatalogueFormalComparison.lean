import Brent.Paper2.Geometry.MarkedRingPullback
import Brent.Paper2.Geometry.MarkedDimensionComparison
import Brent.Paper2.Geometry.RationalLocalHom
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
  · letI : IsLocalHom pull := RationalLocalHom.of_residue pull residue
    exact IsLocalRing.map_maximalIdeal_le pull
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
