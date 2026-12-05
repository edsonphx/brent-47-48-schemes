import Brent.Paper2.RestrictedDimensions.Saturation.ActualSurface
import Brent.Paper2.RestrictedDimensions.ImageDimension

/-! The exact transported surface extends to the algebraic parameter germ.
The fraction field is used only to reflect exact identities into a domain;
it is not substituted for the local dimension argument. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

variable (K : Type) [Field K] [CharZero K] {n : Nat}

theorem germDenominators (c : Fin 4) (t h : Germ K n)
    (ht : residue K n t ≠ 0)
    (hh : eval (residue K n h) (chartData c).den ≠ 0) :
    Denominators c t h := by
  let d := fieldDenominators c (residue K n t) (residue K n h) ht hh
  constructor
  · apply isUnit_of_residue_ne_zero K n
    rw [eval_hom]
    exact d.base.ne_zero
  · apply isUnit_of_residue_ne_zero K n
    rw [eval_hom]
    exact d.chart.ne_zero
  · intro m
    apply isUnit_of_residue_ne_zero K n
    rw [eval_hom]
    exact (d.transport m).ne_zero
  · intro s
    apply isUnit_of_residue_ne_zero K n
    rw [eval_hom]
    exact (d.weight s).ne_zero
  · intro s
    apply isUnit_of_residue_ne_zero K n
    rw [eval_hom]
    exact (d.invWeight s).ne_zero

theorem germDenominators_marked (c : Fin 4) (t h : Germ K n)
    (t₀ : K) (ht₀ : t₀ ≠ 0)
    (ht : residue K n t = t₀) (hh : residue K n h = 0) :
    Denominators c t h := by
  apply germDenominators K c t h
  · rw [ht]; exact ht₀
  · rw [hh]; exact chartDen_zero K c

theorem surface_solves_germ (c : Fin 4) (t h : Germ K n)
    (d : Denominators c t h) : (actualSurface c t h d).Solves := by
  let R := Germ K n
  let L := FractionRing R
  let f : R →+* L := algebraMap R L
  let e := d.map f
  have ht : f t ≠ 0 := by
    have he := e.base.ne_zero
    intro hz
    simp [Lwh.family,eval,hz] at he
  have hh : eval (f h) (chartDen c) ≠ 0 := by
    rw [← chartData_den]
    exact e.chart.ne_zero
  have hm : (actualSurface c t h d).map f = surface c (f t) (f h) := by
    rw [actualSurface_map f c t h d e,actualSurface_field]
  intro a b z
  apply IsFractionRing.injective R L
  rw [← Decomposition.entry_map,hm,surface_solves c (f t) (f h) ht hh]
  simp [matrixMultiplicationEntry,apply_ite f]

theorem surface_zero_germ (c : Fin 4) (t : Germ K n)
    (d : Denominators c t (0 : Germ K n)) :
    actualSurface c t 0 d = familyPoint Lwh.family t d.base := by
  let R := Germ K n
  let L := FractionRing R
  let f : R →+* L := algebraMap R L
  let e := d.map f
  have ht : f t ≠ 0 := by
    have he := e.base.ne_zero
    intro hz
    simp [Lwh.family,eval,hz] at he
  have hm : (actualSurface c t 0 d).map f =
      (familyPoint Lwh.family t d.base).map f := by
    rw [actualSurface_map f c t 0 d e,familyPoint_map f _ _ _ e.base,
      actualSurface_field,familyPoint_field,map_zero,surface_zero c _ ht]
  have hinj := IsFractionRing.injective R L
  apply point_eq <;> intro s a
  · apply hinj
    exact congrArg (fun p : Dec L => p.u s a) hm
  · apply hinj
    exact congrArg (fun p : Dec L => p.v s a) hm
  · apply hinj
    exact congrArg (fun p : Dec L => p.w s a) hm

theorem germSurface_residue (c : Fin 4) (t h : Germ K n)
    (d : Denominators c t h) (t₀ : K) (ht₀ : t₀ ≠ 0)
    (ht : residue K n t = t₀) (hh : residue K n h = 0) :
    (actualSurface c t h d).map (residue K n) = point Lwh.family t₀ := by
  rw [actualSurface_map (residue K n) c t h d (d.map _),actualSurface_field,ht,hh,
    surface_zero c t₀ ht₀]

theorem germJet_fst (j : Fin n) (a : Germ K n) :
    (germJet K n j a).fst = residue K n a := by
  have h : (Jets.forget K).comp (germJet K n j) = residue K n := by
    apply IsLocalization.ringHom_ext (MvPolynomial.idealOfVars (Fin n) K).primeCompl
    apply RingHom.ext
    intro q
    simp only [RingHom.comp_apply,germJet_algebraMap,residue_algebraMap]
    exact fst_axisJet K n j q
  exact RingHom.congr_fun h a

end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.surface_solves_germ
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.surface_zero_germ
