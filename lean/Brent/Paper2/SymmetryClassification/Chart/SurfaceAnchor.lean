import Brent.Paper2.Early.RationalFamilies.Surface1

/-! At t=2 the actual surface is the stored first chart, not merely
a curve with the same tensor or the same invariant. -/
namespace Brent.Paper2.SymmetryClassification.Chart
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

private theorem maps_u_two : ∀ a b : Entry,
    (Surface1.maps (2 : Rat)).u a b = if a = b then 1 else 0 := by
  decide +kernel

private theorem maps_v_two : ∀ a b : Entry,
    (Surface1.maps (2 : Rat)).v a b = if a = b then 1 else 0 := by
  decide +kernel

private theorem maps_w_two : ∀ a b : Entry,
    (Surface1.maps (2 : Rat)).w a b = if a = b then 1 else 0 := by
  decide +kernel

theorem applyMaps_two (P : Dec Rat) :
    applyMaps (Surface1.maps (2 : Rat)) P = P := by
  apply point_eq
  · intro s a
    simp [applyMaps, maps_u_two, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · intro s a
    simp [applyMaps, maps_v_two, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · intro s a
    simp [applyMaps, maps_w_two, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem correction_two (P : Dec Rat) :
    scalePair (fun s => (Surface1.correction s).at (2 : Rat))
      (fun s => (Surface1.correction s).inv.at (2 : Rat)) P = P := by
  apply point_eq <;> intro s a <;>
    simp [scalePair,Surface1.correction,Weight.at,Weight.inv,Weight.num,Weight.den,eval]

theorem surface_two_eq_chart (h : Rat) (hh : eval h Chart1.family.den ≠ 0) :
    Surface1.surface (2 : Rat) h = point Chart1.family h := by
  have hd : eval (2 : Rat) Lwh.family.den ≠ 0 := by
    decide +kernel
  unfold Surface1.surface
  rw [applyMaps_two,correction_two]
  apply patch_eq
  · intro s a hs
    exact fixedFactor h Lwh.family Chart1.family Lwh.family.u Chart1.family.u s a
      hd hh (Surface1.fixed_u a s hs)
  · intro s a hs
    exact fixedFactor h Lwh.family Chart1.family Lwh.family.v Chart1.family.v s a
      hd hh (Surface1.fixed_v a s hs)
  · intro s a hs
    exact fixedFactor h Lwh.family Chart1.family Lwh.family.w Chart1.family.w s a
      hd hh (Surface1.fixed_w a s hs)

end Brent.Paper2.SymmetryClassification.Chart
