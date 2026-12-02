import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Geometry.AbsoluteFullTotal

/-! Regularity of the actual reference base in the transverse hull.
Every denominator needed by the original graph and common gauge is
proved nonzero from its exact rational residue. No new domain
assumptions are added to the absolute common-total theorem. -/
namespace Brent.Paper2.Geometry.AbsoluteTotalRegular
open scoped BigOperators
open MvPowerSeries
open Nonlinear Residual RegularAt
open AbsoluteTransverseImage AbsoluteFullTotal
open RelativePivotHull (Hull)
open RelativeFrame RelativeTransport AbsoluteRawDescent
noncomputable section

def ctx : RegularAt.Context Hull K where
  emb := emb
  mark := constantCoeff
  inj := emb_injective
  unit := fun x hx => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)

theorem baseMap_mark (p : RelativeTarget.BaseRing) :
    constantCoeff (baseMap p)=constantCoeff p := by
  let q := constantCoeff p
  have hz : constantCoeff (p-C q)=0 := by simp [q]
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero baseIn_zero) baseIn_zero hz
  change constantCoeff (baseMap (p-C q))=0 at h
  rw [map_sub,map_sub] at h
  have hc : baseMap (C q)=C q :=
    (substAlgHom (hasSubst_of_constantCoeff_zero baseIn_zero)).commutes q
  rw [hc,constantCoeff_C] at h
  exact sub_eq_zero.mp h

theorem fieldMap_regular {x : RelativeTarget.K} {q : Rat}
    (h : At RelativeTarget.ctx x q) : At ctx (fieldMap x) q := by
  obtain ⟨p,hp,hm⟩ := h
  exact ⟨baseMap p,by change emb (baseMap p)=fieldMap x
                        rw [← fieldMap_base,hp],
    (baseMap_mark p).trans hm⟩

theorem nonzero {x : K} {q : Rat} (h : At ctx x q) (hq : q≠0) : x≠0 := by
  obtain ⟨p,hp,hm⟩ := h
  intro hx
  have hp0 : p=0 := ctx.inj (by rw [hp,hx,map_zero])
  apply hq
  rw [← hm,hp0,map_zero]

local notation "b" => referenceBase
local notation "b₀" => Receiving.anchorBase

theorem A_regular : At ctx b.A b₀.A := fieldMap_regular RelativeTarget.A_regular
theorem T_regular : At ctx b.T b₀.T := fieldMap_regular RelativeTarget.T_regular
theorem s_regular : At ctx b.s b₀.s := fieldMap_regular RelativeTarget.s_regular
theorem r_regular : At ctx b.r b₀.r := fieldMap_regular RelativeTarget.r_regular
theorem z_regular : At ctx b.z b₀.z := fieldMap_regular RelativeTarget.z_regular
theorem y_regular : At ctx b.y b₀.y := fieldMap_regular RelativeTarget.y_regular
theorem c_regular : At ctx b.c b₀.c := by
  rw [reference_c]
  exact fieldMap_regular RelativeTarget.c_regular

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.div
    | apply RegularAt.inv
    | decide))

theorem w_regular : At ctx b.physical.w b₀.physical.w := by
  have ha := A_regular
  have ht := T_regular
  have hz := z_regular
  have hy := y_regular
  change At ctx (4*b.A*b.T*b.y/(b.A+b.T)^2-b.z)
    (4*b₀.A*b₀.T*b₀.y/(b₀.A+b₀.T)^2-b₀.z)
  reg

theorem G_regular : At ctx (PhysicalSource.G b.physical)
    (PhysicalSource.G b₀.physical) := by
  have ha : At ctx b.physical.A b₀.physical.A := A_regular
  have ht : At ctx b.physical.T b₀.physical.T := T_regular
  have hz : At ctx b.physical.z b₀.physical.z := z_regular
  have hw := w_regular
  unfold PhysicalSource.G PhysicalSource.G0 PhysicalSource.k
  reg

theorem g1_regular : At ctx (ActualGraph.g1 b.A b.T b.z b.y)
    (ActualGraph.g1 b₀.A b₀.T b₀.z b₀.y) := by
  have ha := A_regular
  have ht := T_regular
  have hz := z_regular
  have hy := y_regular
  unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  reg

theorem gauge_open : OriginalTotal.GaugeOpen b.A b.T b.s b.r b.c := by
  exact ⟨nonzero A_regular (by decide),nonzero T_regular (by decide),
    nonzero (RegularAt.add ctx A_regular (RegularAt.one ctx)) (by decide),
    nonzero s_regular (by decide),nonzero r_regular (by decide),
    nonzero (RegularAt.add ctx s_regular r_regular) (by decide),
    nonzero (RegularAt.add ctx (RegularAt.one ctx)
      (RegularAt.mul ctx s_regular r_regular)) (by decide),
    nonzero (RegularAt.add ctx A_regular (RegularAt.pow ctx T_regular 2)) (by decide),
    nonzero c_regular (by decide)⟩

theorem graph_shift (h : Fin 4) :
    OriginalTotal.graphShift b.A b.T b.c b.z b.y h=
      OriginalTotal.shiftFromPhysical b.physical h := by
  have u := gauge_open
  apply OriginalTotal.graph_shift_binding
  · exact u.A
  · exact u.T
  · exact u.A1
  · exact nonzero (RegularAt.sub ctx A_regular T_regular) (by decide)
  · exact nonzero (RegularAt.add ctx A_regular T_regular) (by decide)
  · exact nonzero (RegularAt.add ctx T_regular (RegularAt.one ctx)) (by decide)
  · exact u.k
  · exact nonzero z_regular (by decide)
  · exact nonzero (RegularAt.add ctx z_regular (RegularAt.one ctx)) (by decide)
  · exact nonzero (RegularAt.add ctx z_regular (RegularAt.nat ctx 2)) (by decide)
  · exact nonzero y_regular (by decide)
  · exact nonzero w_regular (by decide)
  · exact nonzero (RegularAt.add ctx w_regular z_regular) (by decide)
  · exact nonzero G_regular (by decide)
  · exact u.c
  · exact nonzero g1_regular (by decide)

theorem physical_total (hr : ActualPhysicalClosure.ReceivingCompatible) :
    Cphysical 0+Cphysical 1=stack (upperTensor b) (lowerTensor b) := by
  rw [Cphysical,Cphysical,← undoReceiver_add,relative_total hr]
  exact undo_total b AbsoluteRankSeparation.graphUnit
    AbsoluteRankSeparation.graphUnit_val graph_shift

end
end Brent.Paper2.Geometry.AbsoluteTotalRegular
