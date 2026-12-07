import Brent.Paper2.Nonlinear.RegularAt
import Brent.Paper2.Nonlinear.ReceivingAnchorData
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.NormNum
import Brent.Formal.PowerSeriesDimension

/-! The original six reference coordinates and their regular graph modulus,
independently of the relative pivot chart. -/
namespace Brent.Paper2.Residual.RelativeTarget
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open Receiving (GraphBase)

abbrev BaseRing := MvPowerSeries (Fin 6) Rat
abbrev K := FractionRing BaseRing

noncomputable def ctx : Context BaseRing K where
  emb := algebraMap BaseRing K
  mark := constantCoeff
  inj := IsFractionRing.injective BaseRing K
  unit := fun x hx => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)

def baseMark : Fin 6 → Rat := ![3,5,6,3,-6,-5/2]

noncomputable def baseSeries (i : Fin 6) : BaseRing := C (baseMark i)+X i
noncomputable def base : GraphBase K :=
  ⟨ctx.emb (baseSeries 0),ctx.emb (baseSeries 1),
    ctx.emb (baseSeries 2),ctx.emb (baseSeries 3),
    ctx.emb (baseSeries 4),ctx.emb (baseSeries 5)⟩

theorem base_regular (i : Fin 6) : At ctx (ctx.emb (baseSeries i)) (baseMark i) :=
  ⟨baseSeries i,rfl,by simp [ctx,baseSeries]⟩

-- Only closed rational nonzero goals are decided by this tactic.
-- All regularity goals are derived by the ring and unit rules.
local macro "regular_scalar" : tactic =>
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

theorem A_regular : At ctx base.A Receiving.anchorBase.A := base_regular 0
theorem T_regular : At ctx base.T Receiving.anchorBase.T := base_regular 1
theorem s_regular : At ctx base.s Receiving.anchorBase.s := base_regular 2
theorem r_regular : At ctx base.r Receiving.anchorBase.r := base_regular 3
theorem z_regular : At ctx base.z Receiving.anchorBase.z := base_regular 4
theorem y_regular : At ctx base.y Receiving.anchorBase.y := base_regular 5

theorem w_regular :
    At ctx base.physical.w Receiving.anchorBase.physical.w := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  change At ctx (4*base.A*base.T*base.y/(base.A+base.T)^2-base.z)
    (4*Receiving.anchorBase.A*Receiving.anchorBase.T*Receiving.anchorBase.y/
      (Receiving.anchorBase.A+Receiving.anchorBase.T)^2-Receiving.anchorBase.z)
  regular_scalar <;> norm_num [Receiving.anchorBase]

theorem c_regular : At ctx base.c Receiving.anchorBase.c := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  unfold GraphBase.c ActualGraph.cgraph ActualGraph.g0 ActualGraph.g1
    ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar <;> norm_num [Receiving.anchorBase]

end Brent.Paper2.Residual.RelativeTarget
