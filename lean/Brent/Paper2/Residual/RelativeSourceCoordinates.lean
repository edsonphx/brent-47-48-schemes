import Brent.Paper2.Residual.RelativeChartVariables
import Brent.Paper2.Residual.RelativeBaseCoordinates
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! The original nine-variable source ring, its fraction field and marked
context, together with the original reference-coordinate substitution. -/
namespace Brent.Paper2.Residual.RelativeSourceSubstitution
open MvPowerSeries Nonlinear RegularAt
open RelativeAugmentedChart (Free)

abbrev Source := MvPowerSeries Free Rat
abbrev K := FractionRing Source

noncomputable def ctx : Context Source K where
  emb := algebraMap Source K
  mark := constantCoeff
  inj := IsFractionRing.injective Source K
  unit := fun x hx => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)

/-- The original fraction field has characteristic zero because its
source embeds injectively and its residue is rational. -/
instance sourceFieldCharZero : CharZero K where
  cast_injective n m h := by
    have he : ctx.emb (n : Source) = ctx.emb (m : Source) := by
      simpa only [map_natCast] using h
    have hs := ctx.inj he
    have hq := congrArg ctx.mark hs
    simpa only [map_natCast, Nat.cast_inj] using hq

noncomputable def baseIn (i : Fin 6) : Source := X (Sum.inl i)
theorem baseIn_zero (i : Fin 6) : constantCoeff (baseIn i)=0 := constantCoeff_X _

noncomputable def baseMap : RelativeTarget.BaseRing →+* Source :=
  (substAlgHom (hasSubst_of_constantCoeff_zero baseIn_zero)).toRingHom

end Brent.Paper2.Residual.RelativeSourceSubstitution
