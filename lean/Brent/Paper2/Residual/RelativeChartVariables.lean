import Mathlib.RingTheory.MvPowerSeries.Basic

/-! The original reference, vertical and augmented chart variables. -/
namespace Brent.Paper2.Residual.RelativeAugmentedChart
open MvPowerSeries

abbrev Free := Fin 6 ⊕ Fin 3
abbrev Aug := Fin 173
abbrev Vars := Free ⊕ Aug
abbrev PS := MvPowerSeries Vars Rat

end Brent.Paper2.Residual.RelativeAugmentedChart
