import Brent.Paper2.Nonlinear.SourceTangentWeightedBinding
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraph
import Brent.Paper2.Nonlinear.MarkedDescentChart

/-! Actual characteristic-zero weighted source identity. Reuse the
existing exact physical coefficient certificate and discharge the graph
denominator on the original generic field. No new coefficient table or
trusted external proof oracle is introduced. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero

open PhysicalSource GraphReflection DonorDivisionBoundary
open Brent.Paper2.Nonlinear.SourceAlternating (cgDen)

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

theorem weighted_denominator_normalization (b : Base F) :
    xN b = -cgDen b := by
  simp [xN, BN, cgDen] <;> ring

noncomputable section

open Brent.Paper2.Nonlinear.RankSource (K base)
local instance : DecidableEq K := Classical.decEq _

/-- The denominator is a product of the original graph-open scalars.
No nonvanishing of the eta numerator is needed. -/
theorem actual_weighted_graph_denominator : cgDen base.physical ≠ 0 := by
  obtain ⟨u, hm, hp, _, _⟩ :=
    Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits.graph_open 0
  unfold cgDen
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero u.w hm) hp) u.wz) u.z2

theorem actual_weighted_xN : xN base.physical ≠ 0 := by
  rw [weighted_denominator_normalization]
  exact neg_ne_zero.mpr actual_weighted_graph_denominator

/-- All sixteen original weighted source entries on the actual field,
with all regularity conditions supplied by the existing source open. -/
theorem publication_weighted_source :
    weighted base.physical = sparseWeighted base.physical :=
  weighted_binding base.physical
    (Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits.graph_open 0).physical
    actual_weighted_xN

end

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
