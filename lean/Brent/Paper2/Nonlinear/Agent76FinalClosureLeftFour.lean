import Brent.Paper2.Nonlinear.Agent67ReducedOddRank
import Brent.Paper2.Nonlinear.Agent61BoundaryClosureIntegration
import Brent.Paper2.Nonlinear.Agent66CompletionSingleAxis

/-! Integrate the new left-supported rank certificate with the
physical boundary cancellation and the marked weighted cyclicity.
Neither ruling closure nor the right odd chart remains a premise. -/
namespace Brent.Paper2.Nonlinear.Agent76FinalClosure
open Agent67ReducedOddRank
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent44OddClosure (vector)
open Receiving Residual
noncomputable section
local instance : DecidableEq K := Classical.decEq _
set_option maxHeartbeats 0

def leftCoeff := Agent29FinalRemainder.coefficient base
  (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot 0

/-- Decode the four extra columns, preserving the actual interleaved
chart order and the four-by-four lower parity block. -/
theorem extra0_binding : project vector (extra 0)=leftCoeff 3 7 7 := by
  change vector (Agent32OddInterior.column 1 0 3 15)=_
  exact Agent44OddClosure.vector_entry 1 0 3 15

theorem extra1_binding : project vector (extra 1)=leftCoeff 4 7 7 := by
  change vector (Agent32OddInterior.column 1 0 4 15)=_
  exact Agent44OddClosure.vector_entry 1 0 4 15

theorem extra2_binding : project vector (extra 2)=leftCoeff 6 7 6 := by
  change vector (Agent32OddInterior.column 1 0 6 14)=_
  exact Agent44OddClosure.vector_entry 1 0 6 14

theorem extra3_binding : project vector (extra 3)=leftCoeff 6 7 7 := by
  change vector (Agent32OddInterior.column 1 0 6 15)=_
  exact Agent44OddClosure.vector_entry 1 0 6 15

def FourPhysical : Prop :=
  leftCoeff 3 7 7=0 ∧ leftCoeff 4 7 7=0 ∧
  leftCoeff 6 7 6=0 ∧ leftCoeff 6 7 7=0

theorem fourPhysical_iff : FourPhysical ↔ FourCoordinates := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i
    · exact extra0_binding.trans h0
    · exact extra1_binding.trans h1
    · exact extra2_binding.trans h2
    · exact extra3_binding.trans h3
  · intro h
    exact ⟨extra0_binding.symm.trans (h 0),
      extra1_binding.symm.trans (h 1),extra2_binding.symm.trans (h 2),
      extra3_binding.symm.trans (h 3)⟩

theorem singleAxis_of_cross (hx : Agent33MarkedDescentChart.CrossZeros) :
    Agent66Completion.SingleAxis := hx.1 0 0

/-- Only the full actual cross closure and four explicitly decoded
left-chart scalar identities are needed on this alternative route.
No independent axis, finite-boundary, cubic-ruling, or quadratic-
ruling assumptions are retained. -/
theorem dimension_rank_of_cross_four_physical
    (hx : Agent33MarkedDescentChart.CrossZeros) (h : FourPhysical) :
    ringKrullDim Residual.DPS48LocalRing=151 ∧ Residual.actualJacobian.rank=2153 := by
  have hb : LeftBoundaryRows := fun i _ =>
    Agent61BoundaryClosure.boundary_rows_of_left hx.1 i
  have hl := marked_left_of_four hx hb (fourPhysical_iff.mp h)
  exact Agent66Completion.dimension_rank_of_single_axis_left_rows
    (singleAxis_of_cross hx) hl

end
end Brent.Paper2.Nonlinear.Agent76FinalClosure
