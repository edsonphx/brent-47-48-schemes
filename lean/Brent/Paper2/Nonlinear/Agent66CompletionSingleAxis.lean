import Brent.Paper2.Nonlinear.Agent66CompletionAlternative
import Brent.Paper2.Nonlinear.Agent47RootSwapTransport

/-! Integrate the one-family weighted-cyclic route with the exact
ordered-root field transport. No separate right-axis proof and no
full 448-entry odd kernel are required on this marked route. -/
namespace Brent.Paper2.Nonlinear.Agent66Completion
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentChart
open Agent47RootSwapTransport
open Receiving.ActualCrossReduction
open Agent27RankSource (base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq GenericField := Classical.decEq _
local instance : DecidableEq Extension := Classical.decEq _

/-- The first odd slice alone suffices for the marked cyclic route. -/
def SingleAxis : Prop :=
  leftMatrix base ActualGenericCrossClosure.v firstRoot secondRoot 0 0=0

/-- The root swap acts on the fixed physical source; the second
odd slice is not an input of this argument. -/
theorem swapped_first_axis (ha : SingleAxis) :
    leftMatrix base ActualGenericCrossClosure.v secondRoot firstRoot 0 0=0 := by
  have hz := congrArg (fun M : Matrix (Fin 8) (Fin 8) GenericField =>
    M.map swapMap) ha
  change (leftMatrix base ActualGenericCrossClosure.v firstRoot secondRoot 0 0).map
    swapMap=(0 : Matrix (Fin 8) (Fin 8) GenericField).map swapMap at hz
  rw [leftMatrix_map,swapMap_base,swapMap_first,swapMap_second,
    Matrix.map_zero,swapMap_input] at hz
  have he := leftMatrix_map genericMap base ActualGenericCrossClosure.v
    secondRoot firstRoot 0 0
  rw [generic_base_binding,generic_second_binding,generic_first_binding,hz] at he
  ext i j
  apply genericMap.injective
  simpa only [map_zero,Matrix.zero_apply] using congrFun (congrFun he i) j

theorem one_axes_of_single (ha : SingleAxis) : Agent46FinalTheorem.OneAxes :=
  Agent46FinalTheorem.one_axes_of_ordered_left ha (swapped_first_axis ha)

/-- Exact marked compatibility from just one generic axis and the
actual left-chart odd evaluation. Neither a right odd evaluation
nor a full generic cross or odd vanishing premise is used. -/
theorem receiving_of_single_axis_left_evaluation (ha : SingleAxis)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    Residual.ActualPhysicalClosure.ReceivingCompatible :=
  Agent48SingleOdd.marked_receiving_of_single_odd
    (Agent46FinalTheorem.one_cross (one_axes_of_single ha)) ho

theorem dimension_rank_of_single_axis_left_evaluation (ha : SingleAxis)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (receiving_of_single_axis_left_evaluation ha ho)

theorem dimension_rank_of_single_axis_left_rows (ha : SingleAxis)
    (ho : Agent48SingleOdd.LeftOddRows) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dimension_rank_of_single_axis_left_evaluation ha
    (Agent48SingleOdd.odd_left_of_rows ho)

end
end Brent.Paper2.Nonlinear.Agent66Completion
