import Brent.Paper2.Nonlinear.CyclicClosure

/-! The marked cyclic route only needs the left evaluated odd
remainder, not generic vanishing of both seven-coefficient charts. -/
namespace Brent.Paper2.Nonlinear.CyclicClosure
open Residual Receiving
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentChart
open RankSource (base firstRoot secondRoot)
open FinalTheoremIdentities (OneAxes one_cross)
open Receiving.ActualCrossQuotient
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _

/-- Exact left evaluation of the actual seven-coefficient remainder. -/
theorem odd_left_evaluation :
    CommutatorIdentities.odd (N 0) (N 1) Jl =
      FinalRemainder.liftSeven genericMap base gv firstRoot secondRoot
        0 chartLeft chartRight :=
  FinalRemainder.physical_lift genericMap generic_open
    OrderedCoverPhysicalUnits.actual_ccd_nonzero (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0) 0 chartLeft chartRight chart_cubic

def LeftEvaluatedZero : Prop :=
  FinalRemainder.liftSeven genericMap base gv firstRoot secondRoot
    0 chartLeft chartRight=0

/-- Only one evaluation at the actual formal marked chart is needed.
Individual generic coefficients need not vanish for this theorem. -/
theorem marked_receiving_of_one_axes_left_evaluation
    (ha : OneAxes) (ho : LeftEvaluatedZero) :
    ActualPhysicalClosure.ReceivingCompatible :=
  marked_receiving_of_one_cross_one_odd (one_cross ha)
    (odd_left_evaluation.trans ho)

theorem dimension_rank_of_one_axes_left_evaluation
    (ha : OneAxes) (ho : LeftEvaluatedZero) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (marked_receiving_of_one_axes_left_evaluation ha ho)

/-- A stronger but still one-chart-only condition implies the
necessary marked evaluation. No right chart is mentioned. -/
theorem left_evaluation_of_left_coefficients
    (h : ∀ k : Fin 7,
      FinalRemainder.coefficient base gv firstRoot secondRoot 0 k=0) :
    LeftEvaluatedZero := by
  unfold LeftEvaluatedZero FinalRemainder.liftSeven
  simp [h]

theorem dimension_rank_of_one_axes_left_coefficients
    (ha : OneAxes)
    (h : ∀ k : Fin 7,
      FinalRemainder.coefficient base gv firstRoot secondRoot 0 k=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dimension_rank_of_one_axes_left_evaluation ha
    (left_evaluation_of_left_coefficients h)

end
end Brent.Paper2.Nonlinear.CyclicClosure
