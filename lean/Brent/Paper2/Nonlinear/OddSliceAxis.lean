import Brent.Paper2.Nonlinear.WeightedCyclicCompletionSingleAxis

/-! The ordered-root axis argument applies to either original odd slice.
The same fixed-source root swap and the same 128-column characteristic-zero
rank certificate recover its complete marked left cross equation. -/
namespace Brent.Paper2.Nonlinear.WeightedCyclicCompletion
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentPencils MarkedDescentChart
open RootSwapTransport
open Residual Receiving PhysicalReference
open Receiving.ActualCrossQuotient Receiving.ActualCrossReduction
open Receiving.ActualGenericCrossRows
open Receiving.CrossBoundary (column)
open CrossProjectorBinding (vec offBlock)
open RankSource (base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq GenericField := Classical.decEq _
local instance : DecidableEq Extension := Classical.decEq _

/-- The original left pure-axis equation for the selected physical odd slice. -/
def OddAxis (h : Fin 2) : Prop :=
  leftMatrix base ActualGenericCrossClosure.v firstRoot secondRoot h 0=0

theorem swapped_odd_axis (h : Fin 2) (ha : OddAxis h) :
    leftMatrix base ActualGenericCrossClosure.v secondRoot firstRoot h 0=0 := by
  have hz := congrArg (fun M : Matrix (Fin 8) (Fin 8) GenericField =>
    M.map swapMap) ha
  change (leftMatrix base ActualGenericCrossClosure.v firstRoot secondRoot h 0).map
    swapMap=(0 : Matrix (Fin 8) (Fin 8) GenericField).map swapMap at hz
  rw [leftMatrix_map,swapMap_base,swapMap_first,swapMap_second,
    Matrix.map_zero,swapMap_input] at hz
  have he := leftMatrix_map genericMap base ActualGenericCrossClosure.v
    secondRoot firstRoot h 0
  rw [generic_base_binding,generic_second_binding,generic_first_binding,hz] at he
  ext i j
  apply genericMap.injective
  simpa only [map_zero,Matrix.zero_apply] using congrFun (congrFun he i) j

theorem right_axis_of_odd_axis (h : Fin 2) (ha : OddAxis h) :
    rightMatrix base ActualGenericCrossClosure.v firstRoot secondRoot h 1=0 := by
  rw [CrossCommonPivotSwap.right_axis_is_swapped_left generic_open
    OrderedCoverPhysicalUnits.actual_ccd_nonzero h]
  exact swapped_odd_axis h ha

theorem odd_axis_entry (h : Fin 2) (ha : OddAxis h) (g : Fin 2) (i : Fin 32) :
    actualVector base ActualGenericCrossClosure.v firstRoot secondRoot h g
      (GenericCrossRank128.axisColumn i)=0 := by
  have hl : leftMatrix base ActualGenericCrossClosure.v firstRoot secondRoot h 0=0 := ha
  have hr := right_axis_of_odd_axis h ha
  by_cases hi : i.val<16
  · let e : Fin 16 := ⟨i.val,hi⟩
    have eq : GenericCrossRank128.axisColumn i=column 0 0 e := by
      apply Fin.ext
      simp [GenericCrossRank128.axisColumn,column,e,hi]
    rw [eq,actualVector,pack_at]
    simp [coefficients,hl,vec,offBlock,CrossProjectorBinding.blockAt8]
  · let e : Fin 16 := ⟨i.val-16,by have ht := i.isLt; omega⟩
    have eq : GenericCrossRank128.axisColumn i=column 1 1 e := by
      apply Fin.ext
      have ht := i.isLt
      simp [GenericCrossRank128.axisColumn,column,e,hi] <;> omega
    rw [eq,actualVector,pack_at]
    simp [coefficients,hr,vec,offBlock,CrossProjectorBinding.blockAt8]

theorem odd_vector_zero_of_axis (h : Fin 2) (ha : OddAxis h) (g : Fin 2) :
    actualVector base ActualGenericCrossClosure.v firstRoot secondRoot h g=0 := by
  apply GenericCrossRank128.actual_kernel g
  · intro i
    rw [ActualGenericCrossClosure.source_same,ActualGenericCrossClosure.left_root_same,
      ActualGenericCrossClosure.right_root_same]
    exact interior_divisibility (OrderedCoverPhysicalUnits.actual_openChart 0 0)
      OrderedCoverPhysicalUnits.actual_ccd_nonzero (OrderedCoverPhysicalUnits.receiver_reference 0)
      (OrderedCoverPhysicalUnits.omega_nonzero 0) h g i
  · exact odd_axis_entry h ha g

theorem odd_left_zero_of_axis (h : Fin 2) (ha : OddAxis h) (k : Fin 5) :
    leftMatrix base gv firstRoot secondRoot h k=0 := by
  have hz := zero_of_packed (OrderedCoverPhysicalUnits.actual_openChart 0 0) h
    (odd_vector_zero_of_axis h ha) 0 k
  simpa [coefficients,ActualGenericCrossClosure.v,gv] using hz

/-- The selected physical odd numerator satisfies the marked left cross
equation once its original generic pure-axis coefficient vanishes. -/
theorem marked_cross_of_odd_axis (h : Fin 2) (ha : OddAxis h) :
    CommutatorIdentities.cross Hm Jl (N h)=0 := by
  have he := left_lift genericMap generic_open OrderedCoverPhysicalUnits.actual_ccd_nonzero
    (OrderedCoverPhysicalUnits.receiver_reference 0) (OrderedCoverPhysicalUnits.omega_nonzero 0)
    h chartLeft chartRight chart_cubic
  change CommutatorIdentities.cross Hm Jl (N h)=_ at he
  rw [he]
  simp [liftFive,odd_left_zero_of_axis h ha]

end
end Brent.Paper2.Nonlinear.WeightedCyclicCompletion
