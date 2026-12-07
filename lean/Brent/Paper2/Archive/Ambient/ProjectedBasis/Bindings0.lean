import Brent.Paper2.Archive.Ambient.ProjectedBasis.Values
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem outer0_00_binding (a : Fin 8) :
    outer 0 0 (pivots 0 a) = outer0_00 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_01_binding (a : Fin 8) :
    outer 1 0 (pivots 0 a) = outer0_01 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_02_binding (a : Fin 8) :
    outer 2 0 (pivots 0 a) = outer0_02 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_03_binding (a : Fin 8) :
    outer 3 0 (pivots 0 a) = outer0_03 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_04_binding (a : Fin 8) :
    outer 4 0 (pivots 0 a) = outer0_04 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_05_binding (a : Fin 8) :
    outer 5 0 (pivots 0 a) = outer0_05 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_06_binding (a : Fin 8) :
    outer 6 0 (pivots 0 a) = outer0_06 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_07_binding (a : Fin 8) :
    outer 7 0 (pivots 0 a) = outer0_07 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_08_binding (a : Fin 8) :
    outer 8 0 (pivots 0 a) = outer0_08 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_09_binding (a : Fin 8) :
    outer 9 0 (pivots 0 a) = outer0_09 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_10_binding (a : Fin 8) :
    outer 10 0 (pivots 0 a) = outer0_10 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_11_binding (a : Fin 8) :
    outer 11 0 (pivots 0 a) = outer0_11 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_12_binding (a : Fin 8) :
    outer 12 0 (pivots 0 a) = outer0_12 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_13_binding (a : Fin 8) :
    outer 13 0 (pivots 0 a) = outer0_13 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_14_binding (a : Fin 8) :
    outer 14 0 (pivots 0 a) = outer0_14 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_15_binding (a : Fin 8) :
    outer 15 0 (pivots 0 a) = outer0_15 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_16_binding (a : Fin 8) :
    outer 16 0 (pivots 0 a) = outer0_16 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_17_binding (a : Fin 8) :
    outer 17 0 (pivots 0 a) = outer0_17 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_18_binding (a : Fin 8) :
    outer 18 0 (pivots 0 a) = outer0_18 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_19_binding (a : Fin 8) :
    outer 19 0 (pivots 0 a) = outer0_19 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_20_binding (a : Fin 8) :
    outer 20 0 (pivots 0 a) = outer0_20 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_21_binding (a : Fin 8) :
    outer 21 0 (pivots 0 a) = outer0_21 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_22_binding (a : Fin 8) :
    outer 22 0 (pivots 0 a) = outer0_22 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_23_binding (a : Fin 8) :
    outer 23 0 (pivots 0 a) = outer0_23 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_24_binding (a : Fin 8) :
    outer 24 0 (pivots 0 a) = outer0_24 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_25_binding (a : Fin 8) :
    outer 25 0 (pivots 0 a) = outer0_25 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_26_binding (a : Fin 8) :
    outer 26 0 (pivots 0 a) = outer0_26 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_27_binding (a : Fin 8) :
    outer 27 0 (pivots 0 a) = outer0_27 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_28_binding (a : Fin 8) :
    outer 28 0 (pivots 0 a) = outer0_28 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_29_binding (a : Fin 8) :
    outer 29 0 (pivots 0 a) = outer0_29 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_30_binding (a : Fin 8) :
    outer 30 0 (pivots 0 a) = outer0_30 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer0_31_binding (a : Fin 8) :
    outer 31 0 (pivots 0 a) = outer0_31 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

theorem outerMode0_binding (q : Fin 32) (a : Fin 8) :
    outer q 0 (pivots 0 a) = outerMode0 q a := by
  fin_cases q
  · exact outer0_00_binding a
  · exact outer0_01_binding a
  · exact outer0_02_binding a
  · exact outer0_03_binding a
  · exact outer0_04_binding a
  · exact outer0_05_binding a
  · exact outer0_06_binding a
  · exact outer0_07_binding a
  · exact outer0_08_binding a
  · exact outer0_09_binding a
  · exact outer0_10_binding a
  · exact outer0_11_binding a
  · exact outer0_12_binding a
  · exact outer0_13_binding a
  · exact outer0_14_binding a
  · exact outer0_15_binding a
  · exact outer0_16_binding a
  · exact outer0_17_binding a
  · exact outer0_18_binding a
  · exact outer0_19_binding a
  · exact outer0_20_binding a
  · exact outer0_21_binding a
  · exact outer0_22_binding a
  · exact outer0_23_binding a
  · exact outer0_24_binding a
  · exact outer0_25_binding a
  · exact outer0_26_binding a
  · exact outer0_27_binding a
  · exact outer0_28_binding a
  · exact outer0_29_binding a
  · exact outer0_30_binding a
  · exact outer0_31_binding a

end Brent.Paper2.Archive.AmbientChart.ProjectedBasis
