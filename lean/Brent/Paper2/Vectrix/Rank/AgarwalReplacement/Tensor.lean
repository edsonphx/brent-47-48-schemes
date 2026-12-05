import Brent.Paper2.Vectrix.Rank.AgarwalReplacement.Data

namespace Brent.Paper2.Vectrix.Rank.AgarwalReplacement
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tensor_0 : ∀ b c : MatEntry,
    point.entry (0,0) b c =
      1024 * matrixMultiplicationEntry Int (0,0) b c := by
  decide +kernel

private theorem tensor_1 : ∀ b c : MatEntry,
    point.entry (0,1) b c =
      1024 * matrixMultiplicationEntry Int (0,1) b c := by
  decide +kernel

private theorem tensor_2 : ∀ b c : MatEntry,
    point.entry (0,2) b c =
      1024 * matrixMultiplicationEntry Int (0,2) b c := by
  decide +kernel

private theorem tensor_3 : ∀ b c : MatEntry,
    point.entry (0,3) b c =
      1024 * matrixMultiplicationEntry Int (0,3) b c := by
  decide +kernel

private theorem tensor_4 : ∀ b c : MatEntry,
    point.entry (1,0) b c =
      1024 * matrixMultiplicationEntry Int (1,0) b c := by
  decide +kernel

private theorem tensor_5 : ∀ b c : MatEntry,
    point.entry (1,1) b c =
      1024 * matrixMultiplicationEntry Int (1,1) b c := by
  decide +kernel

private theorem tensor_6 : ∀ b c : MatEntry,
    point.entry (1,2) b c =
      1024 * matrixMultiplicationEntry Int (1,2) b c := by
  decide +kernel

private theorem tensor_7 : ∀ b c : MatEntry,
    point.entry (1,3) b c =
      1024 * matrixMultiplicationEntry Int (1,3) b c := by
  decide +kernel

private theorem tensor_8 : ∀ b c : MatEntry,
    point.entry (2,0) b c =
      1024 * matrixMultiplicationEntry Int (2,0) b c := by
  decide +kernel

private theorem tensor_9 : ∀ b c : MatEntry,
    point.entry (2,1) b c =
      1024 * matrixMultiplicationEntry Int (2,1) b c := by
  decide +kernel

private theorem tensor_10 : ∀ b c : MatEntry,
    point.entry (2,2) b c =
      1024 * matrixMultiplicationEntry Int (2,2) b c := by
  decide +kernel

private theorem tensor_11 : ∀ b c : MatEntry,
    point.entry (2,3) b c =
      1024 * matrixMultiplicationEntry Int (2,3) b c := by
  decide +kernel

private theorem tensor_12 : ∀ b c : MatEntry,
    point.entry (3,0) b c =
      1024 * matrixMultiplicationEntry Int (3,0) b c := by
  decide +kernel

private theorem tensor_13 : ∀ b c : MatEntry,
    point.entry (3,1) b c =
      1024 * matrixMultiplicationEntry Int (3,1) b c := by
  decide +kernel

private theorem tensor_14 : ∀ b c : MatEntry,
    point.entry (3,2) b c =
      1024 * matrixMultiplicationEntry Int (3,2) b c := by
  decide +kernel

private theorem tensor_15 : ∀ b c : MatEntry,
    point.entry (3,3) b c =
      1024 * matrixMultiplicationEntry Int (3,3) b c := by
  decide +kernel

theorem tensor_exact (a b c : MatEntry) :
    point.entry a b c = 1024 * matrixMultiplicationEntry Int a b c := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j
  · exact tensor_0 b c
  · exact tensor_1 b c
  · exact tensor_2 b c
  · exact tensor_3 b c
  · exact tensor_4 b c
  · exact tensor_5 b c
  · exact tensor_6 b c
  · exact tensor_7 b c
  · exact tensor_8 b c
  · exact tensor_9 b c
  · exact tensor_10 b c
  · exact tensor_11 b c
  · exact tensor_12 b c
  · exact tensor_13 b c
  · exact tensor_14 b c
  · exact tensor_15 b c

end Brent.Paper2.Vectrix.Rank.AgarwalReplacement
