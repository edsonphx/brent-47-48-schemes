import Brent.Paper2.Vectrix.Rank.AgarwalReplacement.Data

namespace Brent.Paper2.Vectrix.Rank.AgarwalReplacement
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem product_4_0 : ∀ b c : MatEntry,
    evalTail point vector4 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_4_1 : ∀ b c : MatEntry,
    evalTail point vector4 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_4_2 : ∀ b c : MatEntry,
    evalTail point vector4 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_4_3 : ∀ b c : MatEntry,
    evalTail point vector4 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_4_4 : ∀ b c : MatEntry,
    evalTail point vector4 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_4_5 : ∀ b c : MatEntry,
    evalTail point vector4 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_4_6 : ∀ b c : MatEntry,
    evalTail point vector4 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_4_7 : ∀ b c : MatEntry,
    evalTail point vector4 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_4_8 : ∀ b c : MatEntry,
    evalTail point vector4 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_4_9 : ∀ b c : MatEntry,
    evalTail point vector4 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_4_10 : ∀ b c : MatEntry,
    evalTail point vector4 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_4_11 : ∀ b c : MatEntry,
    evalTail point vector4 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_4_12 : ∀ b c : MatEntry,
    evalTail point vector4 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_4_13 : ∀ b c : MatEntry,
    evalTail point vector4 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_4_14 : ∀ b c : MatEntry,
    evalTail point vector4 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_4_15 : ∀ b c : MatEntry,
    evalTail point vector4 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_4 (e : E48) : evalTail point vector4 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_4_0 b c
  · exact product_4_1 b c
  · exact product_4_2 b c
  · exact product_4_3 b c
  · exact product_4_4 b c
  · exact product_4_5 b c
  · exact product_4_6 b c
  · exact product_4_7 b c
  · exact product_4_8 b c
  · exact product_4_9 b c
  · exact product_4_10 b c
  · exact product_4_11 b c
  · exact product_4_12 b c
  · exact product_4_13 b c
  · exact product_4_14 b c
  · exact product_4_15 b c

private theorem product_5_0 : ∀ b c : MatEntry,
    evalTail point vector5 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_5_1 : ∀ b c : MatEntry,
    evalTail point vector5 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_5_2 : ∀ b c : MatEntry,
    evalTail point vector5 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_5_3 : ∀ b c : MatEntry,
    evalTail point vector5 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_5_4 : ∀ b c : MatEntry,
    evalTail point vector5 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_5_5 : ∀ b c : MatEntry,
    evalTail point vector5 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_5_6 : ∀ b c : MatEntry,
    evalTail point vector5 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_5_7 : ∀ b c : MatEntry,
    evalTail point vector5 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_5_8 : ∀ b c : MatEntry,
    evalTail point vector5 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_5_9 : ∀ b c : MatEntry,
    evalTail point vector5 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_5_10 : ∀ b c : MatEntry,
    evalTail point vector5 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_5_11 : ∀ b c : MatEntry,
    evalTail point vector5 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_5_12 : ∀ b c : MatEntry,
    evalTail point vector5 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_5_13 : ∀ b c : MatEntry,
    evalTail point vector5 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_5_14 : ∀ b c : MatEntry,
    evalTail point vector5 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_5_15 : ∀ b c : MatEntry,
    evalTail point vector5 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_5 (e : E48) : evalTail point vector5 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_5_0 b c
  · exact product_5_1 b c
  · exact product_5_2 b c
  · exact product_5_3 b c
  · exact product_5_4 b c
  · exact product_5_5 b c
  · exact product_5_6 b c
  · exact product_5_7 b c
  · exact product_5_8 b c
  · exact product_5_9 b c
  · exact product_5_10 b c
  · exact product_5_11 b c
  · exact product_5_12 b c
  · exact product_5_13 b c
  · exact product_5_14 b c
  · exact product_5_15 b c


end Brent.Paper2.Vectrix.Rank.AgarwalReplacement
