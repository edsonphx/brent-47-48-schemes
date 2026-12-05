import Brent.Paper2.Vectrix.Rank.AgarwalReplacement.Data

namespace Brent.Paper2.Vectrix.Rank.AgarwalReplacement
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem product_8_0 : ∀ b c : MatEntry,
    evalTail point vector8 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_8_1 : ∀ b c : MatEntry,
    evalTail point vector8 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_8_2 : ∀ b c : MatEntry,
    evalTail point vector8 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_8_3 : ∀ b c : MatEntry,
    evalTail point vector8 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_8_4 : ∀ b c : MatEntry,
    evalTail point vector8 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_8_5 : ∀ b c : MatEntry,
    evalTail point vector8 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_8_6 : ∀ b c : MatEntry,
    evalTail point vector8 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_8_7 : ∀ b c : MatEntry,
    evalTail point vector8 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_8_8 : ∀ b c : MatEntry,
    evalTail point vector8 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_8_9 : ∀ b c : MatEntry,
    evalTail point vector8 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_8_10 : ∀ b c : MatEntry,
    evalTail point vector8 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_8_11 : ∀ b c : MatEntry,
    evalTail point vector8 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_8_12 : ∀ b c : MatEntry,
    evalTail point vector8 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_8_13 : ∀ b c : MatEntry,
    evalTail point vector8 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_8_14 : ∀ b c : MatEntry,
    evalTail point vector8 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_8_15 : ∀ b c : MatEntry,
    evalTail point vector8 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_8 (e : E48) : evalTail point vector8 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_8_0 b c
  · exact product_8_1 b c
  · exact product_8_2 b c
  · exact product_8_3 b c
  · exact product_8_4 b c
  · exact product_8_5 b c
  · exact product_8_6 b c
  · exact product_8_7 b c
  · exact product_8_8 b c
  · exact product_8_9 b c
  · exact product_8_10 b c
  · exact product_8_11 b c
  · exact product_8_12 b c
  · exact product_8_13 b c
  · exact product_8_14 b c
  · exact product_8_15 b c

private theorem product_9_0 : ∀ b c : MatEntry,
    evalTail point vector9 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_9_1 : ∀ b c : MatEntry,
    evalTail point vector9 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_9_2 : ∀ b c : MatEntry,
    evalTail point vector9 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_9_3 : ∀ b c : MatEntry,
    evalTail point vector9 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_9_4 : ∀ b c : MatEntry,
    evalTail point vector9 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_9_5 : ∀ b c : MatEntry,
    evalTail point vector9 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_9_6 : ∀ b c : MatEntry,
    evalTail point vector9 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_9_7 : ∀ b c : MatEntry,
    evalTail point vector9 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_9_8 : ∀ b c : MatEntry,
    evalTail point vector9 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_9_9 : ∀ b c : MatEntry,
    evalTail point vector9 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_9_10 : ∀ b c : MatEntry,
    evalTail point vector9 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_9_11 : ∀ b c : MatEntry,
    evalTail point vector9 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_9_12 : ∀ b c : MatEntry,
    evalTail point vector9 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_9_13 : ∀ b c : MatEntry,
    evalTail point vector9 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_9_14 : ∀ b c : MatEntry,
    evalTail point vector9 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_9_15 : ∀ b c : MatEntry,
    evalTail point vector9 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_9 (e : E48) : evalTail point vector9 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_9_0 b c
  · exact product_9_1 b c
  · exact product_9_2 b c
  · exact product_9_3 b c
  · exact product_9_4 b c
  · exact product_9_5 b c
  · exact product_9_6 b c
  · exact product_9_7 b c
  · exact product_9_8 b c
  · exact product_9_9 b c
  · exact product_9_10 b c
  · exact product_9_11 b c
  · exact product_9_12 b c
  · exact product_9_13 b c
  · exact product_9_14 b c
  · exact product_9_15 b c


end Brent.Paper2.Vectrix.Rank.AgarwalReplacement
