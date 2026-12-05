import Brent.Paper2.Vectrix.Rank.AgarwalReplacement.Data

namespace Brent.Paper2.Vectrix.Rank.AgarwalReplacement
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem product_6_0 : ∀ b c : MatEntry,
    evalTail point vector6 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_6_1 : ∀ b c : MatEntry,
    evalTail point vector6 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_6_2 : ∀ b c : MatEntry,
    evalTail point vector6 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_6_3 : ∀ b c : MatEntry,
    evalTail point vector6 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_6_4 : ∀ b c : MatEntry,
    evalTail point vector6 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_6_5 : ∀ b c : MatEntry,
    evalTail point vector6 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_6_6 : ∀ b c : MatEntry,
    evalTail point vector6 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_6_7 : ∀ b c : MatEntry,
    evalTail point vector6 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_6_8 : ∀ b c : MatEntry,
    evalTail point vector6 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_6_9 : ∀ b c : MatEntry,
    evalTail point vector6 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_6_10 : ∀ b c : MatEntry,
    evalTail point vector6 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_6_11 : ∀ b c : MatEntry,
    evalTail point vector6 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_6_12 : ∀ b c : MatEntry,
    evalTail point vector6 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_6_13 : ∀ b c : MatEntry,
    evalTail point vector6 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_6_14 : ∀ b c : MatEntry,
    evalTail point vector6 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_6_15 : ∀ b c : MatEntry,
    evalTail point vector6 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_6 (e : E48) : evalTail point vector6 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_6_0 b c
  · exact product_6_1 b c
  · exact product_6_2 b c
  · exact product_6_3 b c
  · exact product_6_4 b c
  · exact product_6_5 b c
  · exact product_6_6 b c
  · exact product_6_7 b c
  · exact product_6_8 b c
  · exact product_6_9 b c
  · exact product_6_10 b c
  · exact product_6_11 b c
  · exact product_6_12 b c
  · exact product_6_13 b c
  · exact product_6_14 b c
  · exact product_6_15 b c

private theorem product_7_0 : ∀ b c : MatEntry,
    evalTail point vector7 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_7_1 : ∀ b c : MatEntry,
    evalTail point vector7 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_7_2 : ∀ b c : MatEntry,
    evalTail point vector7 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_7_3 : ∀ b c : MatEntry,
    evalTail point vector7 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_7_4 : ∀ b c : MatEntry,
    evalTail point vector7 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_7_5 : ∀ b c : MatEntry,
    evalTail point vector7 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_7_6 : ∀ b c : MatEntry,
    evalTail point vector7 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_7_7 : ∀ b c : MatEntry,
    evalTail point vector7 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_7_8 : ∀ b c : MatEntry,
    evalTail point vector7 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_7_9 : ∀ b c : MatEntry,
    evalTail point vector7 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_7_10 : ∀ b c : MatEntry,
    evalTail point vector7 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_7_11 : ∀ b c : MatEntry,
    evalTail point vector7 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_7_12 : ∀ b c : MatEntry,
    evalTail point vector7 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_7_13 : ∀ b c : MatEntry,
    evalTail point vector7 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_7_14 : ∀ b c : MatEntry,
    evalTail point vector7 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_7_15 : ∀ b c : MatEntry,
    evalTail point vector7 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_7 (e : E48) : evalTail point vector7 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_7_0 b c
  · exact product_7_1 b c
  · exact product_7_2 b c
  · exact product_7_3 b c
  · exact product_7_4 b c
  · exact product_7_5 b c
  · exact product_7_6 b c
  · exact product_7_7 b c
  · exact product_7_8 b c
  · exact product_7_9 b c
  · exact product_7_10 b c
  · exact product_7_11 b c
  · exact product_7_12 b c
  · exact product_7_13 b c
  · exact product_7_14 b c
  · exact product_7_15 b c


end Brent.Paper2.Vectrix.Rank.AgarwalReplacement
