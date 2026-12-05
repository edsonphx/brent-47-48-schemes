import Brent.Paper2.Vectrix.Rank.AgarwalReplacement.Data

namespace Brent.Paper2.Vectrix.Rank.AgarwalReplacement
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem product_2_0 : ∀ b c : MatEntry,
    evalTail point vector2 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_2_1 : ∀ b c : MatEntry,
    evalTail point vector2 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_2_2 : ∀ b c : MatEntry,
    evalTail point vector2 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_2_3 : ∀ b c : MatEntry,
    evalTail point vector2 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_2_4 : ∀ b c : MatEntry,
    evalTail point vector2 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_2_5 : ∀ b c : MatEntry,
    evalTail point vector2 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_2_6 : ∀ b c : MatEntry,
    evalTail point vector2 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_2_7 : ∀ b c : MatEntry,
    evalTail point vector2 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_2_8 : ∀ b c : MatEntry,
    evalTail point vector2 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_2_9 : ∀ b c : MatEntry,
    evalTail point vector2 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_2_10 : ∀ b c : MatEntry,
    evalTail point vector2 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_2_11 : ∀ b c : MatEntry,
    evalTail point vector2 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_2_12 : ∀ b c : MatEntry,
    evalTail point vector2 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_2_13 : ∀ b c : MatEntry,
    evalTail point vector2 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_2_14 : ∀ b c : MatEntry,
    evalTail point vector2 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_2_15 : ∀ b c : MatEntry,
    evalTail point vector2 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_2 (e : E48) : evalTail point vector2 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_2_0 b c
  · exact product_2_1 b c
  · exact product_2_2 b c
  · exact product_2_3 b c
  · exact product_2_4 b c
  · exact product_2_5 b c
  · exact product_2_6 b c
  · exact product_2_7 b c
  · exact product_2_8 b c
  · exact product_2_9 b c
  · exact product_2_10 b c
  · exact product_2_11 b c
  · exact product_2_12 b c
  · exact product_2_13 b c
  · exact product_2_14 b c
  · exact product_2_15 b c

private theorem product_3_0 : ∀ b c : MatEntry,
    evalTail point vector3 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_3_1 : ∀ b c : MatEntry,
    evalTail point vector3 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_3_2 : ∀ b c : MatEntry,
    evalTail point vector3 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_3_3 : ∀ b c : MatEntry,
    evalTail point vector3 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_3_4 : ∀ b c : MatEntry,
    evalTail point vector3 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_3_5 : ∀ b c : MatEntry,
    evalTail point vector3 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_3_6 : ∀ b c : MatEntry,
    evalTail point vector3 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_3_7 : ∀ b c : MatEntry,
    evalTail point vector3 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_3_8 : ∀ b c : MatEntry,
    evalTail point vector3 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_3_9 : ∀ b c : MatEntry,
    evalTail point vector3 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_3_10 : ∀ b c : MatEntry,
    evalTail point vector3 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_3_11 : ∀ b c : MatEntry,
    evalTail point vector3 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_3_12 : ∀ b c : MatEntry,
    evalTail point vector3 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_3_13 : ∀ b c : MatEntry,
    evalTail point vector3 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_3_14 : ∀ b c : MatEntry,
    evalTail point vector3 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_3_15 : ∀ b c : MatEntry,
    evalTail point vector3 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_3 (e : E48) : evalTail point vector3 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_3_0 b c
  · exact product_3_1 b c
  · exact product_3_2 b c
  · exact product_3_3 b c
  · exact product_3_4 b c
  · exact product_3_5 b c
  · exact product_3_6 b c
  · exact product_3_7 b c
  · exact product_3_8 b c
  · exact product_3_9 b c
  · exact product_3_10 b c
  · exact product_3_11 b c
  · exact product_3_12 b c
  · exact product_3_13 b c
  · exact product_3_14 b c
  · exact product_3_15 b c


end Brent.Paper2.Vectrix.Rank.AgarwalReplacement
