import Brent.Paper2.Vectrix.Rank.AgarwalReplacement.Data

namespace Brent.Paper2.Vectrix.Rank.AgarwalReplacement
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem product_0_0 : ∀ b c : MatEntry,
    evalTail point vector0 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_0_1 : ∀ b c : MatEntry,
    evalTail point vector0 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_0_2 : ∀ b c : MatEntry,
    evalTail point vector0 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_0_3 : ∀ b c : MatEntry,
    evalTail point vector0 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_0_4 : ∀ b c : MatEntry,
    evalTail point vector0 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_0_5 : ∀ b c : MatEntry,
    evalTail point vector0 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_0_6 : ∀ b c : MatEntry,
    evalTail point vector0 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_0_7 : ∀ b c : MatEntry,
    evalTail point vector0 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_0_8 : ∀ b c : MatEntry,
    evalTail point vector0 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_0_9 : ∀ b c : MatEntry,
    evalTail point vector0 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_0_10 : ∀ b c : MatEntry,
    evalTail point vector0 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_0_11 : ∀ b c : MatEntry,
    evalTail point vector0 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_0_12 : ∀ b c : MatEntry,
    evalTail point vector0 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_0_13 : ∀ b c : MatEntry,
    evalTail point vector0 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_0_14 : ∀ b c : MatEntry,
    evalTail point vector0 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_0_15 : ∀ b c : MatEntry,
    evalTail point vector0 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_0 (e : E48) : evalTail point vector0 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_0_0 b c
  · exact product_0_1 b c
  · exact product_0_2 b c
  · exact product_0_3 b c
  · exact product_0_4 b c
  · exact product_0_5 b c
  · exact product_0_6 b c
  · exact product_0_7 b c
  · exact product_0_8 b c
  · exact product_0_9 b c
  · exact product_0_10 b c
  · exact product_0_11 b c
  · exact product_0_12 b c
  · exact product_0_13 b c
  · exact product_0_14 b c
  · exact product_0_15 b c

private theorem product_1_0 : ∀ b c : MatEntry,
    evalTail point vector1 ((0,0),b,c) = 0 := by
  decide +kernel

private theorem product_1_1 : ∀ b c : MatEntry,
    evalTail point vector1 ((0,1),b,c) = 0 := by
  decide +kernel

private theorem product_1_2 : ∀ b c : MatEntry,
    evalTail point vector1 ((0,2),b,c) = 0 := by
  decide +kernel

private theorem product_1_3 : ∀ b c : MatEntry,
    evalTail point vector1 ((0,3),b,c) = 0 := by
  decide +kernel

private theorem product_1_4 : ∀ b c : MatEntry,
    evalTail point vector1 ((1,0),b,c) = 0 := by
  decide +kernel

private theorem product_1_5 : ∀ b c : MatEntry,
    evalTail point vector1 ((1,1),b,c) = 0 := by
  decide +kernel

private theorem product_1_6 : ∀ b c : MatEntry,
    evalTail point vector1 ((1,2),b,c) = 0 := by
  decide +kernel

private theorem product_1_7 : ∀ b c : MatEntry,
    evalTail point vector1 ((1,3),b,c) = 0 := by
  decide +kernel

private theorem product_1_8 : ∀ b c : MatEntry,
    evalTail point vector1 ((2,0),b,c) = 0 := by
  decide +kernel

private theorem product_1_9 : ∀ b c : MatEntry,
    evalTail point vector1 ((2,1),b,c) = 0 := by
  decide +kernel

private theorem product_1_10 : ∀ b c : MatEntry,
    evalTail point vector1 ((2,2),b,c) = 0 := by
  decide +kernel

private theorem product_1_11 : ∀ b c : MatEntry,
    evalTail point vector1 ((2,3),b,c) = 0 := by
  decide +kernel

private theorem product_1_12 : ∀ b c : MatEntry,
    evalTail point vector1 ((3,0),b,c) = 0 := by
  decide +kernel

private theorem product_1_13 : ∀ b c : MatEntry,
    evalTail point vector1 ((3,1),b,c) = 0 := by
  decide +kernel

private theorem product_1_14 : ∀ b c : MatEntry,
    evalTail point vector1 ((3,2),b,c) = 0 := by
  decide +kernel

private theorem product_1_15 : ∀ b c : MatEntry,
    evalTail point vector1 ((3,3),b,c) = 0 := by
  decide +kernel

theorem product_1 (e : E48) : evalTail point vector1 e = 0 := by
  obtain ⟨⟨i,j⟩,b,c⟩ := e
  fin_cases i <;> fin_cases j
  · exact product_1_0 b c
  · exact product_1_1 b c
  · exact product_1_2 b c
  · exact product_1_3 b c
  · exact product_1_4 b c
  · exact product_1_5 b c
  · exact product_1_6 b c
  · exact product_1_7 b c
  · exact product_1_8 b c
  · exact product_1_9 b c
  · exact product_1_10 b c
  · exact product_1_11 b c
  · exact product_1_12 b c
  · exact product_1_13 b c
  · exact product_1_14 b c
  · exact product_1_15 b c


end Brent.Paper2.Vectrix.Rank.AgarwalReplacement
