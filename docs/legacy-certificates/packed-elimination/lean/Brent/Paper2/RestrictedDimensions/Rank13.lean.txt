import Brent.Paper2.RestrictedDimensions.Rank13.Steps0
import Brent.Paper2.RestrictedDimensions.Rank13.Steps1
import Brent.Paper2.RestrictedDimensions.Rank13.Steps2
import Brent.Paper2.RestrictedDimensions.Rank13.Steps3
import Brent.Paper2.RestrictedDimensions.Rank13.Steps4
import Brent.Paper2.RestrictedDimensions.Rank13.IndexChecks

namespace Brent.Paper2.RestrictedDimensions.Rank13
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem steps : ∀ j : Fin 551,
    checkStep 3 (witness.original 1 3) witness.trace j = true := by
  apply all_of_blocks8 _ 69 (by decide)
  intro b
  fin_cases b
  · exact step_0
  · exact step_1
  · exact step_2
  · exact step_3
  · exact step_4
  · exact step_5
  · exact step_6
  · exact step_7
  · exact step_8
  · exact step_9
  · exact step_10
  · exact step_11
  · exact step_12
  · exact step_13
  · exact step_14
  · exact step_15
  · exact step_16
  · exact step_17
  · exact step_18
  · exact step_19
  · exact step_20
  · exact step_21
  · exact step_22
  · exact step_23
  · exact step_24
  · exact step_25
  · exact step_26
  · exact step_27
  · exact step_28
  · exact step_29
  · exact step_30
  · exact step_31
  · exact step_32
  · exact step_33
  · exact step_34
  · exact step_35
  · exact step_36
  · exact step_37
  · exact step_38
  · exact step_39
  · exact step_40
  · exact step_41
  · exact step_42
  · exact step_43
  · exact step_44
  · exact step_45
  · exact step_46
  · exact step_47
  · exact step_48
  · exact step_49
  · exact step_50
  · exact step_51
  · exact step_52
  · exact step_53
  · exact step_54
  · exact step_55
  · exact step_56
  · exact step_57
  · exact step_58
  · exact step_59
  · exact step_60
  · exact step_61
  · exact step_62
  · exact step_63
  · exact step_64
  · exact step_65
  · exact step_66
  · exact step_67
  · exact step_68

theorem pivots : ∀ j : Fin 551, checkPivot 3 witness.trace j = true := by
  apply all_of_blocks _ 9 (by decide)
  intro b
  fin_cases b
  · exact pivot_block_0
  · exact pivot_block_1
  · exact pivot_block_2
  · exact pivot_block_3
  · exact pivot_block_4
  · exact pivot_block_5
  · exact pivot_block_6
  · exact pivot_block_7
  · exact pivot_block_8

theorem coverage : ∀ j : Fin 551, checkCover witness.trace j = true := by
  apply all_of_blocks _ 9 (by decide)
  intro b
  fin_cases b
  · exact cover_block_0
  · exact cover_block_1
  · exact cover_block_2
  · exact cover_block_3
  · exact cover_block_4
  · exact cover_block_5
  · exact cover_block_6
  · exact cover_block_7
  · exact cover_block_8

theorem rank_mod3 :
    (((intJac 1 3).submatrix witness.var witness.eqn).map (Int.castRingHom (ZMod 3))).rank = 551 :=
  witness_rank 1 3 witness steps pivots coverage

theorem rank_ge {K : Type*} [Field K] [CharZero K] :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) 1 3)).rank :=
  actual_rank_ge_of_witness 1 3 witness rank_mod3

end Brent.Paper2.RestrictedDimensions.Rank13

#print axioms Brent.Paper2.RestrictedDimensions.Rank13.rank_ge
