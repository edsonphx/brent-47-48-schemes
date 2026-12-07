import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ChecksB0
import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ChecksB1
import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ChecksB2
import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ChecksB3
import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ChecksB4
import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ChecksB5

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.PackedRank Brent.Paper2.RankWitness

theorem all_checks : ∀ i, checkAt i = true := by
  apply all_of_blocks _ 34 (by decide)
  intro k
  fin_cases k
  · exact check_block_0
  · exact check_block_1
  · exact check_block_2
  · exact check_block_3
  · exact check_block_4
  · exact check_block_5
  · exact check_block_6
  · exact check_block_7
  · exact check_block_8
  · exact check_block_9
  · exact check_block_10
  · exact check_block_11
  · exact check_block_12
  · exact check_block_13
  · exact check_block_14
  · exact check_block_15
  · exact check_block_16
  · exact check_block_17
  · exact check_block_18
  · exact check_block_19
  · exact check_block_20
  · exact check_block_21
  · exact check_block_22
  · exact check_block_23
  · exact check_block_24
  · exact check_block_25
  · exact check_block_26
  · exact check_block_27
  · exact check_block_28
  · exact check_block_29
  · exact check_block_30
  · exact check_block_31
  · exact check_block_32
  · exact check_block_33

theorem ambient_rank : 2153 ≤
    ((ambientJacobian source).map (Int.castRingHom (ZMod 3))).rank := by
  apply witness.ambient_rank_ge source
  · intro i
    exact of_decide_eq_true (Bool.and_eq_true.mp (Bool.and_eq_true.mp (all_checks i)).2).2
  · intro i
    exact (Bool.and_eq_true.mp (all_checks i)).1
  · intro i
    exact (Bool.and_eq_true.mp (Bool.and_eq_true.mp (all_checks i)).2).1

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter

#print axioms Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.ambient_rank
