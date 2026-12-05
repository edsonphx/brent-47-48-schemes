import Brent.Paper2.RestrictedDimensions.Rank13.Steps0
import Brent.Paper2.RestrictedDimensions.Rank13.Steps1
import Brent.Paper2.RestrictedDimensions.Rank13.Steps2
import Brent.Paper2.RestrictedDimensions.Rank13.Steps3
import Brent.Paper2.RestrictedDimensions.Rank13.Steps4

namespace Brent.Paper2.RestrictedDimensions.Rank13
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_checked : ∀ j : Fin 551,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness j = true := by
  apply RightInverse.all_of_blocks8 _ 69 (by decide)
  intro b
  fin_cases b
  · exact inverse_check_0
  · exact inverse_check_1
  · exact inverse_check_2
  · exact inverse_check_3
  · exact inverse_check_4
  · exact inverse_check_5
  · exact inverse_check_6
  · exact inverse_check_7
  · exact inverse_check_8
  · exact inverse_check_9
  · exact inverse_check_10
  · exact inverse_check_11
  · exact inverse_check_12
  · exact inverse_check_13
  · exact inverse_check_14
  · exact inverse_check_15
  · exact inverse_check_16
  · exact inverse_check_17
  · exact inverse_check_18
  · exact inverse_check_19
  · exact inverse_check_20
  · exact inverse_check_21
  · exact inverse_check_22
  · exact inverse_check_23
  · exact inverse_check_24
  · exact inverse_check_25
  · exact inverse_check_26
  · exact inverse_check_27
  · exact inverse_check_28
  · exact inverse_check_29
  · exact inverse_check_30
  · exact inverse_check_31
  · exact inverse_check_32
  · exact inverse_check_33
  · exact inverse_check_34
  · exact inverse_check_35
  · exact inverse_check_36
  · exact inverse_check_37
  · exact inverse_check_38
  · exact inverse_check_39
  · exact inverse_check_40
  · exact inverse_check_41
  · exact inverse_check_42
  · exact inverse_check_43
  · exact inverse_check_44
  · exact inverse_check_45
  · exact inverse_check_46
  · exact inverse_check_47
  · exact inverse_check_48
  · exact inverse_check_49
  · exact inverse_check_50
  · exact inverse_check_51
  · exact inverse_check_52
  · exact inverse_check_53
  · exact inverse_check_54
  · exact inverse_check_55
  · exact inverse_check_56
  · exact inverse_check_57
  · exact inverse_check_58
  · exact inverse_check_59
  · exact inverse_check_60
  · exact inverse_check_61
  · exact inverse_check_62
  · exact inverse_check_63
  · exact inverse_check_64
  · exact inverse_check_65
  · exact inverse_check_66
  · exact inverse_check_67
  · exact inverse_check_68

end Brent.Paper2.RestrictedDimensions.Rank13
