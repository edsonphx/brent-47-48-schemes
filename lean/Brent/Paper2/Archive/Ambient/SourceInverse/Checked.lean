import Brent.Paper2.Archive.Ambient.SourceInverse.Check0
import Brent.Paper2.Archive.Ambient.SourceInverse.Check1
import Brent.Paper2.Archive.Ambient.SourceInverse.Check2
import Brent.Paper2.Archive.Ambient.SourceInverse.Check3
import Brent.Paper2.Archive.Ambient.SourceInverse.Check4
import Brent.Paper2.Archive.Ambient.SourceInverse.Check5
import Brent.Paper2.Archive.Ambient.SourceInverse.Check6
import Brent.Paper2.Archive.Ambient.SourceInverse.Check7

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

theorem source_inverse_checked : ∀ i : Fin 499,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness i = true := by
  apply RightInverse.all_of_blocks8 _ 63 (by decide)
  intro b
  fin_cases b
  · exact source_check_0
  · exact source_check_1
  · exact source_check_2
  · exact source_check_3
  · exact source_check_4
  · exact source_check_5
  · exact source_check_6
  · exact source_check_7
  · exact source_check_8
  · exact source_check_9
  · exact source_check_10
  · exact source_check_11
  · exact source_check_12
  · exact source_check_13
  · exact source_check_14
  · exact source_check_15
  · exact source_check_16
  · exact source_check_17
  · exact source_check_18
  · exact source_check_19
  · exact source_check_20
  · exact source_check_21
  · exact source_check_22
  · exact source_check_23
  · exact source_check_24
  · exact source_check_25
  · exact source_check_26
  · exact source_check_27
  · exact source_check_28
  · exact source_check_29
  · exact source_check_30
  · exact source_check_31
  · exact source_check_32
  · exact source_check_33
  · exact source_check_34
  · exact source_check_35
  · exact source_check_36
  · exact source_check_37
  · exact source_check_38
  · exact source_check_39
  · exact source_check_40
  · exact source_check_41
  · exact source_check_42
  · exact source_check_43
  · exact source_check_44
  · exact source_check_45
  · exact source_check_46
  · exact source_check_47
  · exact source_check_48
  · exact source_check_49
  · exact source_check_50
  · exact source_check_51
  · exact source_check_52
  · exact source_check_53
  · exact source_check_54
  · exact source_check_55
  · exact source_check_56
  · exact source_check_57
  · exact source_check_58
  · exact source_check_59
  · exact source_check_60
  · exact source_check_61
  · exact source_check_62

end Brent.Paper2.Archive.AmbientChart.Differential
