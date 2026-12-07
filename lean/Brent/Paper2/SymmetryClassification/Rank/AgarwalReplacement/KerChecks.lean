import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerSteps.B0

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem checked : ∀ i : Fin 151,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal witness i = true := by
  apply RightInverse.all_of_blocks8 _ 19 (by decide)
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

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
