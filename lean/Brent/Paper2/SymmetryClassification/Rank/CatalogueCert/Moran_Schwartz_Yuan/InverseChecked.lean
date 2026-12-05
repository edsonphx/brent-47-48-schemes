import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseCheck0
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseCheck1
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseCheck2

namespace Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
open Brent.PackedRank Brent.Paper2.Orbit

theorem orbit_inverse_checked : ∀ i : Fin 141, orbitInverseCheck i = true := by
  apply RightInverse.all_of_blocks8 _ 18 (by decide)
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

end Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
