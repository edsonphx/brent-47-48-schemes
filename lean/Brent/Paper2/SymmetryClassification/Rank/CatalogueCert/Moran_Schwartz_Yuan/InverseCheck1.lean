import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseData

namespace Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
open Brent.PackedRank Brent.Paper2.Orbit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem inverse_check_6 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (48+j.val)) = true := by
  decide +kernel

theorem inverse_check_7 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (56+j.val)) = true := by
  decide +kernel

theorem inverse_check_8 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (64+j.val)) = true := by
  decide +kernel

theorem inverse_check_9 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (72+j.val)) = true := by
  decide +kernel

theorem inverse_check_10 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (80+j.val)) = true := by
  decide +kernel

theorem inverse_check_11 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (88+j.val)) = true := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
