import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseData

namespace Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
open Brent.PackedRank Brent.Paper2.Orbit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem inverse_check_12 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (96+j.val)) = true := by
  decide +kernel

theorem inverse_check_13 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (104+j.val)) = true := by
  decide +kernel

theorem inverse_check_14 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (112+j.val)) = true := by
  decide +kernel

theorem inverse_check_15 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (120+j.val)) = true := by
  decide +kernel

theorem inverse_check_16 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (128+j.val)) = true := by
  decide +kernel

theorem inverse_check_17 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (136+j.val)) = true := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
