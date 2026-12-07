import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseData

namespace Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
open Brent.PackedRank Brent.Paper2.Orbit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem inverse_check_0 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (0+j.val)) = true := by
  decide +kernel

theorem inverse_check_1 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (8+j.val)) = true := by
  decide +kernel

theorem inverse_check_2 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (16+j.val)) = true := by
  decide +kernel

theorem inverse_check_3 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (24+j.val)) = true := by
  decide +kernel

theorem inverse_check_4 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (32+j.val)) = true := by
  decide +kernel

theorem inverse_check_5 : ∀ j : Fin 8,
    orbitInverseCheck (Fin.ofNat 141 (40+j.val)) = true := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
