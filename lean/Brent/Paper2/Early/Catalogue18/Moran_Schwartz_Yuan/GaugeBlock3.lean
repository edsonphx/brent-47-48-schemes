import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge24 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (24 : Fin 48) m • (G m * cycRaw dps48Table (24 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (24 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge25 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (25 : Fin 48) m • (G m * cycRaw dps48Table (25 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (25 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge26 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (26 : Fin 48) m • (G m * cycRaw dps48Table (26 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (26 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge27 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (27 : Fin 48) m • (G m * cycRaw dps48Table (27 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (27 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge28 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (28 : Fin 48) m • (G m * cycRaw dps48Table (28 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (28 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge29 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (29 : Fin 48) m • (G m * cycRaw dps48Table (29 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (29 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge30 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (30 : Fin 48) m • (G m * cycRaw dps48Table (30 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (30 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge31 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (31 : Fin 48) m • (G m * cycRaw dps48Table (31 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (31 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
