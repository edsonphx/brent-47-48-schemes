import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge40 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (40 : Fin 48) m • (G m * cycRaw dps48Table (40 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (40 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge41 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (41 : Fin 48) m • (G m * cycRaw dps48Table (41 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (41 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge42 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (42 : Fin 48) m • (G m * cycRaw dps48Table (42 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (42 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge43 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (43 : Fin 48) m • (G m * cycRaw dps48Table (43 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (43 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge44 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (44 : Fin 48) m • (G m * cycRaw dps48Table (44 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (44 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge45 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (45 : Fin 48) m • (G m * cycRaw dps48Table (45 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (45 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge46 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (46 : Fin 48) m • (G m * cycRaw dps48Table (46 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (46 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge47 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (47 : Fin 48) m • (G m * cycRaw dps48Table (47 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (47 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
