import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge16 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (16 : Fin 48) m • (G m * cycRaw dps48Table (16 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (16 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge17 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (17 : Fin 48) m • (G m * cycRaw dps48Table (17 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (17 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge18 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (18 : Fin 48) m • (G m * cycRaw dps48Table (18 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (18 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge19 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (19 : Fin 48) m • (G m * cycRaw dps48Table (19 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (19 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge20 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (20 : Fin 48) m • (G m * cycRaw dps48Table (20 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (20 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge21 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (21 : Fin 48) m • (G m * cycRaw dps48Table (21 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (21 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge22 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (22 : Fin 48) m • (G m * cycRaw dps48Table (22 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (22 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge23 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (23 : Fin 48) m • (G m * cycRaw dps48Table (23 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (23 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
