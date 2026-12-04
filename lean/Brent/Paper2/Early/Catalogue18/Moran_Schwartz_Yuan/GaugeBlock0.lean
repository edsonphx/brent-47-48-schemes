import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge0 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (0 : Fin 48) m • (G m * cycRaw dps48Table (0 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (0 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge1 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (1 : Fin 48) m • (G m * cycRaw dps48Table (1 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (1 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge2 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (2 : Fin 48) m • (G m * cycRaw dps48Table (2 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (2 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge3 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (3 : Fin 48) m • (G m * cycRaw dps48Table (3 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (3 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge4 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (4 : Fin 48) m • (G m * cycRaw dps48Table (4 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (4 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge5 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (5 : Fin 48) m • (G m * cycRaw dps48Table (5 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (5 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge6 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (6 : Fin 48) m • (G m * cycRaw dps48Table (6 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (6 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem atlasGauge7 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (7 : Fin 48) m • (G m * cycRaw dps48Table (7 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (7 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, atlas_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
