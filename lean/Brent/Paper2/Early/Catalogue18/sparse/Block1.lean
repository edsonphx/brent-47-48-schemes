import Brent.Paper2.Early.Catalogue18.sparse.Data

namespace Brent.Paper2.Early.Catalogue18.sparse
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge8 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (8 : Fin 48) m • (G m * cycRaw dps48Table (8 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (8 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge9 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (9 : Fin 48) m • (G m * cycRaw dps48Table (9 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (9 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge10 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (10 : Fin 48) m • (G m * cycRaw dps48Table (10 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (10 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge11 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (11 : Fin 48) m • (G m * cycRaw dps48Table (11 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (11 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge12 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (12 : Fin 48) m • (G m * cycRaw dps48Table (12 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (12 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge13 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (13 : Fin 48) m • (G m * cycRaw dps48Table (13 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (13 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge14 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (14 : Fin 48) m • (G m * cycRaw dps48Table (14 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (14 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge15 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (15 : Fin 48) m • (G m * cycRaw dps48Table (15 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (15 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.sparse
