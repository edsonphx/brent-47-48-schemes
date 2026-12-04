import Brent.Paper2.Early.Catalogue18.sparse.Data

namespace Brent.Paper2.Early.Catalogue18.sparse
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge0 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (0 : Fin 48) m • (G m * cycRaw dps48Table (0 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (0 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge1 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (1 : Fin 48) m • (G m * cycRaw dps48Table (1 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (1 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge2 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (2 : Fin 48) m • (G m * cycRaw dps48Table (2 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (2 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge3 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (3 : Fin 48) m • (G m * cycRaw dps48Table (3 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (3 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge4 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (4 : Fin 48) m • (G m * cycRaw dps48Table (4 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (4 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge5 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (5 : Fin 48) m • (G m * cycRaw dps48Table (5 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (5 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge6 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (6 : Fin 48) m • (G m * cycRaw dps48Table (6 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (6 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge7 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (7 : Fin 48) m • (G m * cycRaw dps48Table (7 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (7 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.sparse
