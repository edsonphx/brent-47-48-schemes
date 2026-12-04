import Brent.Paper2.Early.Catalogue18.sparse.Data

namespace Brent.Paper2.Early.Catalogue18.sparse
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge32 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (32 : Fin 48) m • (G m * cycRaw dps48Table (32 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (32 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge33 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (33 : Fin 48) m • (G m * cycRaw dps48Table (33 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (33 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge34 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (34 : Fin 48) m • (G m * cycRaw dps48Table (34 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (34 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge35 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (35 : Fin 48) m • (G m * cycRaw dps48Table (35 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (35 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge36 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (36 : Fin 48) m • (G m * cycRaw dps48Table (36 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (36 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge37 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (37 : Fin 48) m • (G m * cycRaw dps48Table (37 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (37 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge38 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (38 : Fin 48) m • (G m * cycRaw dps48Table (38 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (38 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronosGauge39 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (39 : Fin 48) m • (G m * cycRaw dps48Table (39 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (39 : Fin 48)) m * G (m + 1)) i j := by
  simp only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable]
  decide +kernel

end Brent.Paper2.Early.Catalogue18.sparse
