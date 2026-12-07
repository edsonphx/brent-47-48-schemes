import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge0 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (0 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (0 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (0 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge0 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (0 : Fin 48) m • (G m * cycRaw dps48Table (0 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (0 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (0 : Fin 48) m i j (atlasIntGauge0 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge1 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (1 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (1 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (1 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge1 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (1 : Fin 48) m • (G m * cycRaw dps48Table (1 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (1 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (1 : Fin 48) m i j (atlasIntGauge1 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge2 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (2 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (2 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (2 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge2 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (2 : Fin 48) m • (G m * cycRaw dps48Table (2 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (2 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (2 : Fin 48) m i j (atlasIntGauge2 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge3 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (3 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (3 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (3 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge3 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (3 : Fin 48) m • (G m * cycRaw dps48Table (3 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (3 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (3 : Fin 48) m i j (atlasIntGauge3 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge4 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (4 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (4 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (4 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge4 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (4 : Fin 48) m • (G m * cycRaw dps48Table (4 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (4 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (4 : Fin 48) m i j (atlasIntGauge4 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge5 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (5 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (5 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (5 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge5 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (5 : Fin 48) m • (G m * cycRaw dps48Table (5 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (5 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (5 : Fin 48) m i j (atlasIntGauge5 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge6 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (6 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (6 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (6 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge6 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (6 : Fin 48) m • (G m * cycRaw dps48Table (6 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (6 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (6 : Fin 48) m i j (atlasIntGauge6 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge7 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (7 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (7 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (7 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge7 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (7 : Fin 48) m • (G m * cycRaw dps48Table (7 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (7 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (7 : Fin 48) m i j (atlasIntGauge7 m i j)

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
