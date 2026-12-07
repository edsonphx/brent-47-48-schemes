import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge8 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (8 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (8 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (8 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge8 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (8 : Fin 48) m • (G m * cycRaw dps48Table (8 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (8 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (8 : Fin 48) m i j (atlasIntGauge8 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge9 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (9 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (9 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (9 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge9 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (9 : Fin 48) m • (G m * cycRaw dps48Table (9 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (9 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (9 : Fin 48) m i j (atlasIntGauge9 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge10 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (10 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (10 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (10 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge10 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (10 : Fin 48) m • (G m * cycRaw dps48Table (10 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (10 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (10 : Fin 48) m i j (atlasIntGauge10 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge11 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (11 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (11 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (11 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge11 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (11 : Fin 48) m • (G m * cycRaw dps48Table (11 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (11 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (11 : Fin 48) m i j (atlasIntGauge11 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge12 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (12 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (12 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (12 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge12 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (12 : Fin 48) m • (G m * cycRaw dps48Table (12 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (12 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (12 : Fin 48) m i j (atlasIntGauge12 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge13 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (13 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (13 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (13 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge13 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (13 : Fin 48) m • (G m * cycRaw dps48Table (13 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (13 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (13 : Fin 48) m i j (atlasIntGauge13 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge14 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (14 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (14 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (14 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge14 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (14 : Fin 48) m • (G m * cycRaw dps48Table (14 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (14 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (14 : Fin 48) m i j (atlasIntGauge14 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge15 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (15 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (15 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (15 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge15 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (15 : Fin 48) m • (G m * cycRaw dps48Table (15 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (15 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (15 : Fin 48) m i j (atlasIntGauge15 m i j)

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
