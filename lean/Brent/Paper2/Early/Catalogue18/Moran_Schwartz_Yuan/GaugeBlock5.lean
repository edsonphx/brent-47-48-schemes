import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge40 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (40 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (40 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (40 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge40 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (40 : Fin 48) m • (G m * cycRaw dps48Table (40 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (40 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (40 : Fin 48) m i j (atlasIntGauge40 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge41 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (41 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (41 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (41 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge41 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (41 : Fin 48) m • (G m * cycRaw dps48Table (41 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (41 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (41 : Fin 48) m i j (atlasIntGauge41 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge42 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (42 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (42 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (42 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge42 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (42 : Fin 48) m • (G m * cycRaw dps48Table (42 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (42 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (42 : Fin 48) m i j (atlasIntGauge42 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge43 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (43 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (43 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (43 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge43 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (43 : Fin 48) m • (G m * cycRaw dps48Table (43 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (43 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (43 : Fin 48) m i j (atlasIntGauge43 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge44 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (44 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (44 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (44 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge44 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (44 : Fin 48) m • (G m * cycRaw dps48Table (44 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (44 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (44 : Fin 48) m i j (atlasIntGauge44 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge45 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (45 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (45 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (45 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge45 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (45 : Fin 48) m • (G m * cycRaw dps48Table (45 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (45 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (45 : Fin 48) m i j (atlasIntGauge45 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge46 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (46 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (46 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (46 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge46 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (46 : Fin 48) m • (G m * cycRaw dps48Table (46 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (46 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (46 : Fin 48) m i j (atlasIntGauge46 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge47 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (47 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (47 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (47 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge47 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (47 : Fin 48) m • (G m * cycRaw dps48Table (47 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (47 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (47 : Fin 48) m i j (atlasIntGauge47 m i j)

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
