import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge16 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (16 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (16 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (16 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge16 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (16 : Fin 48) m • (G m * cycRaw dps48Table (16 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (16 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (16 : Fin 48) m i j (atlasIntGauge16 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge17 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (17 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (17 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (17 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge17 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (17 : Fin 48) m • (G m * cycRaw dps48Table (17 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (17 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (17 : Fin 48) m i j (atlasIntGauge17 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge18 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (18 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (18 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (18 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge18 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (18 : Fin 48) m • (G m * cycRaw dps48Table (18 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (18 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (18 : Fin 48) m i j (atlasIntGauge18 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge19 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (19 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (19 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (19 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge19 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (19 : Fin 48) m • (G m * cycRaw dps48Table (19 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (19 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (19 : Fin 48) m i j (atlasIntGauge19 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge20 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (20 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (20 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (20 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge20 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (20 : Fin 48) m • (G m * cycRaw dps48Table (20 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (20 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (20 : Fin 48) m i j (atlasIntGauge20 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge21 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (21 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (21 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (21 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge21 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (21 : Fin 48) m • (G m * cycRaw dps48Table (21 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (21 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (21 : Fin 48) m i j (atlasIntGauge21 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge22 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (22 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (22 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (22 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge22 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (22 : Fin 48) m • (G m * cycRaw dps48Table (22 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (22 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (22 : Fin 48) m i j (atlasIntGauge22 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge23 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (23 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (23 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (23 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge23 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (23 : Fin 48) m • (G m * cycRaw dps48Table (23 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (23 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (23 : Fin 48) m i j (atlasIntGauge23 m i j)

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
