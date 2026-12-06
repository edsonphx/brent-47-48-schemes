import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge24 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (24 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (24 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (24 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge24 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (24 : Fin 48) m • (G m * cycRaw dps48Table (24 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (24 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (24 : Fin 48) m i j (atlasIntGauge24 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge25 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (25 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (25 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (25 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge25 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (25 : Fin 48) m • (G m * cycRaw dps48Table (25 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (25 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (25 : Fin 48) m i j (atlasIntGauge25 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge26 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (26 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (26 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (26 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge26 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (26 : Fin 48) m • (G m * cycRaw dps48Table (26 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (26 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (26 : Fin 48) m i j (atlasIntGauge26 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge27 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (27 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (27 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (27 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge27 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (27 : Fin 48) m • (G m * cycRaw dps48Table (27 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (27 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (27 : Fin 48) m i j (atlasIntGauge27 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge28 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (28 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (28 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (28 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge28 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (28 : Fin 48) m • (G m * cycRaw dps48Table (28 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (28 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (28 : Fin 48) m i j (atlasIntGauge28 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge29 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (29 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (29 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (29 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge29 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (29 : Fin 48) m • (G m * cycRaw dps48Table (29 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (29 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (29 : Fin 48) m i j (atlasIntGauge29 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge30 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (30 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (30 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (30 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge30 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (30 : Fin 48) m • (G m * cycRaw dps48Table (30 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (30 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (30 : Fin 48) m i j (atlasIntGauge30 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge31 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (31 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (31 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (31 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge31 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (31 : Fin 48) m • (G m * cycRaw dps48Table (31 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (31 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (31 : Fin 48) m i j (atlasIntGauge31 m i j)

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
