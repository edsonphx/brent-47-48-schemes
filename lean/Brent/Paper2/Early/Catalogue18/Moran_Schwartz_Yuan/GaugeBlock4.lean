import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge32 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (32 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (32 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (32 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge32 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (32 : Fin 48) m • (G m * cycRaw dps48Table (32 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (32 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (32 : Fin 48) m i j (atlasIntGauge32 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge33 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (33 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (33 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (33 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge33 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (33 : Fin 48) m • (G m * cycRaw dps48Table (33 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (33 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (33 : Fin 48) m i j (atlasIntGauge33 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge34 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (34 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (34 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (34 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge34 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (34 : Fin 48) m • (G m * cycRaw dps48Table (34 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (34 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (34 : Fin 48) m i j (atlasIntGauge34 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge35 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (35 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (35 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (35 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge35 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (35 : Fin 48) m • (G m * cycRaw dps48Table (35 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (35 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (35 : Fin 48) m i j (atlasIntGauge35 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge36 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (36 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (36 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (36 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge36 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (36 : Fin 48) m • (G m * cycRaw dps48Table (36 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (36 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (36 : Fin 48) m i j (atlasIntGauge36 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge37 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (37 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (37 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (37 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge37 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (37 : Fin 48) m • (G m * cycRaw dps48Table (37 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (37 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (37 : Fin 48) m i j (atlasIntGauge37 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge38 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (38 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (38 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (38 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge38 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (38 : Fin 48) m • (G m * cycRaw dps48Table (38 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (38 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (38 : Fin 48) m i j (atlasIntGauge38 m i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem atlasIntGauge39 : ∀ m : Fin 3, ∀ i j : Fin 4,
    atlasMu (39 : Fin 48) m * (atlasGInt m * atlasPackedCycInt dps48PackedRows (39 : Fin 48) (m + 0)) i j =
      4 * (atlasPackedCycInt atlasPackedRows (perm (39 : Fin 48)) m * atlasGInt (m + 1)) i j := by
  decide +kernel

theorem atlasGauge39 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (39 : Fin 48) m • (G m * cycRaw dps48Table (39 : Fin 48) (m + 0))) i j =
      (cycRaw table (perm (39 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact atlas_gauge_of_int (39 : Fin 48) m i j (atlasIntGauge39 m i j)

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
