import Brent.Paper2.Early.Catalogue18.accurate_262.Data

namespace Brent.Paper2.Early.Catalogue18.accurate_262
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge32 : CronosGaugeZ 32 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge32 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (32 : Fin 48) m • (G m * cycRaw dps48Table (32 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (32 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (32 : Fin 48) m i j cronosIntGauge32

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge33 : CronosGaugeZ 33 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge33 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (33 : Fin 48) m • (G m * cycRaw dps48Table (33 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (33 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (33 : Fin 48) m i j cronosIntGauge33

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge34 : CronosGaugeZ 34 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge34 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (34 : Fin 48) m • (G m * cycRaw dps48Table (34 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (34 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (34 : Fin 48) m i j cronosIntGauge34

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge35 : CronosGaugeZ 35 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge35 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (35 : Fin 48) m • (G m * cycRaw dps48Table (35 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (35 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (35 : Fin 48) m i j cronosIntGauge35

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge36 : CronosGaugeZ 36 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge36 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (36 : Fin 48) m • (G m * cycRaw dps48Table (36 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (36 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (36 : Fin 48) m i j cronosIntGauge36

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge37 : CronosGaugeZ 37 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge37 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (37 : Fin 48) m • (G m * cycRaw dps48Table (37 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (37 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (37 : Fin 48) m i j cronosIntGauge37

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge38 : CronosGaugeZ 38 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge38 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (38 : Fin 48) m • (G m * cycRaw dps48Table (38 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (38 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (38 : Fin 48) m i j cronosIntGauge38

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge39 : CronosGaugeZ 39 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge39 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (39 : Fin 48) m • (G m * cycRaw dps48Table (39 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (39 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (39 : Fin 48) m i j cronosIntGauge39

end Brent.Paper2.Early.Catalogue18.accurate_262
