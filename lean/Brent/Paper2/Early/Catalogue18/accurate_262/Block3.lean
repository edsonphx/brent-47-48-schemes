import Brent.Paper2.Early.Catalogue18.accurate_262.Data

namespace Brent.Paper2.Early.Catalogue18.accurate_262
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge24 : CronosGaugeZ 24 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge24 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (24 : Fin 48) m • (G m * cycRaw dps48Table (24 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (24 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (24 : Fin 48) m i j cronosIntGauge24

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge25 : CronosGaugeZ 25 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge25 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (25 : Fin 48) m • (G m * cycRaw dps48Table (25 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (25 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (25 : Fin 48) m i j cronosIntGauge25

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge26 : CronosGaugeZ 26 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge26 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (26 : Fin 48) m • (G m * cycRaw dps48Table (26 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (26 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (26 : Fin 48) m i j cronosIntGauge26

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge27 : CronosGaugeZ 27 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge27 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (27 : Fin 48) m • (G m * cycRaw dps48Table (27 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (27 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (27 : Fin 48) m i j cronosIntGauge27

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge28 : CronosGaugeZ 28 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge28 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (28 : Fin 48) m • (G m * cycRaw dps48Table (28 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (28 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (28 : Fin 48) m i j cronosIntGauge28

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge29 : CronosGaugeZ 29 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge29 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (29 : Fin 48) m • (G m * cycRaw dps48Table (29 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (29 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (29 : Fin 48) m i j cronosIntGauge29

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge30 : CronosGaugeZ 30 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge30 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (30 : Fin 48) m • (G m * cycRaw dps48Table (30 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (30 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (30 : Fin 48) m i j cronosIntGauge30

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge31 : CronosGaugeZ 31 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge31 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (31 : Fin 48) m • (G m * cycRaw dps48Table (31 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (31 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (31 : Fin 48) m i j cronosIntGauge31

end Brent.Paper2.Early.Catalogue18.accurate_262
