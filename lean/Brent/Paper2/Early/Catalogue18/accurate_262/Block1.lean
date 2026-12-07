import Brent.Paper2.Early.Catalogue18.accurate_262.Data

namespace Brent.Paper2.Early.Catalogue18.accurate_262
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge8 : CronosGaugeZ 8 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge8 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (8 : Fin 48) m • (G m * cycRaw dps48Table (8 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (8 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (8 : Fin 48) m i j cronosIntGauge8

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge9 : CronosGaugeZ 9 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge9 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (9 : Fin 48) m • (G m * cycRaw dps48Table (9 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (9 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (9 : Fin 48) m i j cronosIntGauge9

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge10 : CronosGaugeZ 10 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge10 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (10 : Fin 48) m • (G m * cycRaw dps48Table (10 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (10 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (10 : Fin 48) m i j cronosIntGauge10

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge11 : CronosGaugeZ 11 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge11 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (11 : Fin 48) m • (G m * cycRaw dps48Table (11 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (11 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (11 : Fin 48) m i j cronosIntGauge11

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge12 : CronosGaugeZ 12 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge12 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (12 : Fin 48) m • (G m * cycRaw dps48Table (12 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (12 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (12 : Fin 48) m i j cronosIntGauge12

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge13 : CronosGaugeZ 13 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge13 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (13 : Fin 48) m • (G m * cycRaw dps48Table (13 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (13 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (13 : Fin 48) m i j cronosIntGauge13

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge14 : CronosGaugeZ 14 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge14 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (14 : Fin 48) m • (G m * cycRaw dps48Table (14 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (14 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (14 : Fin 48) m i j cronosIntGauge14

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge15 : CronosGaugeZ 15 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge15 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (15 : Fin 48) m • (G m * cycRaw dps48Table (15 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (15 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (15 : Fin 48) m i j cronosIntGauge15

end Brent.Paper2.Early.Catalogue18.accurate_262
