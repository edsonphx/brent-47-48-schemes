import Brent.Paper2.Early.Catalogue18.accurate_262.Data

namespace Brent.Paper2.Early.Catalogue18.accurate_262
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge0 : CronosGaugeZ 0 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge0 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (0 : Fin 48) m • (G m * cycRaw dps48Table (0 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (0 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (0 : Fin 48) m i j cronosIntGauge0

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge1 : CronosGaugeZ 1 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge1 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (1 : Fin 48) m • (G m * cycRaw dps48Table (1 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (1 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (1 : Fin 48) m i j cronosIntGauge1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge2 : CronosGaugeZ 2 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge2 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (2 : Fin 48) m • (G m * cycRaw dps48Table (2 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (2 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (2 : Fin 48) m i j cronosIntGauge2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge3 : CronosGaugeZ 3 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge3 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (3 : Fin 48) m • (G m * cycRaw dps48Table (3 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (3 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (3 : Fin 48) m i j cronosIntGauge3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge4 : CronosGaugeZ 4 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge4 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (4 : Fin 48) m • (G m * cycRaw dps48Table (4 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (4 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (4 : Fin 48) m i j cronosIntGauge4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge5 : CronosGaugeZ 5 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge5 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (5 : Fin 48) m • (G m * cycRaw dps48Table (5 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (5 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (5 : Fin 48) m i j cronosIntGauge5

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge6 : CronosGaugeZ 6 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge6 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (6 : Fin 48) m • (G m * cycRaw dps48Table (6 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (6 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (6 : Fin 48) m i j cronosIntGauge6

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge7 : CronosGaugeZ 7 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge7 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (7 : Fin 48) m • (G m * cycRaw dps48Table (7 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (7 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (7 : Fin 48) m i j cronosIntGauge7

end Brent.Paper2.Early.Catalogue18.accurate_262
