import Brent.Paper2.Early.Catalogue18.accurate_262.Data

namespace Brent.Paper2.Early.Catalogue18.accurate_262
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge16 : CronosGaugeZ 16 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge16 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (16 : Fin 48) m • (G m * cycRaw dps48Table (16 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (16 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (16 : Fin 48) m i j cronosIntGauge16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge17 : CronosGaugeZ 17 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge17 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (17 : Fin 48) m • (G m * cycRaw dps48Table (17 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (17 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (17 : Fin 48) m i j cronosIntGauge17

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge18 : CronosGaugeZ 18 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge18 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (18 : Fin 48) m • (G m * cycRaw dps48Table (18 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (18 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (18 : Fin 48) m i j cronosIntGauge18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge19 : CronosGaugeZ 19 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge19 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (19 : Fin 48) m • (G m * cycRaw dps48Table (19 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (19 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (19 : Fin 48) m i j cronosIntGauge19

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge20 : CronosGaugeZ 20 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge20 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (20 : Fin 48) m • (G m * cycRaw dps48Table (20 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (20 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (20 : Fin 48) m i j cronosIntGauge20

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge21 : CronosGaugeZ 21 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge21 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (21 : Fin 48) m • (G m * cycRaw dps48Table (21 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (21 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (21 : Fin 48) m i j cronosIntGauge21

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge22 : CronosGaugeZ 22 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge22 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (22 : Fin 48) m • (G m * cycRaw dps48Table (22 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (22 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (22 : Fin 48) m i j cronosIntGauge22

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem cronosIntGauge23 : CronosGaugeZ 23 := by
  unfold CronosGaugeZ
  decide +kernel

theorem cronosGauge23 : ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale (23 : Fin 48) m • (G m * cycRaw dps48Table (23 : Fin 48) (m + 1))) i j =
      (cycRaw table (perm (23 : Fin 48)) m * G (m + 1)) i j := by
  intro m i j
  exact cronos_gauge_of_int (23 : Fin 48) m i j cronosIntGauge23

end Brent.Paper2.Early.Catalogue18.accurate_262
