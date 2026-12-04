import Brent.Paper2.Early.Catalogue18.accurate_262.Block0
import Brent.Paper2.Early.Catalogue18.accurate_262.Block1
import Brent.Paper2.Early.Catalogue18.accurate_262.Block2
import Brent.Paper2.Early.Catalogue18.accurate_262.Block3
import Brent.Paper2.Early.Catalogue18.accurate_262.Block4
import Brent.Paper2.Early.Catalogue18.accurate_262.Block5

namespace Brent.Paper2.Early.Catalogue18.accurate_262
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

private theorem cronosGaugeAll (s : Fin 48) : CronosGaugeZ s := by
  fin_cases s
  · exact cronosGauge0
  · exact cronosGauge1
  · exact cronosGauge2
  · exact cronosGauge3
  · exact cronosGauge4
  · exact cronosGauge5
  · exact cronosGauge6
  · exact cronosGauge7
  · exact cronosGauge8
  · exact cronosGauge9
  · exact cronosGauge10
  · exact cronosGauge11
  · exact cronosGauge12
  · exact cronosGauge13
  · exact cronosGauge14
  · exact cronosGauge15
  · exact cronosGauge16
  · exact cronosGauge17
  · exact cronosGauge18
  · exact cronosGauge19
  · exact cronosGauge20
  · exact cronosGauge21
  · exact cronosGauge22
  · exact cronosGauge23
  · exact cronosGauge24
  · exact cronosGauge25
  · exact cronosGauge26
  · exact cronosGauge27
  · exact cronosGauge28
  · exact cronosGauge29
  · exact cronosGauge30
  · exact cronosGauge31
  · exact cronosGauge32
  · exact cronosGauge33
  · exact cronosGauge34
  · exact cronosGauge35
  · exact cronosGauge36
  · exact cronosGauge37
  · exact cronosGauge38
  · exact cronosGauge39
  · exact cronosGauge40
  · exact cronosGauge41
  · exact cronosGauge42
  · exact cronosGauge43
  · exact cronosGauge44
  · exact cronosGauge45
  · exact cronosGauge46
  · exact cronosGauge47

theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m * cycRaw dps48Table s (m + 1))) i j =
      (cycRaw table (perm s) m * G (m + 1)) i j := by
  intro s m i j
  have h := CronosInteger.restore (cronosGZ m)
    (CronosInteger.packedZ dps48PackedRows s (m + 1))
    (CronosInteger.packedZ cronosPackedRows (perm s) m) (cronosGZ (m + 1))
    cronosDenom (cronosMu s m) (scale s m) cronosDenom_nonzero
    (cronosMu_bind s m) i j (cronosGaugeAll s m i j)
  simp only [cronosGZ_matrix, CronosInteger.cast_packedZ] at h
  simpa only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable] using h

theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (8 / 16) :=
  rawEquivalent_of_gauge _ _ _ _ G Gi (fun m => Matrix.ext (right_entries m))
    (fun m => Matrix.ext (left_entries m)) scale perm perm_injective scale_product
    (fun s m => Matrix.ext (gauge_entries s m))

/-- The rational table `accurate_262` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 8) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.accurate_262
