import Brent.Paper2.Early.Catalogue18.T201_balanced.GaugeBlock0
import Brent.Paper2.Early.Catalogue18.T201_balanced.GaugeBlock1
import Brent.Paper2.Early.Catalogue18.T201_balanced.GaugeBlock2
import Brent.Paper2.Early.Catalogue18.T201_balanced.GaugeBlock3
import Brent.Paper2.Early.Catalogue18.T201_balanced.GaugeBlock4
import Brent.Paper2.Early.Catalogue18.T201_balanced.GaugeBlock5

namespace Brent.Paper2.Early.Catalogue18.T201_balanced
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

private theorem gaugeZ_all (s : Fin 48) : GaugeZ s := by
  fin_cases s
  · exact gaugeZ_0
  · exact gaugeZ_1
  · exact gaugeZ_2
  · exact gaugeZ_3
  · exact gaugeZ_4
  · exact gaugeZ_5
  · exact gaugeZ_6
  · exact gaugeZ_7
  · exact gaugeZ_8
  · exact gaugeZ_9
  · exact gaugeZ_10
  · exact gaugeZ_11
  · exact gaugeZ_12
  · exact gaugeZ_13
  · exact gaugeZ_14
  · exact gaugeZ_15
  · exact gaugeZ_16
  · exact gaugeZ_17
  · exact gaugeZ_18
  · exact gaugeZ_19
  · exact gaugeZ_20
  · exact gaugeZ_21
  · exact gaugeZ_22
  · exact gaugeZ_23
  · exact gaugeZ_24
  · exact gaugeZ_25
  · exact gaugeZ_26
  · exact gaugeZ_27
  · exact gaugeZ_28
  · exact gaugeZ_29
  · exact gaugeZ_30
  · exact gaugeZ_31
  · exact gaugeZ_32
  · exact gaugeZ_33
  · exact gaugeZ_34
  · exact gaugeZ_35
  · exact gaugeZ_36
  · exact gaugeZ_37
  · exact gaugeZ_38
  · exact gaugeZ_39
  · exact gaugeZ_40
  · exact gaugeZ_41
  · exact gaugeZ_42
  · exact gaugeZ_43
  · exact gaugeZ_44
  · exact gaugeZ_45
  · exact gaugeZ_46
  · exact gaugeZ_47

theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m * cycRaw dps48Table s (m + 1))) i j =
      (cycRaw table (perm s) m * G (m + 1)) i j := by
  intro s m i j
  have h := Boreas.restore (GZ m) (Boreas.packedZ dps48PackedRows s (m + 1))
    (Boreas.packedZ packedRows s m) (GZ (m + 1)) (kZ s m) (scale s m)
    (kZ_bind s m) i j (gaugeZ_all s m i j)
  simp only [GZ_matrix, Boreas.cast_packedZ] at h
  simpa only [perm_id, dps48Table_eq_unpackTable, table_eq_unpackTable,
    cycRaw_unpackTable] using h

theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (4 / 16) :=
  rawEquivalent_of_gauge _ _ _ _ G Gi (fun m => Matrix.ext (right_entries m))
    (fun m => Matrix.ext (left_entries m)) scale perm perm_injective scale_product
    (fun s m => Matrix.ext (gauge_entries s m))

/-- The rational table `201-balanced` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.T201_balanced
