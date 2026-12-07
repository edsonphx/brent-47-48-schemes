import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.GaugeBlock0
import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.GaugeBlock1
import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.GaugeBlock2
import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.GaugeBlock3
import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.GaugeBlock4
import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.GaugeBlock5

namespace Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m * cycRaw dps48Table s (m + 0))) i j =
      (cycRaw table (perm s) m * G (m + 1)) i j := by
  intro s
  fin_cases s
  · exact atlasGauge0
  · exact atlasGauge1
  · exact atlasGauge2
  · exact atlasGauge3
  · exact atlasGauge4
  · exact atlasGauge5
  · exact atlasGauge6
  · exact atlasGauge7
  · exact atlasGauge8
  · exact atlasGauge9
  · exact atlasGauge10
  · exact atlasGauge11
  · exact atlasGauge12
  · exact atlasGauge13
  · exact atlasGauge14
  · exact atlasGauge15
  · exact atlasGauge16
  · exact atlasGauge17
  · exact atlasGauge18
  · exact atlasGauge19
  · exact atlasGauge20
  · exact atlasGauge21
  · exact atlasGauge22
  · exact atlasGauge23
  · exact atlasGauge24
  · exact atlasGauge25
  · exact atlasGauge26
  · exact atlasGauge27
  · exact atlasGauge28
  · exact atlasGauge29
  · exact atlasGauge30
  · exact atlasGauge31
  · exact atlasGauge32
  · exact atlasGauge33
  · exact atlasGauge34
  · exact atlasGauge35
  · exact atlasGauge36
  · exact atlasGauge37
  · exact atlasGauge38
  · exact atlasGauge39
  · exact atlasGauge40
  · exact atlasGauge41
  · exact atlasGauge42
  · exact atlasGauge43
  · exact atlasGauge44
  · exact atlasGauge45
  · exact atlasGauge46
  · exact atlasGauge47

theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 0 (32 / 16) :=
  rawEquivalent_of_gauge _ _ _ _ G Gi (fun m => Matrix.ext (right_entries m))
    (fun m => Matrix.ext (left_entries m)) scale perm perm_injective scale_product
    (fun s m => Matrix.ext (gauge_entries s m))

/-- The rational table `Moran-Schwartz-Yuan` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 32) 0 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan
