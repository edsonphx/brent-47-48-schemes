import Brent.Paper2.Early.Catalogue18.T201_balanced
import Brent.Paper2.Early.Catalogue18.T201
import Brent.Paper2.Early.Catalogue18.T202
import Brent.Paper2.Early.Catalogue18.T204
import Brent.Paper2.Early.Catalogue18.accurate_262
import Brent.Paper2.Early.Catalogue18.accurate
import Brent.Paper2.Early.Catalogue18.canonical
import Brent.Paper2.Early.Catalogue18.rational
import Brent.Paper2.Early.Catalogue18.sparse
import Brent.Paper2.Early.Catalogue18.T204_16ALT_composed
import Brent.Paper2.Early.Catalogue18.T204_24ALT_composed
import Brent.Paper2.Early.Catalogue18.accurate_ALT_composed
import Brent.Paper2.Early.Catalogue18.accurate_262_16ALT_composed
import Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed
import Brent.Paper2.Early.Catalogue18.canonical_ALT_composed
import Brent.Paper2.Early.Catalogue18.rational_ALT_composed
import Brent.Paper2.Early.Catalogue18.sparse_ALT_composed
import Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan

/-! The 18 stored presentations in the DPS48 class (first row of the
four-class table) are all equivalent to DPS48. -/
namespace Brent.Paper2.Early.Catalogue18
open Brent.Paper2

/-- `201-balanced`, stored scale 4. -/
theorem equivalent_T201_balanced :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw T201_balanced.table) 4) 1 1 :=
  T201_balanced.equivalent

/-- `201`, stored scale 4. -/
theorem equivalent_T201 :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw T201.table) 4) 1 1 :=
  T201.equivalent

/-- `202`, stored scale 4. -/
theorem equivalent_T202 :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw T202.table) 4) 1 1 :=
  T202.equivalent

/-- `204`, stored scale 4. -/
theorem equivalent_T204 :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw T204.table) 4) 1 1 :=
  T204.equivalent

/-- `accurate_262`, stored scale 8. -/
theorem equivalent_accurate_262 :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw accurate_262.table) 8) 1 1 :=
  accurate_262.equivalent

/-- `accurate`, stored scale 16. -/
theorem equivalent_accurate :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw accurate.table) 16) 1 1 :=
  accurate.equivalent

/-- `canonical`, stored scale 4. -/
theorem equivalent_canonical :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw canonical.table) 4) 1 1 :=
  canonical.equivalent

/-- `rational`, stored scale 16. -/
theorem equivalent_rational :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw rational.table) 16) 0 1 :=
  rational.equivalent

/-- `sparse`, stored scale 4. -/
theorem equivalent_sparse :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw sparse.table) 4) 1 1 :=
  sparse.equivalent

/-- `204-16ALT-composed`, stored scale 4. -/
theorem equivalent_T204_16ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw T204_16ALT_composed.table) 4) 1 1 :=
  T204_16ALT_composed.equivalent

/-- `204-24ALT-composed`, stored scale 4. -/
theorem equivalent_T204_24ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw T204_24ALT_composed.table) 4) 1 1 :=
  T204_24ALT_composed.equivalent

/-- `accurate-ALT-composed`, stored scale 16. -/
theorem equivalent_accurate_ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw accurate_ALT_composed.table) 16) 1 1 :=
  accurate_ALT_composed.equivalent

/-- `accurate_262-16ALT-composed`, stored scale 8. -/
theorem equivalent_accurate_262_16ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw accurate_262_16ALT_composed.table) 8) 1 1 :=
  accurate_262_16ALT_composed.equivalent

/-- `accurate_262-47ALT-composed`, stored scale 8. -/
theorem equivalent_accurate_262_47ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw accurate_262_47ALT_composed.table) 8) 1 1 :=
  accurate_262_47ALT_composed.equivalent

/-- `canonical-ALT-composed`, stored scale 4. -/
theorem equivalent_canonical_ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw canonical_ALT_composed.table) 4) 1 1 :=
  canonical_ALT_composed.equivalent

/-- `rational-ALT-composed`, stored scale 16. -/
theorem equivalent_rational_ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw rational_ALT_composed.table) 16) 0 1 :=
  rational_ALT_composed.equivalent

/-- `sparse-ALT-composed`, stored scale 4. -/
theorem equivalent_sparse_ALT_composed :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw sparse_ALT_composed.table) 4) 1 1 :=
  sparse_ALT_composed.equivalent

/-- `Moran-Schwartz-Yuan`, stored scale 32. -/
theorem equivalent_Moran_Schwartz_Yuan :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw Moran_Schwartz_Yuan.table) 32) 0 1 :=
  Moran_Schwartz_Yuan.equivalent


end Brent.Paper2.Early.Catalogue18
