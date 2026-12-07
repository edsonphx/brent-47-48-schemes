import Brent.Paper2.Nonlinear.CrossRuling
import Brent.Paper2.Nonlinear.CrossRankReferenceData

/-! Kernel-checked links between the finite-field tables and the original
`CrossRuling.ref` definition, including its original Gaussian inverse. -/

namespace Brent.Paper2.Nonlinear.CrossRuling

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem reference_ext {a b : Ref}
    (hr : a.r = b.r) (hu : a.u = b.u) (hj0 : a.j0 = b.j0)
    (hj1 : a.j1 = b.j1) (hs : a.s = b.s) (hb : a.b = b.b) : a = b := by
  cases a
  cases b
  simp_all

theorem reference837_eq : ref 837 = reference837 := by
  apply reference_ext
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · decide +kernel
  · decide +kernel

theorem reference849_eq : ref 849 = reference849 := by
  apply reference_ext
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · decide +kernel
  · decide +kernel

end Brent.Paper2.Nonlinear.CrossRuling
