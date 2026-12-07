import Brent.Paper2.Nonlinear.GaugeUpper0
import Brent.Paper2.Nonlinear.GaugeUpper1
import Brent.Paper2.Nonlinear.GaugeUpper2
import Brent.Paper2.Nonlinear.GaugeUpper3
import Brent.Paper2.Nonlinear.GaugeLower

namespace Brent.Paper2.Nonlinear.OriginalTotal
open scoped BigOperators
open OriginalFrames PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

theorem upper_binding (A T s r c z w : K) (u : GaugeOpen A T s r c)
    (h : Fin 4) (i j : Fin 8) :
    gaugedUpper A T s r c h i j=upper ⟨A,T,s,r,z,w⟩ h i j := by
  fin_cases h
  · exact upper_binding0 A T s r c z w u i j
  · exact upper_binding1 A T s r c z w u i j
  · exact upper_binding2 A T s r c z w u i j
  · exact upper_binding3 A T s r c z w u i j

end Brent.Paper2.Nonlinear.OriginalTotal
