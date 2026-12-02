import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! A single independent core pilot for the original scalar minor source binding. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem row_zero : ∀ j : Fin 172, value 0 j % 3943 =
    NaturalProduct.naturalEntry NaturalProduct.minorRows 0 j.val % 3943 := by
  decide +kernel

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
