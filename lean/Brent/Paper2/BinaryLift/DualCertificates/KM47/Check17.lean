import Brent.Paper2.BinaryLift.DualCertificates.KM47.PackedChecks

namespace Brent.Paper2.BinaryLift.DualCertificates.KM47
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkedBlock17 : ∀ j : Fin 128,
    dualCheck .km47 mask (Fin.ofNat 2256 (2176+j.val)) = true := by
  intro j
  exact packedChecked _

end Brent.Paper2.BinaryLift.DualCertificates.KM47
