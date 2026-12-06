import Brent.Paper2.Rank.InverseCertificates.C3.Witness
import Brent.Paper2.PackedBinaryRightInverse

namespace Brent.Paper2.Rank.InverseCertificates.C3
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

/-! One independently cacheable eight-row kernel certificate. -/
private theorem checkedBinary : ∀ i : Fin 8,
    checkRowBinary (binaryOriginal .c3) witness
      (Fin.ofNat 2117 (1920+(Fin.ofNat 128 (120+i.val)).val)) = true := by
  decide +kernel

theorem checkedBlock15Part15 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .c3) witness
      (Fin.ofNat 2117 (1920+(Fin.ofNat 128 (120+i.val)).val)) = true := by
  intro i
  exact checkRow_of_binary (binaryOriginal .c3) witness _ (checkedBinary i)

end Brent.Paper2.Rank.InverseCertificates.C3
