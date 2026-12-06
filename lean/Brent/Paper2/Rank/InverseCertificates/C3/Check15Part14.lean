import Brent.Paper2.Rank.InverseCertificates.C3.Witness
import Brent.Paper2.Rank.InverseCertificates.C3.MaskedOriginal
import Brent.Paper2.PackedBinaryRightInverse

namespace Brent.Paper2.Rank.InverseCertificates.C3
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

/-! Independently kernel-checked rows, with a shared source-binding theorem. -/
private theorem checkedRow0 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2032) = true := by
  decide +kernel

private theorem checkedRow1 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2033) = true := by
  decide +kernel

private theorem checkedRow2 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2034) = true := by
  decide +kernel

private theorem checkedRow3 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2035) = true := by
  decide +kernel

private theorem checkedRow4 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2036) = true := by
  decide +kernel

private theorem checkedRow5 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2037) = true := by
  decide +kernel

private theorem checkedRow6 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2038) = true := by
  decide +kernel

private theorem checkedRow7 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2039) = true := by
  decide +kernel

private theorem checkedBinary : ∀ i : Fin 8,
    checkRowBinary maskedOriginal witness
      (Fin.ofNat 2117 (1920+(Fin.ofNat 128 (112+i.val)).val)) = true := by
  intro i
  fin_cases i
  · exact checkedRow0
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7

theorem checkedBlock15Part14 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .c3) witness
      (Fin.ofNat 2117 (1920+(Fin.ofNat 128 (112+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  rw [← maskedOriginal_eq]
  exact checkedBinary i

end Brent.Paper2.Rank.InverseCertificates.C3
