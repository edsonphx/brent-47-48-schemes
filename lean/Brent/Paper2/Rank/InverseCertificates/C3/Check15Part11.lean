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
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2008) = true := by
  decide +kernel

private theorem checkedRow1 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2009) = true := by
  decide +kernel

private theorem checkedRow2 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2010) = true := by
  decide +kernel

private theorem checkedRow3 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2011) = true := by
  decide +kernel

private theorem checkedRow4 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2012) = true := by
  decide +kernel

private theorem checkedRow5 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2013) = true := by
  decide +kernel

private theorem checkedRow6 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2014) = true := by
  decide +kernel

private theorem checkedRow7 :
    checkRowBinary maskedOriginal witness (Fin.ofNat 2117 2015) = true := by
  decide +kernel

private theorem checkedBinary : ∀ i : Fin 8,
    checkRowBinary maskedOriginal witness
      (Fin.ofNat 2117 (1920+(Fin.ofNat 128 (88+i.val)).val)) = true := by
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

theorem checkedBlock15Part11 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .c3) witness
      (Fin.ofNat 2117 (1920+(Fin.ofNat 128 (88+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  rw [← maskedOriginal_eq]
  exact checkedBinary i

end Brent.Paper2.Rank.InverseCertificates.C3
