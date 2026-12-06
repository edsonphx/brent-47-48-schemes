import Brent.Paper2.PackedBinaryRightInverse
import Brent.Paper2.Rank.InverseCertificates.AT47.Witness

namespace Brent.Paper2.Rank.InverseCertificates.AT47
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (0+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check1 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (8+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check2 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (16+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check3 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (24+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check4 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (32+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check5 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (40+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check6 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (48+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check7 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (56+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check8 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (64+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check9 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (72+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check10 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (80+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check11 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (88+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check12 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (96+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check13 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (104+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check14 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (112+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check15 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (1408+(Fin.ofNat 128 (120+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

theorem checkedBlock11 : ∀ j : Fin 128,
    checkRow 2 (binaryOriginal .at47) witness (Fin.ofNat 2117 (1408+j.val)) = true := by
  apply RightInverse.all_of_blocks8 _ 16 (by decide)
  intro k
  fin_cases k
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

end Brent.Paper2.Rank.InverseCertificates.AT47
