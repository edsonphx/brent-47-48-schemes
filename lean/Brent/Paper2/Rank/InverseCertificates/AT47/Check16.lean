import Brent.Paper2.PackedBinaryRightInverse
import Brent.Paper2.Rank.InverseCertificates.AT47.Witness
import Brent.Paper2.Rank.InverseCertificates.AT47.Check00

namespace Brent.Paper2.Rank.InverseCertificates.AT47
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (0+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check1 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (8+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check2 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (16+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check3 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (24+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check4 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (32+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check5 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (40+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check6 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (48+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

private theorem check7 : ∀ i : Fin 8,
    checkRow 2 (binaryOriginal .at47) witness
      (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (56+i.val)).val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

-- Only 69 new rows occur in this last block. Reuse the first
-- block's proof for the 59 indices wrapped by Fin.ofNat.
private theorem checkTail : ∀ i : Fin 5,
    checkRow 2 (binaryOriginal .at47) witness (Fin.ofNat 2117 (2112+i.val)) = true := by
  intro i
  apply checkRow_of_binary
  revert i
  decide +kernel

theorem checkedBlock16 : ∀ j : Fin 128,
    checkRow 2 (binaryOriginal .at47) witness (Fin.ofNat 2117 (2048+j.val)) = true := by
  intro j
  have hjlt := j.isLt
  by_cases hj : j.val < 64
  · let b : Fin 8 := ⟨j.val / 8, by omega⟩
    let r : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    have hc : ∀ (b : Fin 8) (r : Fin 8),
        checkRow 2 (binaryOriginal .at47) witness
          (Fin.ofNat 2117 (2048+(Fin.ofNat 128 (8*b.val+r.val)).val)) = true := by
      intro b r
      fin_cases b
      · exact check0 r
      · exact check1 r
      · exact check2 r
      · exact check3 r
      · exact check4 r
      · exact check5 r
      · exact check6 r
      · exact check7 r
    have he : Fin.ofNat 2117 (2048+(Fin.ofNat 128 (8*b.val+r.val)).val)) =
        Fin.ofNat 2117 (2048+j.val) := by
      apply Fin.ext
      change (2048 + (8*(j.val/8)+j.val%8)%128)%2117 =
        (2048+j.val)%2117
      have hsum : 8*(j.val/8)+j.val%8 = j.val := by omega
      rw [hsum, Nat.mod_eq_of_lt hjlt]
    exact he ▸ hc b r
  · by_cases htail : j.val < 69
    · let r : Fin 5 := ⟨j.val-64, by omega⟩
      have he : Fin.ofNat 2117 (2112+r.val) = Fin.ofNat 2117 (2048+j.val) := by
        apply Fin.ext
        change (2112+(j.val-64))%2117 = (2048+j.val)%2117
        omega
      exact he ▸ checkTail r
    · let r : Fin 128 := ⟨j.val-69, by omega⟩
      have he : Fin.ofNat 2117 (2048+j.val) = Fin.ofNat 2117 (0+r.val) := by
        apply Fin.ext
        change (2048+j.val)%2117 = (0+(j.val-69))%2117
        omega
      exact he.symm ▸ checkedBlock0 r

end Brent.Paper2.Rank.InverseCertificates.AT47
