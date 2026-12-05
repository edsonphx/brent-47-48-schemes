import Brent.Paper2.Rank.InverseCertificates.DPS48.Witness
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check00

namespace Brent.Paper2.Rank.InverseCertificates.DPS48
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (0+i.val)).val)) = true := by
  decide +kernel

private theorem check1 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (8+i.val)).val)) = true := by
  decide +kernel

private theorem check2 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (16+i.val)).val)) = true := by
  decide +kernel

private theorem check3 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (24+i.val)).val)) = true := by
  decide +kernel

private theorem check4 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (32+i.val)).val)) = true := by
  decide +kernel

private theorem check5 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (40+i.val)).val)) = true := by
  decide +kernel

private theorem check6 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (48+i.val)).val)) = true := by
  decide +kernel

private theorem check7 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (56+i.val)).val)) = true := by
  decide +kernel

private theorem check8 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (64+i.val)).val)) = true := by
  decide +kernel

private theorem check9 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (72+i.val)).val)) = true := by
  decide +kernel

private theorem check10 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (80+i.val)).val)) = true := by
  decide +kernel

private theorem check11 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (88+i.val)).val)) = true := by
  decide +kernel

private theorem check12 : ∀ i : Fin 8,
    checkRow 3 dpsOriginal witness
      (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (96+i.val)).val)) = true := by
  decide +kernel

-- The final block has only 105 new rows. Its padded suffix
-- is discharged by already checked rows, not by repeated kernel decisions.
private theorem checkLast :
    checkRow 3 dpsOriginal witness (Fin.ofNat 2153 2152) = true := by
  decide +kernel

theorem checkedBlock16 : ∀ j : Fin 128,
    checkRow 3 dpsOriginal witness (Fin.ofNat 2153 (2048+j.val)) = true := by
  intro j
  have hjlt := j.isLt
  by_cases hj : j.val < 104
  · let b : Fin 13 := ⟨j.val / 8, by omega⟩
    let r : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    have hc : ∀ (b : Fin 13) (r : Fin 8),
        checkRow 3 dpsOriginal witness
          (Fin.ofNat 2153 (2048+(Fin.ofNat 128 (8*b.val+r.val)).val)) = true := by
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
      · exact check8 r
      · exact check9 r
      · exact check10 r
      · exact check11 r
      · exact check12 r
    have he : Fin.ofNat 2153 (2048+(Fin.ofNat 128 (8*b.val+r.val)).val)) =
        Fin.ofNat 2153 (2048+j.val) := by
      apply Fin.ext
      change (2048 + (8*(j.val/8)+j.val%8)%128)%2153 =
        (2048+j.val)%2153
      have hsum : 8*(j.val/8)+j.val%8 = j.val := by omega
      rw [hsum, Nat.mod_eq_of_lt hjlt]
    exact he ▸ hc b r
  · by_cases heq : j.val = 104
    · rw [heq]
      exact checkLast
    · let r : Fin 128 := ⟨j.val-105, by omega⟩
      have he : Fin.ofNat 2153 (2048+j.val) = Fin.ofNat 2153 (0+r.val) := by
        apply Fin.ext
        change (2048+j.val)%2153 = (0+(j.val-105))%2153
        omega
      exact he.symm ▸ checkedBlock0 r

end Brent.Paper2.Rank.InverseCertificates.DPS48
