import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.Mask
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.Check00

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (0+i.val)).val)) = true := by
  decide +kernel

private theorem check1 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (8+i.val)).val)) = true := by
  decide +kernel

private theorem check2 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (16+i.val)).val)) = true := by
  decide +kernel

private theorem check3 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (24+i.val)).val)) = true := by
  decide +kernel

private theorem check4 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (32+i.val)).val)) = true := by
  decide +kernel

private theorem check5 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (40+i.val)).val)) = true := by
  decide +kernel

private theorem check6 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (48+i.val)).val)) = true := by
  decide +kernel

private theorem check7 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (56+i.val)).val)) = true := by
  decide +kernel

private theorem check8 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (64+i.val)).val)) = true := by
  decide +kernel

private theorem check9 : ∀ i : Fin 8,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (72+i.val)).val)) = true := by
  decide +kernel

-- Only 80 new rows occur in this last block. Reuse the first
-- block's proof for the 48 indices wrapped by Fin.ofNat.
theorem checkedBlock17 : ∀ j : Fin 128,
    dualCheck .gamma47B mask (Fin.ofNat 2256 (2176+j.val)) = true := by
  intro j
  have hjlt := j.isLt
  by_cases hj : j.val < 80
  · let b : Fin 10 := ⟨j.val / 8, by omega⟩
    let r : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    have hc : ∀ (b : Fin 10) (r : Fin 8),
        dualCheck .gamma47B mask
          (Fin.ofNat 2256 (2176+(Fin.ofNat 128 (8*b.val+r.val)).val)) = true := by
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
    have he : Fin.ofNat 2256 (2176+(Fin.ofNat 128 (8*b.val+r.val)).val)) =
        Fin.ofNat 2256 (2176+j.val) := by
      apply Fin.ext
      change (2176 + (8*(j.val/8)+j.val%8)%128)%2256 =
        (2176+j.val)%2256
      have hsum : 8*(j.val/8)+j.val%8 = j.val := by omega
      rw [hsum, Nat.mod_eq_of_lt hjlt]
    exact he ▸ hc b r
  · let r : Fin 128 := ⟨j.val-80, by omega⟩
    have he : Fin.ofNat 2256 (2176+j.val) = Fin.ofNat 2256 (0+r.val) := by
      apply Fin.ext
      change (2176+j.val)%2256 = (0+(j.val-80))%2256
      omega
    exact he.symm ▸ checkedBlock0 r

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
