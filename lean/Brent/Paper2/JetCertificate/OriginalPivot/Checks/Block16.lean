import Brent.Paper2.JetCertificate.OriginalPivot.Witness
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block00

namespace Brent.Paper2.JetCertificate.OriginalPivot
open Brent
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2048+r.val)) = true := by
  decide +kernel

private theorem check1 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2056+r.val)) = true := by
  decide +kernel

private theorem check2 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2064+r.val)) = true := by
  decide +kernel

private theorem check3 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2072+r.val)) = true := by
  decide +kernel

private theorem check4 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2080+r.val)) = true := by
  decide +kernel

private theorem check5 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2088+r.val)) = true := by
  decide +kernel

private theorem check6 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2096+r.val)) = true := by
  decide +kernel

private theorem check7 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2104+r.val)) = true := by
  decide +kernel

private theorem check8 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2112+r.val)) = true := by
  decide +kernel

private theorem check9 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2120+r.val)) = true := by
  decide +kernel

private theorem check10 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2128+r.val)) = true := by
  decide +kernel

private theorem check11 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2136+r.val)) = true := by
  decide +kernel

private theorem check12 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (2144+r.val)) = true := by
  decide +kernel

-- One new row remains. Reuse the first seven already checked rows
-- for the wraparound required by the public block interface.
private theorem checkLast :
    checkRow 3 source witness (Fin.ofNat 2153 2152) = true := by
  decide +kernel

private theorem check13 (r : Fin 8) :
    checkRow 3 source witness (Fin.ofNat 2153 (2152+r.val)) = true := by
  have hr := r.isLt
  by_cases h : r.val = 0
  · rw [h]
    exact checkLast
  · let t : Fin 8 := ⟨r.val-1, by omega⟩
    have he : Fin.ofNat 2153 (2152+r.val) =
        Fin.ofNat 2153 (r.val-1) := by
      apply Fin.ext
      change (2152+r.val)%2153 = (r.val-1)%2153
      omega
    have ht := checkedBlock0 (0 : Fin 16) t
    change checkRow 3 source witness (Fin.ofNat 2153 (r.val-1)) = true at ht
    rw [he]
    exact ht

theorem checkedBlock16 (j : Fin 14) (r : Fin 8) :
    checkRow 3 source witness (Fin.ofNat 2153 (2048+8*j.val+r.val)) = true := by
  fin_cases j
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
  · exact check13 r

end Brent.Paper2.JetCertificate.OriginalPivot
