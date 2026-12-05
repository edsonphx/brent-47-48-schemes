import Brent.Paper2.JetCertificate.OriginalPivot.Witness

namespace Brent.Paper2.JetCertificate.OriginalPivot
open Brent
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1792+r.val)) = true := by
  decide +kernel

private theorem check1 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1800+r.val)) = true := by
  decide +kernel

private theorem check2 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1808+r.val)) = true := by
  decide +kernel

private theorem check3 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1816+r.val)) = true := by
  decide +kernel

private theorem check4 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1824+r.val)) = true := by
  decide +kernel

private theorem check5 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1832+r.val)) = true := by
  decide +kernel

private theorem check6 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1840+r.val)) = true := by
  decide +kernel

private theorem check7 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1848+r.val)) = true := by
  decide +kernel

private theorem check8 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1856+r.val)) = true := by
  decide +kernel

private theorem check9 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1864+r.val)) = true := by
  decide +kernel

private theorem check10 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1872+r.val)) = true := by
  decide +kernel

private theorem check11 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1880+r.val)) = true := by
  decide +kernel

private theorem check12 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1888+r.val)) = true := by
  decide +kernel

private theorem check13 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1896+r.val)) = true := by
  decide +kernel

private theorem check14 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1904+r.val)) = true := by
  decide +kernel

private theorem check15 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (1912+r.val)) = true := by
  decide +kernel

theorem checkedBlock14 (j : Fin 16) (r : Fin 8) :
    checkRow 3 source witness (Fin.ofNat 2153 (1792+8*j.val+r.val)) = true := by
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
  · exact check14 r
  · exact check15 r

end Brent.Paper2.JetCertificate.OriginalPivot
