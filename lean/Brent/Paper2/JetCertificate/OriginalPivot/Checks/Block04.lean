import Brent.Paper2.JetCertificate.OriginalPivot.Witness

namespace Brent.Paper2.JetCertificate.OriginalPivot
open Brent
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem check0 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (512+r.val)) = true := by
  decide +kernel

private theorem check1 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (520+r.val)) = true := by
  decide +kernel

private theorem check2 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (528+r.val)) = true := by
  decide +kernel

private theorem check3 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (536+r.val)) = true := by
  decide +kernel

private theorem check4 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (544+r.val)) = true := by
  decide +kernel

private theorem check5 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (552+r.val)) = true := by
  decide +kernel

private theorem check6 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (560+r.val)) = true := by
  decide +kernel

private theorem check7 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (568+r.val)) = true := by
  decide +kernel

private theorem check8 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (576+r.val)) = true := by
  decide +kernel

private theorem check9 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (584+r.val)) = true := by
  decide +kernel

private theorem check10 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (592+r.val)) = true := by
  decide +kernel

private theorem check11 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (600+r.val)) = true := by
  decide +kernel

private theorem check12 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (608+r.val)) = true := by
  decide +kernel

private theorem check13 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (616+r.val)) = true := by
  decide +kernel

private theorem check14 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (624+r.val)) = true := by
  decide +kernel

private theorem check15 : ∀ r : Fin 8,
    checkRow 3 source witness (Fin.ofNat 2153 (632+r.val)) = true := by
  decide +kernel

theorem checkedBlock4 (j : Fin 16) (r : Fin 8) :
    checkRow 3 source witness (Fin.ofNat 2153 (512+8*j.val+r.val)) = true := by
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
