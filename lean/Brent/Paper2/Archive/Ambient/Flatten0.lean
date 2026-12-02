import Brent.Paper2.Archive.Ambient.Residual

namespace Brent.Paper2.Archive.AmbientChart

/-! The complete mode-0 flattening check; 16 blocks of 256 exact polynomial identities. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check0 : ∀ j k : Fin 16, flattenCheck 0 0 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check1 : ∀ j k : Fin 16, flattenCheck 0 1 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check2 : ∀ j k : Fin 16, flattenCheck 0 2 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check3 : ∀ j k : Fin 16, flattenCheck 0 3 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check4 : ∀ j k : Fin 16, flattenCheck 0 4 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check5 : ∀ j k : Fin 16, flattenCheck 0 5 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check6 : ∀ j k : Fin 16, flattenCheck 0 6 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check7 : ∀ j k : Fin 16, flattenCheck 0 7 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check8 : ∀ j k : Fin 16, flattenCheck 0 8 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check9 : ∀ j k : Fin 16, flattenCheck 0 9 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check10 : ∀ j k : Fin 16, flattenCheck 0 10 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check11 : ∀ j k : Fin 16, flattenCheck 0 11 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check12 : ∀ j k : Fin 16, flattenCheck 0 12 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check13 : ∀ j k : Fin 16, flattenCheck 0 13 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check14 : ∀ j k : Fin 16, flattenCheck 0 14 j k=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem check15 : ∀ j k : Fin 16, flattenCheck 0 15 j k=true := by decide +kernel

theorem flatten0_checks (i j k : Fin 16) : flattenCheck 0 i j k=true := by
  fin_cases i
  · exact check0 j k
  · exact check1 j k
  · exact check2 j k
  · exact check3 j k
  · exact check4 j k
  · exact check5 j k
  · exact check6 j k
  · exact check7 j k
  · exact check8 j k
  · exact check9 j k
  · exact check10 j k
  · exact check11 j k
  · exact check12 j k
  · exact check13 j k
  · exact check14 j k
  · exact check15 j k

end Brent.Paper2.Archive.AmbientChart
