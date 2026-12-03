import Brent.Paper2.Archive.Ambient.Residual

namespace Brent.Paper2.Archive.AmbientChart

/-! All 512 projected entries are compared with the original
six-parameter target, not with a new independently chosen tensor. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected0 : ∀ b c : Fin 8, projectedCheck 0 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected1 : ∀ b c : Fin 8, projectedCheck 1 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected2 : ∀ b c : Fin 8, projectedCheck 2 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected3 : ∀ b c : Fin 8, projectedCheck 3 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected4 : ∀ b c : Fin 8, projectedCheck 4 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected5 : ∀ b c : Fin 8, projectedCheck 5 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected6 : ∀ b c : Fin 8, projectedCheck 6 b c=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem projected7 : ∀ b c : Fin 8, projectedCheck 7 b c=true := by decide +kernel

theorem projected_checks (a b c : Fin 8) : projectedCheck a b c=true := by
  fin_cases a
  · exact projected0 b c
  · exact projected1 b c
  · exact projected2 b c
  · exact projected3 b c
  · exact projected4 b c
  · exact projected5 b c
  · exact projected6 b c
  · exact projected7 b c

end Brent.Paper2.Archive.AmbientChart
