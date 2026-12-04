import Brent.Paper2.Orbit.Witnesses.AT47

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem orbit_at47_steps : ∀ i : Fin 142, checkStep 2 (original .at47) witness_at47 i = true := by decide +kernel

theorem orbit_at47_pivots : ∀ i : Fin 139, checkPivot 2 witness_at47 i = true := by decide +kernel

theorem orbit_at47_cover : ∀ i : Fin 142, checkCover witness_at47 i = true := by decide +kernel

theorem orbit_at47_order : ∀ i : Fin 138, checkOrder witness_at47 i = true := by decide +kernel
end Brent.Paper2.Orbit
