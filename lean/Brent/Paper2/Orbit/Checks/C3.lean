import Brent.Paper2.Orbit.Witnesses.C3

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem orbit_c3_steps : ∀ i : Fin 142, checkStep 2 (original .c3) witness_c3 i = true := by decide +kernel

theorem orbit_c3_pivots : ∀ i : Fin 139, checkPivot 2 witness_c3 i = true := by decide +kernel

theorem orbit_c3_cover : ∀ i : Fin 142, checkCover witness_c3 i = true := by decide +kernel

theorem orbit_c3_order : ∀ i : Fin 138, checkOrder witness_c3 i = true := by decide +kernel
end Brent.Paper2.Orbit
