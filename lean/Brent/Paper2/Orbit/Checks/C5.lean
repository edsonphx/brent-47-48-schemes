import Brent.Paper2.Orbit.Base

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem orbit_c5_steps : ∀ i : Fin 142, checkStep 2 (original .c5) (orbitTrace .c5) i = true := by decide +kernel

theorem orbit_c5_pivots : ∀ i : Fin 139, checkPivot 2 (orbitTrace .c5) i = true := by decide +kernel

theorem orbit_c5_cover : ∀ i : Fin 142, checkCover (orbitTrace .c5) i = true := by decide +kernel

theorem orbit_c5_order : ∀ i : Fin 138, checkOrder (orbitTrace .c5) i = true := by decide +kernel
end Brent.Paper2.Orbit
