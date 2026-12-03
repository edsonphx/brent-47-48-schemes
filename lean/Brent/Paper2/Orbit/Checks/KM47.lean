import Brent.Paper2.Orbit.Base

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem orbit_km47_steps : ∀ i : Fin 142, checkStep 2 (original .km47) (orbitTrace .km47) i = true := by decide +kernel

theorem orbit_km47_pivots : ∀ i : Fin 139, checkPivot 2 (orbitTrace .km47) i = true := by decide +kernel

theorem orbit_km47_cover : ∀ i : Fin 142, checkCover (orbitTrace .km47) i = true := by decide +kernel

theorem orbit_km47_order : ∀ i : Fin 138, checkOrder (orbitTrace .km47) i = true := by decide +kernel
end Brent.Paper2.Orbit
