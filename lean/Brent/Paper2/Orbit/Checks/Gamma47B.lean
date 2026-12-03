import Brent.Paper2.Orbit.Base

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem orbit_gamma47B_steps : ∀ i : Fin 142, checkStep 2 (original .gamma47B) (orbitTrace .gamma47B) i = true := by decide +kernel

theorem orbit_gamma47B_pivots : ∀ i : Fin 139, checkPivot 2 (orbitTrace .gamma47B) i = true := by decide +kernel

theorem orbit_gamma47B_cover : ∀ i : Fin 142, checkCover (orbitTrace .gamma47B) i = true := by decide +kernel

theorem orbit_gamma47B_order : ∀ i : Fin 138, checkOrder (orbitTrace .gamma47B) i = true := by decide +kernel
end Brent.Paper2.Orbit
