import Brent.Paper2.Orbit.Witnesses.Gamma47B

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem orbit_gamma47B_steps : ∀ i : Fin 142, checkStep 2 (original .gamma47B) witness_gamma47B i = true := by decide +kernel

theorem orbit_gamma47B_pivots : ∀ i : Fin 139, checkPivot 2 witness_gamma47B i = true := by decide +kernel

theorem orbit_gamma47B_cover : ∀ i : Fin 142, checkCover witness_gamma47B i = true := by decide +kernel

theorem orbit_gamma47B_order : ∀ i : Fin 138, checkOrder witness_gamma47B i = true := by decide +kernel
end Brent.Paper2.Orbit
