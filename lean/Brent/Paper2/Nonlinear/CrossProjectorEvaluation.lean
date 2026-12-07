import Brent.Paper2.Nonlinear.CrossRuling

/-! Computational normalization of the original divided-difference projector.
The definition below only materializes matrix powers and products; the theorem
identifies it with the original projector over the original finite field. -/
namespace Brent.Paper2.Nonlinear.CrossProjectorEvaluation

open CrossRuling
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem cache_eq {n : Nat} (a : M n) : cache a = a := by
  ext i j
  simp [cache, Array.getD, Fin.isLt]

def cachedProjector (H J : M 8) (g : Fin 2) : M 16 :=
  let a := cache (H * J)
  let ap := block a g
  let am := block a (other g)
  let L := cache (kron ap 1)
  let R := cache (kron 1 am.transpose)
  let L2 := cache (L * L)
  let L3 := cache (L2 * L)
  let R2 := cache (R * R)
  let R3 := cache (R2 * R)
  let LR := cache (L * R)
  let LR2 := cache (L * R2)
  let L2R := cache (L2 * R)
  let C4 := cache (R3 + LR2 + L2R + L3)
  let C3 := cache (R2 + LR + L2)
  let C2 := cache (R + L)
  let p := cache (C4 + SmallDet.coeff ap 1 • (1 : M 16) +
    SmallDet.coeff ap 2 • C2 + SmallDet.coeff ap 3 • C3)
  cache (p * kron 1 (block J (other g)).transpose)

theorem cachedProjector_eq (H J : M 8) (g : Fin 2) :
    cachedProjector H J g = projector H J g := by
  simp only [cachedProjector, projector, cache_eq]
  simp [Fin.sum_univ_succ, pow_succ, add_assoc]

end Brent.Paper2.Nonlinear.CrossProjectorEvaluation
