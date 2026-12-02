import Brent.Paper2.Nonlinear.DonorIntertwinerData
import Brent.Paper2.Residual.CertifiedInverseSingular

/-! The nonzero block of the original donor intertwiner certifies
its reference unit through the original total checked inverse. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorIntertwinerUnits
open PhysicalSource CubicBalance
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original intertwiner block forces the original donor
reference matrix to be nonsingular. -/
theorem reference_nonzero (b : GraphBase K)
    (h : (blockAt (intertwiner b) 0 1).det ≠ 0) :
    (D b.physical 1).det ≠ 0 := by
  apply Residual.InverseReplay.det_nonzero_of_submatrix_mul_certified
    (D b.physical 2) (D b.physical 1)
    (fun i : Fin 4 => Fin.ofNat 8 i.val)
    (fun j : Fin 4 => Fin.ofNat 8 (4 + j.val))
  simpa only [intertwiner, blockAt, inv, cache_eq,
    Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.zero_add, Nat.mul_one,
    Matrix.submatrix] using h

end Brent.Paper2.Nonlinear.Receiving.DonorIntertwinerUnits
