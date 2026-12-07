import Brent.Paper2.Nonlinear.DonorIntertwinerData
import Brent.Paper2.Residual.CertifiedInverseSingular

/-! The nonzero block of the original donor intertwiner certifies
its reference unit through the original total checked inverse. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorIntertwinerUnits
open PhysicalSource CubicBalance
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

-- Establish the index and cache transport once, over abstract matrices,
-- so the elaborator never reduces the physical donor coefficients here.
private theorem blockAt_mul_certified (A B : M8 (K:=K)) :
    blockAt (A * inv B) 0 1 =
      (A * Residual.InverseReplay.certified B).submatrix
        (fun i : Fin 4 => Fin.ofNat 8 i.val)
        (fun j : Fin 4 => Fin.ofNat 8 (4 + j.val)) := by
  rw [inv, cache_eq]
  apply Matrix.ext
  intro i j
  simp only [blockAt, Matrix.submatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Nat.mul_zero, Nat.zero_add, Nat.mul_one]

/-- The original intertwiner block forces the original donor
reference matrix to be nonsingular. -/
theorem reference_nonzero (b : GraphBase K)
    (h : (blockAt (intertwiner b) 0 1).det ≠ 0) :
    (D b.physical 1).det ≠ 0 := by
  have hb : (blockAt (D b.physical 2 * inv (D b.physical 1)) 0 1).det ≠ 0 := h
  rw [blockAt_mul_certified] at hb
  exact Residual.InverseReplay.det_nonzero_of_submatrix_mul_certified
    (D b.physical 2) (D b.physical 1)
    (fun i : Fin 4 => Fin.ofNat 8 i.val)
    (fun j : Fin 4 => Fin.ofNat 8 (4 + j.val)) hb

end Brent.Paper2.Nonlinear.Receiving.DonorIntertwinerUnits
