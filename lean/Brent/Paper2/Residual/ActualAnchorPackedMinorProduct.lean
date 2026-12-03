import Brent.Paper2.Residual.ActualAnchorPackedMinorData
import Mathlib.Tactic.SplitIfs

/-! Natural dot products and their exact casts into the original finite field. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def naturalProduct (i j : Fin 172) : Nat :=
  ∑ k : Fin 172, naturalEntry inverseRows i.val k.val * naturalEntry minorRows k.val j.val

theorem product_eq_cast (i j : Fin 172) :
    (leftInverseWitness * minorTable) i j = (naturalProduct i j : ZMod 3943) := by
  simp only [leftInverseWitness, minorTable, Matrix.mul_apply, matrixOfRows,
    naturalProduct, Nat.cast_sum, Nat.cast_mul]

theorem row_of_natural_residue (i : Fin 172)
    (h : ∀ j : Fin 172, naturalProduct i j % 3943 = if i = j then 1 else 0) :
    ∀ j : Fin 172, (leftInverseWitness * minorTable) i j =
      (1 : Matrix (Fin 172) (Fin 172) (ZMod 3943)) i j := by
  intro j
  rw [product_eq_cast, ← ZMod.natCast_mod, h j]
  split_ifs with hij
  · simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply, hij]

theorem natural_row_zero : ∀ j : Fin 172,
    naturalProduct 0 j % 3943 = if (0 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem witness_row_zero : ∀ j : Fin 172,
    (leftInverseWitness * minorTable) 0 j =
      (1 : Matrix (Fin 172) (Fin 172) (ZMod 3943)) 0 j :=
  row_of_natural_residue 0 natural_row_zero

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
