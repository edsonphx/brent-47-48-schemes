import Brent.Paper2.Nonlinear.CrossFirstPackedWitnessData

/-! Natural dot products and their exact casts to the original finite field. -/

namespace Brent.Paper2.Nonlinear.CrossFirstPackedWitness
open CrossRuling
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def naturalProduct (i j : Fin 160) : Nat :=
  ∑ k : Fin 160, naturalEntry inverseRows i.val k.val * naturalEntry minorRows k.val j.val

theorem product_eq_cast (i j : Fin 160) :
    (leftInverseWitness * minorTable) i j = (naturalProduct i j : F) := by
  simp only [leftInverseWitness, minorTable, Matrix.mul_apply, matrixOfRows,
    naturalProduct, Nat.cast_sum, Nat.cast_mul]

theorem row_of_natural_residue (i : Fin 160)
    (h : ∀ j : Fin 160, naturalProduct i j % 1021 = if i = j then 1 else 0) :
    ∀ j : Fin 160, (leftInverseWitness * minorTable) i j = (1 : M 160) i j := by
  intro j
  rw [product_eq_cast, ← ZMod.natCast_mod, h j]
  split_ifs with hij
  · simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply, hij]

theorem natural_row_zero : ∀ j : Fin 160,
    naturalProduct 0 j % 1021 = if (0 : Fin 160) = j then 1 else 0 := by
  decide +kernel

theorem witness_row_zero : ∀ j : Fin 160,
    (leftInverseWitness * minorTable) 0 j = (1 : M 160) 0 j :=
  row_of_natural_residue 0 natural_row_zero

end Brent.Paper2.Nonlinear.CrossFirstPackedWitness
