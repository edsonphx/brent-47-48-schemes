import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Invertibility of the two parity blocks of an interleaved row basis.

The rows retain their original order inside each parity. Reindexing the
eight rows as `0,2,4,6,1,3,5,7` exposes the two diagonal blocks; their
invertibility follows from that of the full matrix over any commutative
ring. There is no determinant expansion or specialization argument.
-/
namespace Brent.Paper2.Nonlinear.InterleavedParityBasis

variable {R : Type*} [CommRing R]

private def parityOrder : Equiv.Perm (Fin 8) where
  toFun := ![0,2,4,6,1,3,5,7]
  invFun := ![0,4,1,5,2,6,3,7]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The transpose convention agrees with a matrix whose columns are
the successive parity-selected Krylov rows. -/
def parityBlock (P : Matrix (Fin 8) (Fin 8) R) (e : Fin 2) :
    Matrix (Fin 4) (Fin 4) R := fun i j =>
  P ⟨2*j.val+e.val,by have := j.isLt; have := e.isLt; omega⟩
    (Fin.ofNat 8 (i.val+4*e.val))

/-- Each parity-selected square block is a unit once the full row
basis is a unit and its opposite-parity entries vanish. -/
theorem parityBlock_isUnit (P : Matrix (Fin 8) (Fin 8) R)
    (hP : IsUnit P)
    (hs : ∀ i j : Fin 8, i.val%2≠j.val/4 → P i j=0)
    (e : Fin 2) : IsUnit (parityBlock P e) := by
  let rows : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv.trans parityOrder
  let cols : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have hb : P.submatrix rows cols=
      Matrix.fromBlocks (parityBlock P 0).transpose 0 0
        (parityBlock P 1).transpose := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> exact hs _ _ (by decide)
    · fin_cases i <;> fin_cases j <;> exact hs _ _ (by decide)
    · fin_cases i <;> fin_cases j <;> rfl
  have hu := (Matrix.isUnit_submatrix_equiv rows cols).mpr hP
  rw [hb] at hu
  have hd := Matrix.isUnit_fromBlocks_zero₂₁.mp hu
  fin_cases e
  · exact (Matrix.isUnit_transpose _).mp hd.1
  · exact (Matrix.isUnit_transpose _).mp hd.2

end Brent.Paper2.Nonlinear.InterleavedParityBasis
