import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The original unit-determinant cancellation theorem for a matrix
kernel, separated from ideal closure and divided residual arguments.
Its qualified name, complete statement and proof are unchanged.
-/
namespace Brent.Paper2.Closure
open scoped BigOperators

section Ring
variable {R : Type*} [CommRing R]

theorem mulVec_zero_of_unit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (hdet : IsUnit M.det) (v : ι → R)
    (h : M.mulVec v = 0) : v = 0 := by
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  have hleft : (↑u⁻¹ : Matrix ι ι R)*M = 1 := by rw [← hu]; simp
  have h' := congrArg (fun w : ι → R => (↑u⁻¹ : Matrix ι ι R).mulVec w) h
  dsimp only at h'
  rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at h'
  exact h'

end Ring
end Brent.Paper2.Closure
