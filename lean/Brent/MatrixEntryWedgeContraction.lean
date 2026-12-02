import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Entrywise contraction of a transposed matrix against an alternating
outside word. The four-dimensional identity needs no inverse or unit. -/
namespace Brent.MatrixEntryWedgeContraction
open scoped BigOperators
variable {R : Type*} [CommRing R]
local notation "M" => Matrix (Fin 4) (Fin 4) R

theorem entry (A B C D X : M) :
    (A*X.transpose*B-C*X.transpose*D) 0 0 =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (B i 0*A 0 j-D i 0*C 0 j)*X i j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Fin.sum_univ_succ]
  ring

theorem subtract_diagonal (W X : M) (d : Fin 4 → R) :
    (∑ i : Fin 4, ∑ j : Fin 4, W i j*(X-Matrix.diagonal d) i j) =
      (∑ i : Fin 4, ∑ j : Fin 4, W i j*X i j) -
        ∑ i : Fin 4, W i i*d i := by
  simp [Matrix.sub_apply, Matrix.diagonal, Fin.sum_univ_succ]
  ring

theorem scalar (W X : M) (c : R) :
    (∑ i : Fin 4, ∑ j : Fin 4, W i j*(c • X) i j) =
      c*(∑ i : Fin 4, ∑ j : Fin 4, W i j*X i j) := by
  simp [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  ring

end Brent.MatrixEntryWedgeContraction
