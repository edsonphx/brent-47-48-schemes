import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Equality of finite matrices from a leading block and its border

A rectangular finite matrix is determined by its leading block, final row,
and the remaining entries of its final column. This lets an augmented
matrix reuse a checked leading block without repeating its entry checks.
No algebraic structure or positive-dimension hypothesis is required.
-/

namespace Brent.LinearAlgebra.FiniteMatrixBorder

theorem eq_of_leading_and_border {α : Type*} {n m : Nat}
    (A B : Matrix (Fin (n + 1)) (Fin (m + 1)) α)
    (hleading : A.submatrix Fin.castSucc Fin.castSucc =
      B.submatrix Fin.castSucc Fin.castSucc)
    (hlastRow : ∀ j, A (Fin.last n) j = B (Fin.last n) j)
    (hlastCol : ∀ i : Fin n,
      A i.castSucc (Fin.last m) = B i.castSucc (Fin.last m)) :
    A = B := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases (hlastRow j) (fun i' => ?_) i
  exact Fin.lastCases (hlastCol i')
    (fun j' => congrFun (congrFun hleading i') j') j

end Brent.LinearAlgebra.FiniteMatrixBorder
