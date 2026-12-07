import Brent.Paper2.Residual.RationalNormal
import Brent.Paper2.Residual.RationalNormalSolve

/-! Close the existing conditional uniqueness theorem using the actual
checked pivot and residual identities, not a second arithmetic replay.
The normalization is the four specified rational free coordinates;
this is not equality with an archived lift using different rational seeds. -/
namespace Brent.Paper2.Residual.RationalAnchor
open Brent.Paper2.Nonlinear.Receiving

theorem normalVector_unique_normalized :
    ∃! v : Fin 64 → Rat,
      (∀ j : Fin 4, v (freeCols j) = freeValues j) ∧
      (∀ i : Fin 144, residualOf v i = 0) := by
  refine ⟨normalVector,
    ⟨normalVector_freeCols, normal_residuals_zero⟩, ?_⟩
  intro v hv
  exact (normalVector_eq_of_residuals v
    (Matrix.ext normal_pivot_checked) hv.1 hv.2).symm

theorem normalized_solution_regenerates (v : Fin 64 → Rat)
    (hf : ∀ j : Fin 4, v (freeCols j) = freeValues j)
    (hr : ∀ i : Fin 144, residualOf v i = 0) :
    v = normalVector :=
  (normalVector_eq_of_residuals v
    (Matrix.ext normal_pivot_checked) hf hr).symm

end Brent.Paper2.Residual.RationalAnchor
