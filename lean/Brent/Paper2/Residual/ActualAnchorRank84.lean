import Brent.Paper2.Residual.ActualAnchorCoefficient
import Brent.Census.Minors

/-! Reconstructed actual coefficient matrix, not a stored rank receipt.
Independent arithmetic replay gives signed minor 1785 modulo 3943.
The Lean script checks a left inverse of the reconstructed minor.
It is intentionally not yet compiled. -/
namespace Brent.Paper2.Residual.ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem spectral_pivot_inverse : ∀ g : Fin 9, ∀ i j : Fin 46,
    let A := pivot (group g)
    (inverse A*A) i j=(1 : Matrix (Fin 46) (Fin 46) F) i j := by decide
def residualInverse := inverse residualMinor
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem residual_inverse_entries : ∀ i j : Fin 84,
    (residualInverse*residualMinor) i j=
      (1 : Matrix (Fin 84) (Fin 84) F) i j := by decide
theorem residual_minor_ne_zero : residualMinor.det≠0 := by
  apply Residual.InverseReplay.det_nonzero
  rw [← inverse_eq]
  exact Matrix.ext residual_inverse_entries
theorem rank84 : Q.rank=84 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width Q
  · by_contra hn
    apply residual_minor_ne_zero
    rw [residualMinor,cache_eq]
    exact Census.Minors.det_submatrix_eq_zero Q minorRows id (by omega)
end Brent.Paper2.Residual.ActualAnchor
