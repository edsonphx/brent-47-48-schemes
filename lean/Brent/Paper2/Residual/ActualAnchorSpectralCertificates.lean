import Brent.Paper2.Residual.ActualAnchorSpectralPivotBinding
import Brent.Paper2.Residual.ActualAnchorSpectralProduct
import Brent.Paper2.Residual.CertifiedInverse

/-! Unconditional left inverses and nonzero determinants for all nine
original spectral pivots. These conclusions use the checked original
matrix binding and the exact product certificates. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralData
open ActualAnchor
set_option Elab.async false
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem original_left_inverse (g : Fin 9) :
    inverse g * ActualAnchor.pivot (group g) = 1 := by
  rw [pivot_binding, inverse_mul_pivot]

theorem original_pivot_nonzero (g : Fin 9) :
    (ActualAnchor.pivot (group g)).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det (original_left_inverse g)
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h
  exact zero_ne_one h

theorem canonical_inverse_binding (g : Fin 9) :
    InverseReplay.certified (ActualAnchor.pivot (group g)) = inverse g :=
  InverseReplay.certified_of_left _ _ (original_left_inverse g)

theorem original_right_inverse (g : Fin 9) :
    ActualAnchor.pivot (group g) * inverse g = 1 := by
  rw [← canonical_inverse_binding]
  exact InverseReplay.certified_right _ (original_pivot_nonzero g)

end Brent.Paper2.Residual.ActualAnchorSpectralData
