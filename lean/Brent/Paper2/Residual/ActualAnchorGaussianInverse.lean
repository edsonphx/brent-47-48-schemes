import Brent.Paper2.Residual.ActualAnchorSpectralCertificates
import Brent.Paper2.Residual.GaussianInverseCorrectness

/-! Bind the unchanged Gaussian output to all nine independently checked
spectral inverse witnesses. Generic correctness supplies the algorithm's
left-inverse identity, and uniqueness identifies its exact value. -/
namespace Brent.Paper2.Residual.ActualAnchorGaussianInverse

open ActualAnchor
set_option Elab.async false
private local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem original_inverse_binding (g : Fin 9) :
    ActualAnchor.inverse (ActualAnchor.pivot (group g)) =
      ActualAnchorSpectralData.inverse g := by
  rw [ActualAnchor.inverse_eq]
  have h := GaussianEliminationStages.inverse_mul_of_left_inverse
    (ActualAnchor.pivot (group g)) (ActualAnchorSpectralData.inverse g)
    (ActualAnchorSpectralData.original_left_inverse g)
  calc
    InverseReplay.inverse (ActualAnchor.pivot (group g)) =
        (ActualAnchor.pivot (group g))⁻¹ := (Matrix.inv_eq_left_inv h).symm
    _ = ActualAnchorSpectralData.inverse g :=
      Matrix.inv_eq_left_inv (ActualAnchorSpectralData.original_left_inverse g)

theorem original_inverse_product (g : Fin 9) :
    ActualAnchor.inverse (ActualAnchor.pivot (group g)) *
      ActualAnchor.pivot (group g) = 1 := by
  rw [original_inverse_binding]
  exact ActualAnchorSpectralData.original_left_inverse g

theorem original_inverse_entries (g : Fin 9) (i j : Fin 46) :
    (ActualAnchor.inverse (ActualAnchor.pivot (group g)) *
      ActualAnchor.pivot (group g)) i j =
        (1 : Matrix (Fin 46) (Fin 46) F) i j :=
  congrArg (fun M : Matrix (Fin 46) (Fin 46) F => M i j)
    (original_inverse_product g)

end Brent.Paper2.Residual.ActualAnchorGaussianInverse
