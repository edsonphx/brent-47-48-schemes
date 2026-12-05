import Brent.Paper2.Residual.ActualAnchorResidualColumnCoverage
import Brent.Paper2.Residual.RationalResidualMatrixReduction

/-! Regenerate the residual coefficients from the original H columns,
spectral Jacobian, and certified spectral inverse. All equality transports
reuse the original certificates; no duplicate matrix inversion or rank
calculation is introduced. -/
namespace Brent.Paper2.Residual.PublicationResidual
open ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem spectral_inverse_eq_archive (g : Fin 9) :
    ActualAnchor.inverse (ActualAnchor.pivot (group g)) =
      ActualAnchorSpectralData.inverse g := by
  have h : ActualAnchor.inverse (ActualAnchor.pivot (group g)) *
      ActualAnchor.pivot (group g) = 1 :=
    Matrix.ext (ActualAnchor.spectral_pivot_inverse g)
  exact (Matrix.inv_eq_left_inv h).symm.trans
    (Matrix.inv_eq_left_inv (ActualAnchorSpectralData.original_left_inverse g))

def regeneratedQgroup (g : Fin 9) : Matrix (Fin 64) (Fin 84) F :=
  let j := ActualAnchor.J (group g)
  let h := ActualAnchorResidualData.columnMatrix g
  h - (j.submatrix id spectralCols * ActualAnchorSpectralData.inverse g) *
    h.submatrix spectralRows id

theorem Qgroup_regenerated (g : Fin 9) :
    ActualAnchor.Qgroup g = regeneratedQgroup g := by
  simp only [ActualAnchor.Qgroup, regeneratedQgroup, ActualAnchor.cache_eq,
    ActualAnchorResidualData.H_eq_columnMatrix, spectral_inverse_eq_archive]

def regeneratedQ : Matrix (Fin 576) (Fin 84) F :=
  let qs := Array.ofFn fun g : Fin 9 =>
    let q := regeneratedQgroup g
    Array.ofFn fun i : Fin 64 => Array.ofFn fun j : Fin 84 => q i j
  fun i j => ((qs.getD (i.val/64) #[]).getD (i.val%64) #[]).getD j.val 0

theorem Q_regenerated : ActualAnchor.Q = regeneratedQ := by
  simp only [ActualAnchor.Q, regeneratedQ, Qgroup_regenerated]

theorem regenerated_minor_binding :
    ActualAnchor.cache (regeneratedQ.submatrix minorRows id) =
      ActualAnchor.residualTable := by
  rw [← Q_regenerated]
  exact ActualAnchor.residual_eq_table

theorem residual_inverse_regenerated :
    ActualAnchor.residualInverse = ActualAnchor.residualLeft := by
  have h : ActualAnchor.residualLeft * ActualAnchor.residualMinor = 1 := by
    rw [ActualAnchor.residual_eq_table]
    exact ActualAnchor.residual_left_mul
  have h' : ActualAnchor.residualInverse * ActualAnchor.residualMinor = 1 :=
    Matrix.ext ActualAnchor.residual_inverse_entries
  exact (Matrix.inv_eq_left_inv h').symm.trans (Matrix.inv_eq_left_inv h)

theorem rational_H_archive_binding (g : Fin 9) :
    RationalReduction.MatrixBinding (RationalAnchor.H g (RationalAnchor.group g))
      (ActualAnchorResidualData.columnMatrix g) := by
  rw [← ActualAnchorResidualData.H_eq_columnMatrix g]
  exact RationalAnchorReduction.H_binding g (RationalAnchorReduction.group_binding g)

theorem rational_Q_regenerated_binding :
    RationalReduction.MatrixBinding RationalAnchor.Q regeneratedQ := by
  rw [← Q_regenerated]
  exact RationalAnchorReduction.residual_matrix_binding

theorem regenerated_Q_rank : regeneratedQ.rank = 84 := by
  rw [← Q_regenerated]
  exact ActualAnchor.rank84

end Brent.Paper2.Residual.PublicationResidual
