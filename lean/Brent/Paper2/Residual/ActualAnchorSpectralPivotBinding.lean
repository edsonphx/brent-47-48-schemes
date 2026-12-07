import Brent.Paper2.Residual.ActualAnchorSpectralCoordinates
import Brent.Paper2.Residual.ActualAnchorSpectralProducts
import Brent.Paper2.Spectral.JacobianCoordinates

/-! Bind the compact pivot tables to the original selected rows and
columns of the actual spectral Jacobian. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralData
open ActualAnchor
open Brent.Paper2.Spectral.TransferJacobian
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def sparsePivot (g : Fin 9) : Matrix (Fin 46) (Fin 46) F :=
  (sparseJac (coefficient g 3) (coefficient g 4)
    (product g 0) (product g 1) (product g 2) (product g 3)).submatrix
      spectralRows spectralCols

theorem original_pivot_eq_sparse (g : Fin 9) :
    ActualAnchor.pivot (group g) = sparsePivot g := by
  simp only [ActualAnchor.pivot, ActualAnchor.J, ActualAnchor.cache_eq,
    a_binding, b_binding, c_binding, X_binding, Z_binding, jac_eq_sparse,
    cZ_binding, Zc_binding, aX_binding, Xa_binding, sparsePivot]

private theorem sparse_pivot_zero : ∀ i j : Fin 46,
    sparsePivot 0 i j = pivot 0 i j := by decide +kernel

private theorem sparse_pivot_one : ∀ i j : Fin 46,
    sparsePivot 1 i j = pivot 1 i j := by decide +kernel

private theorem sparse_pivot_two : ∀ i j : Fin 46,
    sparsePivot 2 i j = pivot 2 i j := by decide +kernel

private theorem sparse_pivot_three : ∀ i j : Fin 46,
    sparsePivot 3 i j = pivot 3 i j := by decide +kernel

private theorem sparse_pivot_four : ∀ i j : Fin 46,
    sparsePivot 4 i j = pivot 4 i j := by decide +kernel

private theorem sparse_pivot_five : ∀ i j : Fin 46,
    sparsePivot 5 i j = pivot 5 i j := by decide +kernel

private theorem sparse_pivot_six : ∀ i j : Fin 46,
    sparsePivot 6 i j = pivot 6 i j := by decide +kernel

private theorem sparse_pivot_seven : ∀ i j : Fin 46,
    sparsePivot 7 i j = pivot 7 i j := by decide +kernel

private theorem sparse_pivot_eight : ∀ i j : Fin 46,
    sparsePivot 8 i j = pivot 8 i j := by decide +kernel

theorem pivot_binding (g : Fin 9) :
    ActualAnchor.pivot (group g) = pivot g := by
  rw [original_pivot_eq_sparse]
  ext i j
  fin_cases g
  · exact sparse_pivot_zero i j
  · exact sparse_pivot_one i j
  · exact sparse_pivot_two i j
  · exact sparse_pivot_three i j
  · exact sparse_pivot_four i j
  · exact sparse_pivot_five i j
  · exact sparse_pivot_six i j
  · exact sparse_pivot_seven i j
  · exact sparse_pivot_eight i j

end Brent.Paper2.Residual.ActualAnchorSpectralData
