import Brent.Paper2.Residual.ArchivedResidualData
import Brent.Paper2.Residual.ActualAnchorSpectralProducts
import Brent.Paper2.Residual.ActualAnchorResidualColumnData
import Brent.Paper2.Spectral.JacobianCoordinates

/-! Row-wise regeneration using already bound sparse Jacobian coefficients,
the literal spectral inverse and the complete H table. No inverse solver,
rank search or repeated physical-reference construction in these checks. -/
namespace Brent.Paper2.Residual.ArchivedResidual
open ActualAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian

def compactJacobian (g : Fin 9) : Matrix (Fin 64) (Fin 64) F :=
  sparseJac (ActualAnchorSpectralData.coefficient g 3)
    (ActualAnchorSpectralData.coefficient g 4)
    (ActualAnchorSpectralData.product g 0) (ActualAnchorSpectralData.product g 1)
    (ActualAnchorSpectralData.product g 2) (ActualAnchorSpectralData.product g 3)

def compactQgroup (g : Fin 9) : Matrix (Fin 64) (Fin 84) F :=
  let h := ActualAnchorResidualData.columnMatrix g
  h - ((compactJacobian g).submatrix id spectralCols *
    ActualAnchorSpectralData.inverse g) * h.submatrix spectralRows id

def compactRow (g : Fin 9) (i : Fin 64) : Array F :=
  let h := ActualAnchorResidualData.columnMatrix g
  let a := Array.ofFn fun k : Fin 46 =>
    ((compactJacobian g).submatrix id spectralCols *
      ActualAnchorSpectralData.inverse g) i k
  Array.ofFn fun j : Fin 84 =>
    h i j - ∑ k : Fin 46, (a.getD k.val 0) * h (spectralRows k) j

theorem compactRow_entry (g : Fin 9) (i : Fin 64) (j : Fin 84) :
    (compactRow g i).getD j.val 0 = compactQgroup g i j := by
  simp [compactRow, compactQgroup, Array.getD, Fin.isLt, Matrix.mul_apply]

abbrev ExtraRowCertificate (a : Fin 78) : Prop :=
  compactRow (extraGroup a) (extraLocal a) = Array.ofFn (extraValue a)

end Brent.Paper2.Residual.ArchivedResidual
