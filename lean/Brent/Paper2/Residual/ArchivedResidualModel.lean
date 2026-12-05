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

/-- Skip both zero factors. In particular, a zero sparse Jacobian
entry does not require reading the corresponding inverse entry. -/
private def sparseNaturalMul (a b : Nat) : Nat :=
  if a = 0 then 0 else if b = 0 then 0 else a * b

private theorem sparseNaturalMul_eq (a b : Nat) :
    sparseNaturalMul a b = a * b := by
  unfold sparseNaturalMul
  split_ifs <;> simp_all

/-- Accumulate nonnegative representatives in Nat and reduce only at
the end of the dot product. This is valid without a magnitude bound:
Nat is exact and the cast to ZMod preserves finite sums and products. -/
private def sparseDot {n : Nat} (x y : Fin n → F) : F :=
  ((∑ k : Fin n, sparseNaturalMul (x k).val (y k).val : Nat) : F)

private theorem sparseDot_eq {n : Nat} (x y : Fin n → F) :
    sparseDot x y = ∑ k : Fin n, x k * y k := by
  simp only [sparseDot, sparseNaturalMul_eq, Nat.cast_sum, Nat.cast_mul,
    ZMod.natCast_zmod_val]

/-- Cache the selected Jacobian row before forming the spectral
elimination row. The second stage reuses that elimination row for all
84 columns. Both dot products avoid multiplication by zero and
intermediate field reductions. -/
def compactRow (g : Fin 9) (i : Fin 64) : Array F :=
  let h := ActualAnchorResidualData.columnMatrix g
  let jrow := Array.ofFn fun k : Fin 46 =>
    compactJacobian g i (spectralCols k)
  let a := Array.ofFn fun k : Fin 46 =>
    sparseDot (fun l => jrow.getD l.val 0)
      (fun l => ActualAnchorSpectralData.inverse g l k)
  Array.ofFn fun j : Fin 84 =>
    h i j - sparseDot (fun k : Fin 46 => a.getD k.val 0)
      (fun k => h (spectralRows k) j)

theorem compactRow_entry (g : Fin 9) (i : Fin 64) (j : Fin 84) :
    (compactRow g i).getD j.val 0 = compactQgroup g i j := by
  simp [compactRow, compactQgroup, sparseDot_eq, Array.getD, Fin.isLt,
    Matrix.mul_apply, Matrix.submatrix_apply]

abbrev ExtraRowCertificate (a : Fin 78) : Prop :=
  compactRow (extraGroup a) (extraLocal a) = Array.ofFn (extraValue a)

end Brent.Paper2.Residual.ArchivedResidual
