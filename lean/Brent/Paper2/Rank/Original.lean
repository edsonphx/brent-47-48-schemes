import Brent.Paper2.Jacobian

/-! Original sparse Jacobian columns, independent of elimination traces. -/
namespace Brent.Paper2

def binaryOriginal (p : BinaryPoint) (i : Fin 2256) : SparseRow.Row :=
  sparseJacobianColumn (binaryInt p) ((variableNumber 47).symm i)

def dpsOriginal (i : Fin 2304) : SparseRow.Row :=
  sparseJacobianColumn dps48Int ((variableNumber 48).symm i)

end Brent.Paper2
