import Brent.Paper2.Residual.ActualAnchorInputData
import Brent.Paper2.Residual.ActualAnchorPhysicalWitness

/-! The original literal augmented witness, leading block, supplied inverse
and border solution, separated from all physical-coordinate replay. -/
namespace Brent.Paper2.Residual.ActualAnchor

/-- The witness table as the augmented minor over `F`. -/
def lit : Matrix (Fin 173) (Fin 173) F :=
  fun i j => (((PhysicalWitness.minorCols.getD j.val #[]).getD i.val 0 : Nat) : F)

/-- The leading block of the witness table. -/
def litTop : Matrix (Fin 172) (Fin 172) F := lit.submatrix Fin.castSucc Fin.castSucc

def leftInverse : Matrix (Fin 172) (Fin 172) F :=
  fun i k => (((PhysicalWitness.leftRows.getD i.val #[]).getD k.val 0 : Nat) : F)

def borderSolution : Matrix (Fin 172) (Fin 1) F :=
  fun i _ => ((PhysicalWitness.borderValues.getD i.val 0 : Nat) : F)

end Brent.Paper2.Residual.ActualAnchor
