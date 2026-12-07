import Brent.Paper2.PackedTrace
import Brent.Paper2.Orbit.Coefficients

/-! Symmetry orbit lower bound through the actual binary decompositions.
A generator is a vertex matrix unit or one of the two term scalings.
The parameter family is exact, not a formal addition of tangent vectors. -/
namespace Brent.Paper2.Orbit
open Brent.PackedRank

def original (p : BinaryPoint) (g : Generator 47) : SparseRow.Row :=
  SparseRow.ofIndexed (fun i : Fin 2256 =>
    (i.val,coefficient (binaryInt p) g ((variableNumber 47).symm i)))

theorem original_correct (p : BinaryPoint) (g : Generator 47) (x : Variable Vertex Term47) :
    SparseRow.coefficient (variableNumber 47 x).val (original p g) =
      coefficient (binaryInt p) g x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def orbitTrace (p : BinaryPoint) : Trace 142 2256 139 := build 2 (original p)


end Brent.Paper2.Orbit
