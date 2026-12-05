import Brent.Paper2.Geometry.ActualJacobianKernelData
import Brent.Paper2.Geometry.ActualJacobianKernelDecoded
import Brent.Paper2.PackedField
import Brent.Paper2.Orbit.DPS48Original
import Brent.Paper2.OriginalJacobian
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Shared exact definitions for independent Jacobian certificate modules. -/
namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

def decodeRow (i : Fin 10) : SparseRow.Row :=
  ((split 46 ((packed.getD i.val "").toList.map Char.toNat)).filter
    (fun xs => !xs.isEmpty)).map
      (fun xs => (number (xs.take 2),signed (number (xs.drop 2))))

def dense (i : Fin 10) : Array Int :=
  (decodeRow i).foldl (fun a p => a.set! p.1 p.2) (Array.replicate 2304 0)

/-- The explicitly decoded rows are bound to the original integer decoder
before they are used in either the exact product or the rank replay. -/
def cachedDense (i : Fin 10) : Array Int :=
  ![Decoded.vector0, Decoded.vector1, Decoded.vector2, Decoded.vector3, Decoded.vector4, Decoded.vector5, Decoded.vector6, Decoded.vector7, Decoded.vector8, Decoded.vector9] i

/-- The same integral product, using an explicitly supplied decoded row.
The indices, factors, term order and arithmetic are unchanged. -/
def evaluatedDense (v : Array Int) (e : E48) : Int :=
  ∑ s : Fin 48,
    (dps48Int.v s e.2.1 * dps48Int.w s e.2.2 *
        v.getD (variableNumber 48 (s,.u,e.1)).val 0 +
     dps48Int.u s e.1 * dps48Int.w s e.2.2 *
        v.getD (variableNumber 48 (s,.v,e.2.1)).val 0 +
     dps48Int.u s e.1 * dps48Int.v s e.2.1 *
        v.getD (variableNumber 48 (s,.w,e.2.2)).val 0)
end Brent.Paper2.ActualJacobianKernel
