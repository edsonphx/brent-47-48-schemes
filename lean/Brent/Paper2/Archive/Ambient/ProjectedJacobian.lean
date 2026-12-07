import Brent.Paper2.Archive.Ambient.Differential

/-! The projected Jacobian on the actual sparse mark. Each column
is a single rank-one tensor; its projection is computed by applying
the three split mode projections separately. This avoids a dense
4096-by-4096 projection and checks the genuine ambient derivative. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
open scoped BigOperators

def slotTerm (j : Fin 2304) : Fin 48 := Fin.ofNat 48 (j.val/48)
def slotMode (j : Fin 2304) : Fin 3 := Fin.ofNat 3 (j.val/16)
def slotEntry (j : Fin 2304) : Fin 16 := Fin.ofNat 16 j.val

def factorVariation (j : Fin 2304) (m : Fin 3) (i : Fin 16) : Rat :=
  if m=slotMode j then if i=slotEntry j then 1 else 0
  else sparseMark (slotTerm j) m i

def projectedFactor (j : Fin 2304) (m : Fin 3) (i : Fin 16) : Rat :=
  ∑ k : Fin 8,vMark m i k*factorVariation j m (pivots m k)

def tensorIndex (k : Fin 4096) : Fin 3 → Fin 16 :=
  ![Fin.ofNat 16 (k.val/256),Fin.ofNat 16 (k.val/16),Fin.ofNat 16 k.val]

def normalEntry (j : Fin 2304) (k : Fin 4096) : Rat :=
  let i := tensorIndex k
  factorVariation j 0 (i 0)*factorVariation j 1 (i 1)*factorVariation j 2 (i 2)-
    projectedFactor j 0 (i 0)*projectedFactor j 1 (i 1)*projectedFactor j 2 (i 2)

def normalInt (j : Fin 2304) (k : Fin 4096) : Int :=
  let i := tensorIndex k
  red (factorVariation j 0 (i 0))*red (factorVariation j 1 (i 1))*red (factorVariation j 2 (i 2))-
    red (projectedFactor j 0 (i 0))*red (projectedFactor j 1 (i 1))*red (projectedFactor j 2 (i 2))

def normalRow (j : Fin 2304) : Brent.SparseRow.Row :=
  let v := Array.ofFn fun m : Fin 3 => Array.ofFn fun i : Fin 16 => red (factorVariation j m i)
  let p := Array.ofFn fun m : Fin 3 => Array.ofFn fun i : Fin 16 => red (projectedFactor j m i)
  let get (a : Array (Array Int)) (m : Nat) (i : Fin 16) := (a.getD m #[]).getD i.val 0
  Brent.SparseRow.ofIndexed fun k : Fin 4096 =>
    let i := tensorIndex k
    (k.val,(get v 0 (i 0)*get v 1 (i 1)*get v 2 (i 2)-
      get p 0 (i 0)*get p 1 (i 1)*get p 2 (i 2)))

def normalTrace : Trace 2304 4096 1805 := build 3 normalRow

end Brent.Paper2.Archive.AmbientChart.Differential
