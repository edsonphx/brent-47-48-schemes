import Brent.Paper2.Archive.Ambient.ProjectedInverse.Selection

/-! The actual selected minor, evaluated using the same cached factors as
normalRow. Its coordinates are proved equal to normalInt on the selected
original variables and equations. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential

def normalMinorRow (i : Fin 1805) : Brent.SparseRow.Row :=
  let j := normalInverseRows i
  let v := Array.ofFn fun m : Fin 3 => Array.ofFn fun k : Fin 16 => red (factorVariation j m k)
  let p := Array.ofFn fun m : Fin 3 => Array.ofFn fun k : Fin 16 => red (projectedFactor j m k)
  let get (a : Array (Array Int)) (m : Nat) (k : Fin 16) := (a.getD m #[]).getD k.val 0
  Brent.SparseRow.ofIndexed fun k : Fin 1805 =>
    let x := tensorIndex (normalInverseCols k)
    (k.val,(get v 0 (x 0)*get v 1 (x 1)*get v 2 (x 2)-
      get p 0 (x 0)*get p 1 (x 1)*get p 2 (x 2)))

theorem normalMinorRow_entry (i k : Fin 1805) :
    Brent.SparseRow.coefficient k.val (normalMinorRow i) =
      normalInt (normalInverseRows i) (normalInverseCols k) := by
  rw [normalMinorRow,Brent.SparseRow.coefficient_ofIndexed]
  simp [normalInt,Fin.val_inj]

end Brent.Paper2.Archive.AmbientChart.Differential
