import Brent.Arithmetic.PackedNaturalDot
import Brent.Paper2.Nonlinear.PackedModularWitness

/-! A packed column converts one original natural matrix product to a packed dot
product. The digit hypothesis concerns only that chosen column. -/
namespace Brent.Paper2.Nonlinear.PackedColumnDot

open Brent.Arithmetic
open scoped BigOperators

theorem naturalProduct_eq_dot {n : Nat} (left right : Array Nat)
    (i j : Fin n) (column : Nat)
    (hcolumn : ∀ k : Fin n,
      PackedNaturalDot.digit 10 column k.val =
        PackedModular.naturalEntry right k.val j.val) :
    PackedModular.naturalProduct left right i j =
      PackedNaturalDot.dot 10 n (left.getD i.val 0) column := by
  unfold PackedModular.naturalProduct
  rw [PackedNaturalDot.dot_eq_sum_range]
  have hrange : (List.range n).Nodup := List.nodup_range
  rw [← List.sum_toFinset _ hrange, List.toFinset_range, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro k _
  change PackedModular.naturalEntry left i.val k.val *
      PackedModular.naturalEntry right k.val j.val =
    PackedModular.naturalEntry left i.val k.val *
      PackedNaturalDot.digit 10 column k.val
  exact congrArg (fun x : Nat => PackedModular.naturalEntry left i.val k.val * x)
    (hcolumn k).symm

end Brent.Paper2.Nonlinear.PackedColumnDot
