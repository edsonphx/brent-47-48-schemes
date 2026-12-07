import Brent.Arithmetic.RangeSumSupport
import Brent.Paper2.Residual.ActualAnchorNaturalWitnessBorder

/-! The full original column dot product reduces to its last eight terms by
the independently checked support theorem. No inverse row is recomputed. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

def columnProduct (i : Fin 172) : Nat :=
  ((List.range 172).map fun k =>
    NaturalProduct.naturalEntry NaturalProduct.inverseRows i.val k *
      minorCol172.getD k 0).sum

theorem column_product_eq_sparse (i : Fin 172) :
    columnProduct i = sparseProduct i := by
  have hz : ∀ k, k < 164 →
      NaturalProduct.naturalEntry NaturalProduct.inverseRows i.val k *
        minorCol172.getD k 0 = 0 := by
    intro k hk
    have hbound : k < 172 := Nat.lt_trans hk (by decide)
    rcases column_support ⟨k, hbound⟩ with hge | hzero
    · exact False.elim ((Nat.not_le_of_lt hk) hge)
    · rw [hzero, Nat.mul_zero]
  exact Brent.Arithmetic.RangeSumSupport.sum_range_eq_tail
    (fun k => NaturalProduct.naturalEntry NaturalProduct.inverseRows i.val k *
      minorCol172.getD k 0) 164 8 hz

theorem column_product_residue (i : Fin 172) :
    columnProduct i % 3943 = borderValues.getD i.val 0 := by
  rw [column_product_eq_sparse]
  exact solution_residue i

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder
