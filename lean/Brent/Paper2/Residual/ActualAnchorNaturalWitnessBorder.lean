import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Core arithmetic for the original witness border. The selected column has
eight nonzero entries and the selected row has three; every support claim and
residue below is checked against the unchanged literal witness data. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def sparseProduct (i : Fin 172) : Nat :=
  ((List.range 8).map fun k =>
    NaturalProduct.naturalEntry NaturalProduct.inverseRows i.val (164 + k) *
      minorCol172.getD (164 + k) 0).sum

theorem column_support : ∀ i : Fin 172,
    164 ≤ i.val ∨ minorCol172.getD i.val 0 = 0 := by
  decide +kernel

theorem solution_residue : ∀ i : Fin 172,
    sparseProduct i % 3943 = borderValues.getD i.val 0 := by
  decide +kernel

theorem row_support : ∀ j : Fin 172,
    (j.val = 65 ∨ j.val = 66 ∨ j.val = 67) ∨
      (minorCols.getD j.val #[]).getD 172 0 = 0 := by
  decide +kernel

def sparseRowProduct : Nat :=
  minorCol65.getD 172 0 * borderValues.getD 65 0 +
    minorCol66.getD 172 0 * borderValues.getD 66 0 +
      minorCol67.getD 172 0 * borderValues.getD 67 0

theorem row_product_residue : sparseRowProduct % 3943 = 1891 := by
  decide +kernel

theorem corner_zero : minorCol172.getD 172 0 = 0 := by
  decide +kernel

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder
