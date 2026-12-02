import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries
import Brent.Paper2.Residual.ActualAnchorCyclicData

/-! Finite coefficient and coordinate bindings for the natural minor model.
These statements identify the existing copied scalars and selected indices
with their original providers. Power tables and derivative entries are separate.
-/

namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option maxRecDepth 16384 in
theorem coefficient_cast_eq : ∀ g : Fin 2, ∀ k : Fin 8, ∀ l : Fin 4,
    (coefficient g k l : F) = ActualAnchor.coefficient g k l := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem selected_row_eq : ∀ i : Fin 172,
    selectedRow i = (ActualAnchor.selected i).val := by
  decide +kernel

theorem parity_eq (k : Fin 8) : parity k = ActualAnchor.parity k := by
  rfl

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
