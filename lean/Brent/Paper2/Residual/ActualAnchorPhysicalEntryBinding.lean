import Brent.Paper2.Residual.ActualAnchorNaturalEntryTransport
import Brent.Paper2.Residual.ActualAnchorNaturalMinorAssembly
import Brent.Paper2.Residual.ActualAnchorPhysicalWitnessPacked

/-! Bind the original physical minor to its unchanged literal witness.
The proof composes the actual derivative formula, existing natural row
residues, and the already separated literal-table compatibility. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTransport
open PhysicalMinorCertificate

/-- The original physical entry equals the original literal witness entry. -/
theorem physical_entry_eq_literal (i j : Fin 172) :
    physicalMinor i j=litTop i j := by
  rw [physical_entry_eq_natural]
  change (NaturalMinor.value i j : F)=
    (((PhysicalWitness.minorCols.getD j.val #[]).getD i.val 0 : Nat) : F)
  rw [PhysicalWitness.minor_entries_eq_packed i j]
  rw [← ZMod.natCast_mod,NaturalMinorAssembly.residue,ZMod.natCast_mod]

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTransport
