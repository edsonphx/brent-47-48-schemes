import Brent.Paper2.SourceProvenance.CatalogueBindings

/-! The literal upstream rational SMS representation is bound directly
to the original DPS48 integral point, not merely to a catalogue orbit
representative. The source factors' denominator products also agree
with the normalization used by the manuscript. -/
namespace Brent.Paper2.SourceProvenance
open Brent.Paper2.Early.Catalogue18

theorem original_dps48_packed_binding :
    rational.sourceRows = dps48PackedRows := by rfl

theorem original_dps48_table_binding :
    rational.sourceTable = Brent.Paper2.dps48Table := by
  rw [rational.sourceTable, original_dps48_packed_binding,
    ← dps48Table_eq_unpackTable]

theorem catalogue_rational_eq_original :
    Brent.Paper2.Early.Catalogue18.rational.table =
      Brent.Paper2.dps48Table :=
  rational.table_binding.symm.trans original_dps48_table_binding

theorem factor_scale_product (p : SMSPresentation) :
    ((factorDenominator p 0 * factorDenominator p 1 *
      factorDenominator p 2 : Int) : Rat) = tensorScale p := by
  cases p <;> decide

end Brent.Paper2.SourceProvenance
