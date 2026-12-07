import Brent.Paper2.Residual.ColumnCertificates.Group0
import Brent.Paper2.Residual.ColumnCertificates.Group1
import Brent.Paper2.Residual.ColumnCertificates.Group2
import Brent.Paper2.Residual.ColumnCertificates.Group3
import Brent.Paper2.Residual.ColumnCertificates.Group4
import Brent.Paper2.Residual.ColumnCertificates.Group5
import Brent.Paper2.Residual.ColumnCertificates.Group6
import Brent.Paper2.Residual.ColumnCertificates.Group7
import Brent.Paper2.Residual.ColumnCertificates.Group8

namespace Brent.Paper2.Residual.ActualAnchorResidualData
open ActualAnchor

theorem all_column_blocks (g : Fin 9) (b : Fin 7) :
    ColumnBlockCertificate g b := by
  fin_cases g
  · exact group0_columns b
  · exact group1_columns b
  · exact group2_columns b
  · exact group3_columns b
  · exact group4_columns b
  · exact group5_columns b
  · exact group6_columns b
  · exact group7_columns b
  · exact group8_columns b

/-- Every one of the 48,384 H entries is checked against the stored
ordered packed table, using the original reconstructed column formula. -/
theorem H_eq_columnMatrix (g : Fin 9) :
    H g (group g) = columnMatrix g := by
  ext i e
  rw [H_entry]
  obtain ⟨b,r,hr⟩ := columnBlockIndex_complete e
  simpa only [hr] using all_column_blocks g b r i

end Brent.Paper2.Residual.ActualAnchorResidualData
