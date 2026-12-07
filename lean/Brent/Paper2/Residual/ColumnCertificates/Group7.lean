import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group7_block0 : ColumnBlockCertificate 7 0 := by
  decide +kernel

private theorem group7_block1 : ColumnBlockCertificate 7 1 := by
  decide +kernel

private theorem group7_block2 : ColumnBlockCertificate 7 2 := by
  decide +kernel

private theorem group7_block3 : ColumnBlockCertificate 7 3 := by
  decide +kernel

private theorem group7_block4 : ColumnBlockCertificate 7 4 := by
  decide +kernel

private theorem group7_block5 : ColumnBlockCertificate 7 5 := by
  decide +kernel

private theorem group7_block6 : ColumnBlockCertificate 7 6 := by
  decide +kernel

theorem group7_columns (b : Fin 7) : ColumnBlockCertificate 7 b := by
  fin_cases b
  · exact group7_block0
  · exact group7_block1
  · exact group7_block2
  · exact group7_block3
  · exact group7_block4
  · exact group7_block5
  · exact group7_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
