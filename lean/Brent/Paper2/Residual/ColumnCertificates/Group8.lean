import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group8_block0 : ColumnBlockCertificate 8 0 := by
  decide +kernel

private theorem group8_block1 : ColumnBlockCertificate 8 1 := by
  decide +kernel

private theorem group8_block2 : ColumnBlockCertificate 8 2 := by
  decide +kernel

private theorem group8_block3 : ColumnBlockCertificate 8 3 := by
  decide +kernel

private theorem group8_block4 : ColumnBlockCertificate 8 4 := by
  decide +kernel

private theorem group8_block5 : ColumnBlockCertificate 8 5 := by
  decide +kernel

private theorem group8_block6 : ColumnBlockCertificate 8 6 := by
  decide +kernel

theorem group8_columns (b : Fin 7) : ColumnBlockCertificate 8 b := by
  fin_cases b
  · exact group8_block0
  · exact group8_block1
  · exact group8_block2
  · exact group8_block3
  · exact group8_block4
  · exact group8_block5
  · exact group8_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
