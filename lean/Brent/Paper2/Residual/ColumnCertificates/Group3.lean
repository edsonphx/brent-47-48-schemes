import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group3_block0 : ColumnBlockCertificate 3 0 := by
  decide +kernel

private theorem group3_block1 : ColumnBlockCertificate 3 1 := by
  decide +kernel

private theorem group3_block2 : ColumnBlockCertificate 3 2 := by
  decide +kernel

private theorem group3_block3 : ColumnBlockCertificate 3 3 := by
  decide +kernel

private theorem group3_block4 : ColumnBlockCertificate 3 4 := by
  decide +kernel

private theorem group3_block5 : ColumnBlockCertificate 3 5 := by
  decide +kernel

private theorem group3_block6 : ColumnBlockCertificate 3 6 := by
  decide +kernel

theorem group3_columns (b : Fin 7) : ColumnBlockCertificate 3 b := by
  fin_cases b
  · exact group3_block0
  · exact group3_block1
  · exact group3_block2
  · exact group3_block3
  · exact group3_block4
  · exact group3_block5
  · exact group3_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
