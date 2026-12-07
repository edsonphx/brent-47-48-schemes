import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group1_block0 : ColumnBlockCertificate 1 0 := by
  decide +kernel

private theorem group1_block1 : ColumnBlockCertificate 1 1 := by
  decide +kernel

private theorem group1_block2 : ColumnBlockCertificate 1 2 := by
  decide +kernel

private theorem group1_block3 : ColumnBlockCertificate 1 3 := by
  decide +kernel

private theorem group1_block4 : ColumnBlockCertificate 1 4 := by
  decide +kernel

private theorem group1_block5 : ColumnBlockCertificate 1 5 := by
  decide +kernel

private theorem group1_block6 : ColumnBlockCertificate 1 6 := by
  decide +kernel

theorem group1_columns (b : Fin 7) : ColumnBlockCertificate 1 b := by
  fin_cases b
  · exact group1_block0
  · exact group1_block1
  · exact group1_block2
  · exact group1_block3
  · exact group1_block4
  · exact group1_block5
  · exact group1_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
