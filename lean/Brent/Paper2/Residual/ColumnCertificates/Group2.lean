import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group2_block0 : ColumnBlockCertificate 2 0 := by
  decide +kernel

private theorem group2_block1 : ColumnBlockCertificate 2 1 := by
  decide +kernel

private theorem group2_block2 : ColumnBlockCertificate 2 2 := by
  decide +kernel

private theorem group2_block3 : ColumnBlockCertificate 2 3 := by
  decide +kernel

private theorem group2_block4 : ColumnBlockCertificate 2 4 := by
  decide +kernel

private theorem group2_block5 : ColumnBlockCertificate 2 5 := by
  decide +kernel

private theorem group2_block6 : ColumnBlockCertificate 2 6 := by
  decide +kernel

theorem group2_columns (b : Fin 7) : ColumnBlockCertificate 2 b := by
  fin_cases b
  · exact group2_block0
  · exact group2_block1
  · exact group2_block2
  · exact group2_block3
  · exact group2_block4
  · exact group2_block5
  · exact group2_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
