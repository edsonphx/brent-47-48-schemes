import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group0_block0 : ColumnBlockCertificate 0 0 := by
  decide +kernel

private theorem group0_block1 : ColumnBlockCertificate 0 1 := by
  decide +kernel

private theorem group0_block2 : ColumnBlockCertificate 0 2 := by
  decide +kernel

private theorem group0_block3 : ColumnBlockCertificate 0 3 := by
  decide +kernel

private theorem group0_block4 : ColumnBlockCertificate 0 4 := by
  decide +kernel

private theorem group0_block5 : ColumnBlockCertificate 0 5 := by
  decide +kernel

private theorem group0_block6 : ColumnBlockCertificate 0 6 := by
  decide +kernel

theorem group0_columns (b : Fin 7) : ColumnBlockCertificate 0 b := by
  fin_cases b
  · exact group0_block0
  · exact group0_block1
  · exact group0_block2
  · exact group0_block3
  · exact group0_block4
  · exact group0_block5
  · exact group0_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
