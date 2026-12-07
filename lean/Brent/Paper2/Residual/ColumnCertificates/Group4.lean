import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group4_block0 : ColumnBlockCertificate 4 0 := by
  decide +kernel

private theorem group4_block1 : ColumnBlockCertificate 4 1 := by
  decide +kernel

private theorem group4_block2 : ColumnBlockCertificate 4 2 := by
  decide +kernel

private theorem group4_block3 : ColumnBlockCertificate 4 3 := by
  decide +kernel

private theorem group4_block4 : ColumnBlockCertificate 4 4 := by
  decide +kernel

private theorem group4_block5 : ColumnBlockCertificate 4 5 := by
  decide +kernel

private theorem group4_block6 : ColumnBlockCertificate 4 6 := by
  decide +kernel

theorem group4_columns (b : Fin 7) : ColumnBlockCertificate 4 b := by
  fin_cases b
  · exact group4_block0
  · exact group4_block1
  · exact group4_block2
  · exact group4_block3
  · exact group4_block4
  · exact group4_block5
  · exact group4_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
