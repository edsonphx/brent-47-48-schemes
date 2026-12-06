import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group5_block0 : ColumnBlockCertificate 5 0 := by
  decide +kernel

private theorem group5_block1 : ColumnBlockCertificate 5 1 := by
  decide +kernel

private theorem group5_block2 : ColumnBlockCertificate 5 2 := by
  decide +kernel

private theorem group5_block3 : ColumnBlockCertificate 5 3 := by
  decide +kernel

private theorem group5_block4 : ColumnBlockCertificate 5 4 := by
  decide +kernel

private theorem group5_block5 : ColumnBlockCertificate 5 5 := by
  decide +kernel

private theorem group5_block6 : ColumnBlockCertificate 5 6 := by
  decide +kernel

theorem group5_columns (b : Fin 7) : ColumnBlockCertificate 5 b := by
  fin_cases b
  · exact group5_block0
  · exact group5_block1
  · exact group5_block2
  · exact group5_block3
  · exact group5_block4
  · exact group5_block5
  · exact group5_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
