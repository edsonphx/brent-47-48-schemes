import Brent.Paper2.Residual.ActualAnchorResidualColumnBlock

namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem group6_block0 : ColumnBlockCertificate 6 0 := by
  decide +kernel

private theorem group6_block1 : ColumnBlockCertificate 6 1 := by
  decide +kernel

private theorem group6_block2 : ColumnBlockCertificate 6 2 := by
  decide +kernel

private theorem group6_block3 : ColumnBlockCertificate 6 3 := by
  decide +kernel

private theorem group6_block4 : ColumnBlockCertificate 6 4 := by
  decide +kernel

private theorem group6_block5 : ColumnBlockCertificate 6 5 := by
  decide +kernel

private theorem group6_block6 : ColumnBlockCertificate 6 6 := by
  decide +kernel

theorem group6_columns (b : Fin 7) : ColumnBlockCertificate 6 b := by
  fin_cases b
  · exact group6_block0
  · exact group6_block1
  · exact group6_block2
  · exact group6_block3
  · exact group6_block4
  · exact group6_block5
  · exact group6_block6

end Brent.Paper2.Residual.ActualAnchorResidualData
