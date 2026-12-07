import Brent.Paper2.JetCertificate.OriginalGaugeData

namespace Brent.Paper2.JetCertificate.OriginalGauge
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checked_5_0 : blockCheck 5 0 = true := by
  decide +kernel

private theorem checked_5_1 : blockCheck 5 1 = true := by
  decide +kernel

private theorem checked_5_2 : blockCheck 5 2 = true := by
  decide +kernel

private theorem checked_5_3 : blockCheck 5 3 = true := by
  decide +kernel

private theorem checked_5_4 : blockCheck 5 4 = true := by
  decide +kernel

private theorem checked_5_5 : blockCheck 5 5 = true := by
  decide +kernel

private theorem checked_5_6 : blockCheck 5 6 = true := by
  decide +kernel

private theorem checked_5_7 : blockCheck 5 7 = true := by
  decide +kernel

private theorem checked_5_8 : blockCheck 5 8 = true := by
  decide +kernel

private theorem checked_5_9 : blockCheck 5 9 = true := by
  decide +kernel

private theorem checked_5_10 : blockCheck 5 10 = true := by
  decide +kernel

private theorem checked_5_11 : blockCheck 5 11 = true := by
  decide +kernel

private theorem checked_5_12 : blockCheck 5 12 = true := by
  decide +kernel

private theorem checked_5_13 : blockCheck 5 13 = true := by
  decide +kernel

private theorem checked_5_14 : blockCheck 5 14 = true := by
  decide +kernel

private theorem checked_5_15 : blockCheck 5 15 = true := by
  decide +kernel

theorem degree5Checked (b : Fin 16) : blockCheck 5 b.val = true := by
  fin_cases b
  · exact checked_5_0
  · exact checked_5_1
  · exact checked_5_2
  · exact checked_5_3
  · exact checked_5_4
  · exact checked_5_5
  · exact checked_5_6
  · exact checked_5_7
  · exact checked_5_8
  · exact checked_5_9
  · exact checked_5_10
  · exact checked_5_11
  · exact checked_5_12
  · exact checked_5_13
  · exact checked_5_14
  · exact checked_5_15

end Brent.Paper2.JetCertificate.OriginalGauge
