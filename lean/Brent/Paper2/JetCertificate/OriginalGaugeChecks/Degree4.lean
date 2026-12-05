import Brent.Paper2.JetCertificate.OriginalGaugeData

namespace Brent.Paper2.JetCertificate.OriginalGauge
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checked_4_0 : blockCheck 4 0 = true := by
  decide +kernel

private theorem checked_4_1 : blockCheck 4 1 = true := by
  decide +kernel

private theorem checked_4_2 : blockCheck 4 2 = true := by
  decide +kernel

private theorem checked_4_3 : blockCheck 4 3 = true := by
  decide +kernel

private theorem checked_4_4 : blockCheck 4 4 = true := by
  decide +kernel

private theorem checked_4_5 : blockCheck 4 5 = true := by
  decide +kernel

theorem degree4Checked (b : Fin 6) : blockCheck 4 b.val = true := by
  fin_cases b
  · exact checked_4_0
  · exact checked_4_1
  · exact checked_4_2
  · exact checked_4_3
  · exact checked_4_4
  · exact checked_4_5

end Brent.Paper2.JetCertificate.OriginalGauge
