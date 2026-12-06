import Brent.Paper2.JetCertificate.OriginalGaugeData

namespace Brent.Paper2.JetCertificate.OriginalGauge
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checked_3_0 : blockCheck 3 0 = true := by
  decide +kernel

private theorem checked_3_1 : blockCheck 3 1 = true := by
  decide +kernel

theorem degree3Checked (b : Fin 2) : blockCheck 3 b.val = true := by
  fin_cases b
  · exact checked_3_0
  · exact checked_3_1

end Brent.Paper2.JetCertificate.OriginalGauge
