import Brent.Paper2.JetCertificate.OriginalGaugeData

namespace Brent.Paper2.JetCertificate.OriginalGauge
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checked_2_0 : blockCheck 2 0 = true := by
  decide +kernel

theorem degree2Checked (b : Fin 1) : blockCheck 2 b.val = true := by
  fin_cases b
  · exact checked_2_0

end Brent.Paper2.JetCertificate.OriginalGauge
