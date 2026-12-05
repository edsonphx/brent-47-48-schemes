import Brent.Paper2.JetCertificate.ArchiveReplay

namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem shape2_0 : archiveBlockCheck 2 0 55 = true := by
  decide +kernel

theorem archiveLayout2 (b : Fin 1) :
    archiveBlockCheck 2 b.val (min 128 (55 - 128*b.val)) = true := by
  fin_cases b
  · exact shape2_0
end Brent.Paper2.JetCertificate
