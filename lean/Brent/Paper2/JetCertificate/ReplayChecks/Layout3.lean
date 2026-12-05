import Brent.Paper2.JetCertificate.ArchiveReplay

namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem shape3_0 : archiveBlockCheck 3 0 128 = true := by
  decide +kernel

private theorem shape3_1 : archiveBlockCheck 3 1 92 = true := by
  decide +kernel

theorem archiveLayout3 (b : Fin 2) :
    archiveBlockCheck 3 b.val (min 128 (220 - 128*b.val)) = true := by
  fin_cases b
  · exact shape3_0
  · exact shape3_1
end Brent.Paper2.JetCertificate
