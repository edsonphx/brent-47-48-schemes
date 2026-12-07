import Brent.Paper2.JetCertificate.ArchiveReplay

namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem shape4_0 : archiveBlockCheck 4 0 128 = true := by
  decide +kernel

private theorem shape4_1 : archiveBlockCheck 4 1 128 = true := by
  decide +kernel

private theorem shape4_2 : archiveBlockCheck 4 2 128 = true := by
  decide +kernel

private theorem shape4_3 : archiveBlockCheck 4 3 128 = true := by
  decide +kernel

private theorem shape4_4 : archiveBlockCheck 4 4 128 = true := by
  decide +kernel

private theorem shape4_5 : archiveBlockCheck 4 5 75 = true := by
  decide +kernel

theorem archiveLayout4 (b : Fin 6) :
    archiveBlockCheck 4 b.val (min 128 (715 - 128*b.val)) = true := by
  fin_cases b
  · exact shape4_0
  · exact shape4_1
  · exact shape4_2
  · exact shape4_3
  · exact shape4_4
  · exact shape4_5
end Brent.Paper2.JetCertificate
