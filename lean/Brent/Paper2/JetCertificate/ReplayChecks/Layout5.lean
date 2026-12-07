import Brent.Paper2.JetCertificate.ArchiveReplay

namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem shape5_0 : archiveBlockCheck 5 0 128 = true := by
  decide +kernel

private theorem shape5_1 : archiveBlockCheck 5 1 128 = true := by
  decide +kernel

private theorem shape5_2 : archiveBlockCheck 5 2 128 = true := by
  decide +kernel

private theorem shape5_3 : archiveBlockCheck 5 3 128 = true := by
  decide +kernel

private theorem shape5_4 : archiveBlockCheck 5 4 128 = true := by
  decide +kernel

private theorem shape5_5 : archiveBlockCheck 5 5 128 = true := by
  decide +kernel

private theorem shape5_6 : archiveBlockCheck 5 6 128 = true := by
  decide +kernel

private theorem shape5_7 : archiveBlockCheck 5 7 128 = true := by
  decide +kernel

private theorem shape5_8 : archiveBlockCheck 5 8 128 = true := by
  decide +kernel

private theorem shape5_9 : archiveBlockCheck 5 9 128 = true := by
  decide +kernel

private theorem shape5_10 : archiveBlockCheck 5 10 128 = true := by
  decide +kernel

private theorem shape5_11 : archiveBlockCheck 5 11 128 = true := by
  decide +kernel

private theorem shape5_12 : archiveBlockCheck 5 12 128 = true := by
  decide +kernel

private theorem shape5_13 : archiveBlockCheck 5 13 128 = true := by
  decide +kernel

private theorem shape5_14 : archiveBlockCheck 5 14 128 = true := by
  decide +kernel

private theorem shape5_15 : archiveBlockCheck 5 15 82 = true := by
  decide +kernel

theorem archiveLayout5 (b : Fin 16) :
    archiveBlockCheck 5 b.val (min 128 (2002 - 128*b.val)) = true := by
  fin_cases b
  · exact shape5_0
  · exact shape5_1
  · exact shape5_2
  · exact shape5_3
  · exact shape5_4
  · exact shape5_5
  · exact shape5_6
  · exact shape5_7
  · exact shape5_8
  · exact shape5_9
  · exact shape5_10
  · exact shape5_11
  · exact shape5_12
  · exact shape5_13
  · exact shape5_14
  · exact shape5_15
end Brent.Paper2.JetCertificate
