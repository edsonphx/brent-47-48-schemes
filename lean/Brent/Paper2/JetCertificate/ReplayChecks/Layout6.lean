import Brent.Paper2.JetCertificate.ArchiveReplay

namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem shape6_0 : archiveBlockCheck 6 0 128 = true := by
  decide +kernel

private theorem shape6_1 : archiveBlockCheck 6 1 128 = true := by
  decide +kernel

private theorem shape6_2 : archiveBlockCheck 6 2 128 = true := by
  decide +kernel

private theorem shape6_3 : archiveBlockCheck 6 3 128 = true := by
  decide +kernel

private theorem shape6_4 : archiveBlockCheck 6 4 128 = true := by
  decide +kernel

private theorem shape6_5 : archiveBlockCheck 6 5 128 = true := by
  decide +kernel

private theorem shape6_6 : archiveBlockCheck 6 6 128 = true := by
  decide +kernel

private theorem shape6_7 : archiveBlockCheck 6 7 128 = true := by
  decide +kernel

private theorem shape6_8 : archiveBlockCheck 6 8 128 = true := by
  decide +kernel

private theorem shape6_9 : archiveBlockCheck 6 9 128 = true := by
  decide +kernel

private theorem shape6_10 : archiveBlockCheck 6 10 128 = true := by
  decide +kernel

private theorem shape6_11 : archiveBlockCheck 6 11 128 = true := by
  decide +kernel

private theorem shape6_12 : archiveBlockCheck 6 12 128 = true := by
  decide +kernel

private theorem shape6_13 : archiveBlockCheck 6 13 128 = true := by
  decide +kernel

private theorem shape6_14 : archiveBlockCheck 6 14 128 = true := by
  decide +kernel

private theorem shape6_15 : archiveBlockCheck 6 15 128 = true := by
  decide +kernel

private theorem shape6_16 : archiveBlockCheck 6 16 128 = true := by
  decide +kernel

private theorem shape6_17 : archiveBlockCheck 6 17 128 = true := by
  decide +kernel

private theorem shape6_18 : archiveBlockCheck 6 18 128 = true := by
  decide +kernel

private theorem shape6_19 : archiveBlockCheck 6 19 128 = true := by
  decide +kernel

private theorem shape6_20 : archiveBlockCheck 6 20 128 = true := by
  decide +kernel

private theorem shape6_21 : archiveBlockCheck 6 21 128 = true := by
  decide +kernel

private theorem shape6_22 : archiveBlockCheck 6 22 128 = true := by
  decide +kernel

private theorem shape6_23 : archiveBlockCheck 6 23 128 = true := by
  decide +kernel

private theorem shape6_24 : archiveBlockCheck 6 24 128 = true := by
  decide +kernel

private theorem shape6_25 : archiveBlockCheck 6 25 128 = true := by
  decide +kernel

private theorem shape6_26 : archiveBlockCheck 6 26 128 = true := by
  decide +kernel

private theorem shape6_27 : archiveBlockCheck 6 27 128 = true := by
  decide +kernel

private theorem shape6_28 : archiveBlockCheck 6 28 128 = true := by
  decide +kernel

private theorem shape6_29 : archiveBlockCheck 6 29 128 = true := by
  decide +kernel

private theorem shape6_30 : archiveBlockCheck 6 30 128 = true := by
  decide +kernel

private theorem shape6_31 : archiveBlockCheck 6 31 128 = true := by
  decide +kernel

private theorem shape6_32 : archiveBlockCheck 6 32 128 = true := by
  decide +kernel

private theorem shape6_33 : archiveBlockCheck 6 33 128 = true := by
  decide +kernel

private theorem shape6_34 : archiveBlockCheck 6 34 128 = true := by
  decide +kernel

private theorem shape6_35 : archiveBlockCheck 6 35 128 = true := by
  decide +kernel

private theorem shape6_36 : archiveBlockCheck 6 36 128 = true := by
  decide +kernel

private theorem shape6_37 : archiveBlockCheck 6 37 128 = true := by
  decide +kernel

private theorem shape6_38 : archiveBlockCheck 6 38 128 = true := by
  decide +kernel

private theorem shape6_39 : archiveBlockCheck 6 39 13 = true := by
  decide +kernel

theorem archiveLayout6 (b : Fin 40) :
    archiveBlockCheck 6 b.val (min 128 (5005 - 128*b.val)) = true := by
  fin_cases b
  · exact shape6_0
  · exact shape6_1
  · exact shape6_2
  · exact shape6_3
  · exact shape6_4
  · exact shape6_5
  · exact shape6_6
  · exact shape6_7
  · exact shape6_8
  · exact shape6_9
  · exact shape6_10
  · exact shape6_11
  · exact shape6_12
  · exact shape6_13
  · exact shape6_14
  · exact shape6_15
  · exact shape6_16
  · exact shape6_17
  · exact shape6_18
  · exact shape6_19
  · exact shape6_20
  · exact shape6_21
  · exact shape6_22
  · exact shape6_23
  · exact shape6_24
  · exact shape6_25
  · exact shape6_26
  · exact shape6_27
  · exact shape6_28
  · exact shape6_29
  · exact shape6_30
  · exact shape6_31
  · exact shape6_32
  · exact shape6_33
  · exact shape6_34
  · exact shape6_35
  · exact shape6_36
  · exact shape6_37
  · exact shape6_38
  · exact shape6_39
end Brent.Paper2.JetCertificate
