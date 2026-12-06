import Brent.Paper2.JetCertificate.OriginalGaugeData

namespace Brent.Paper2.JetCertificate.OriginalGauge
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checked_6_0 : blockCheck 6 0 = true := by
  decide +kernel

private theorem checked_6_1 : blockCheck 6 1 = true := by
  decide +kernel

private theorem checked_6_2 : blockCheck 6 2 = true := by
  decide +kernel

private theorem checked_6_3 : blockCheck 6 3 = true := by
  decide +kernel

private theorem checked_6_4 : blockCheck 6 4 = true := by
  decide +kernel

private theorem checked_6_5 : blockCheck 6 5 = true := by
  decide +kernel

private theorem checked_6_6 : blockCheck 6 6 = true := by
  decide +kernel

private theorem checked_6_7 : blockCheck 6 7 = true := by
  decide +kernel

private theorem checked_6_8 : blockCheck 6 8 = true := by
  decide +kernel

private theorem checked_6_9 : blockCheck 6 9 = true := by
  decide +kernel

private theorem checked_6_10 : blockCheck 6 10 = true := by
  decide +kernel

private theorem checked_6_11 : blockCheck 6 11 = true := by
  decide +kernel

private theorem checked_6_12 : blockCheck 6 12 = true := by
  decide +kernel

private theorem checked_6_13 : blockCheck 6 13 = true := by
  decide +kernel

private theorem checked_6_14 : blockCheck 6 14 = true := by
  decide +kernel

private theorem checked_6_15 : blockCheck 6 15 = true := by
  decide +kernel

private theorem checked_6_16 : blockCheck 6 16 = true := by
  decide +kernel

private theorem checked_6_17 : blockCheck 6 17 = true := by
  decide +kernel

private theorem checked_6_18 : blockCheck 6 18 = true := by
  decide +kernel

private theorem checked_6_19 : blockCheck 6 19 = true := by
  decide +kernel

private theorem checked_6_20 : blockCheck 6 20 = true := by
  decide +kernel

private theorem checked_6_21 : blockCheck 6 21 = true := by
  decide +kernel

private theorem checked_6_22 : blockCheck 6 22 = true := by
  decide +kernel

private theorem checked_6_23 : blockCheck 6 23 = true := by
  decide +kernel

private theorem checked_6_24 : blockCheck 6 24 = true := by
  decide +kernel

private theorem checked_6_25 : blockCheck 6 25 = true := by
  decide +kernel

private theorem checked_6_26 : blockCheck 6 26 = true := by
  decide +kernel

private theorem checked_6_27 : blockCheck 6 27 = true := by
  decide +kernel

private theorem checked_6_28 : blockCheck 6 28 = true := by
  decide +kernel

private theorem checked_6_29 : blockCheck 6 29 = true := by
  decide +kernel

private theorem checked_6_30 : blockCheck 6 30 = true := by
  decide +kernel

private theorem checked_6_31 : blockCheck 6 31 = true := by
  decide +kernel

private theorem checked_6_32 : blockCheck 6 32 = true := by
  decide +kernel

private theorem checked_6_33 : blockCheck 6 33 = true := by
  decide +kernel

private theorem checked_6_34 : blockCheck 6 34 = true := by
  decide +kernel

private theorem checked_6_35 : blockCheck 6 35 = true := by
  decide +kernel

private theorem checked_6_36 : blockCheck 6 36 = true := by
  decide +kernel

private theorem checked_6_37 : blockCheck 6 37 = true := by
  decide +kernel

private theorem checked_6_38 : blockCheck 6 38 = true := by
  decide +kernel

private theorem checked_6_39 : blockCheck 6 39 = true := by
  decide +kernel

theorem degree6Checked (b : Fin 40) : blockCheck 6 b.val = true := by
  fin_cases b
  · exact checked_6_0
  · exact checked_6_1
  · exact checked_6_2
  · exact checked_6_3
  · exact checked_6_4
  · exact checked_6_5
  · exact checked_6_6
  · exact checked_6_7
  · exact checked_6_8
  · exact checked_6_9
  · exact checked_6_10
  · exact checked_6_11
  · exact checked_6_12
  · exact checked_6_13
  · exact checked_6_14
  · exact checked_6_15
  · exact checked_6_16
  · exact checked_6_17
  · exact checked_6_18
  · exact checked_6_19
  · exact checked_6_20
  · exact checked_6_21
  · exact checked_6_22
  · exact checked_6_23
  · exact checked_6_24
  · exact checked_6_25
  · exact checked_6_26
  · exact checked_6_27
  · exact checked_6_28
  · exact checked_6_29
  · exact checked_6_30
  · exact checked_6_31
  · exact checked_6_32
  · exact checked_6_33
  · exact checked_6_34
  · exact checked_6_35
  · exact checked_6_36
  · exact checked_6_37
  · exact checked_6_38
  · exact checked_6_39

end Brent.Paper2.JetCertificate.OriginalGauge
