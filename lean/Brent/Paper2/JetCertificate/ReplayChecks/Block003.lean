import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [96,128). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0096 : checkNode (96 : NodeIndex) = true := by
  decide +kernel

private theorem node0097 : checkNode (97 : NodeIndex) = true := by
  decide +kernel

private theorem node0098 : checkNode (98 : NodeIndex) = true := by
  decide +kernel

private theorem node0099 : checkNode (99 : NodeIndex) = true := by
  decide +kernel

private theorem node0100 : checkNode (100 : NodeIndex) = true := by
  decide +kernel

private theorem node0101 : checkNode (101 : NodeIndex) = true := by
  decide +kernel

private theorem node0102 : checkNode (102 : NodeIndex) = true := by
  decide +kernel

private theorem node0103 : checkNode (103 : NodeIndex) = true := by
  decide +kernel

private theorem node0104 : checkNode (104 : NodeIndex) = true := by
  decide +kernel

private theorem node0105 : checkNode (105 : NodeIndex) = true := by
  decide +kernel

private theorem node0106 : checkNode (106 : NodeIndex) = true := by
  decide +kernel

private theorem node0107 : checkNode (107 : NodeIndex) = true := by
  decide +kernel

private theorem node0108 : checkNode (108 : NodeIndex) = true := by
  decide +kernel

private theorem node0109 : checkNode (109 : NodeIndex) = true := by
  decide +kernel

private theorem node0110 : checkNode (110 : NodeIndex) = true := by
  decide +kernel

private theorem node0111 : checkNode (111 : NodeIndex) = true := by
  decide +kernel

private theorem node0112 : checkNode (112 : NodeIndex) = true := by
  decide +kernel

private theorem node0113 : checkNode (113 : NodeIndex) = true := by
  decide +kernel

private theorem node0114 : checkNode (114 : NodeIndex) = true := by
  decide +kernel

private theorem node0115 : checkNode (115 : NodeIndex) = true := by
  decide +kernel

private theorem node0116 : checkNode (116 : NodeIndex) = true := by
  decide +kernel

private theorem node0117 : checkNode (117 : NodeIndex) = true := by
  decide +kernel

private theorem node0118 : checkNode (118 : NodeIndex) = true := by
  decide +kernel

private theorem node0119 : checkNode (119 : NodeIndex) = true := by
  decide +kernel

private theorem node0120 : checkNode (120 : NodeIndex) = true := by
  decide +kernel

private theorem node0121 : checkNode (121 : NodeIndex) = true := by
  decide +kernel

private theorem node0122 : checkNode (122 : NodeIndex) = true := by
  decide +kernel

private theorem node0123 : checkNode (123 : NodeIndex) = true := by
  decide +kernel

private theorem node0124 : checkNode (124 : NodeIndex) = true := by
  decide +kernel

private theorem node0125 : checkNode (125 : NodeIndex) = true := by
  decide +kernel

private theorem node0126 : checkNode (126 : NodeIndex) = true := by
  decide +kernel

private theorem node0127 : checkNode (127 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock003 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (96 + i.val)) = true := by
  fin_cases i
  · exact node0096
  · exact node0097
  · exact node0098
  · exact node0099
  · exact node0100
  · exact node0101
  · exact node0102
  · exact node0103
  · exact node0104
  · exact node0105
  · exact node0106
  · exact node0107
  · exact node0108
  · exact node0109
  · exact node0110
  · exact node0111
  · exact node0112
  · exact node0113
  · exact node0114
  · exact node0115
  · exact node0116
  · exact node0117
  · exact node0118
  · exact node0119
  · exact node0120
  · exact node0121
  · exact node0122
  · exact node0123
  · exact node0124
  · exact node0125
  · exact node0126
  · exact node0127

end Brent.Paper2.JetCertificate
