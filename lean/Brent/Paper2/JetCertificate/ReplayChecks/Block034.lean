import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1088,1120). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1088 : checkNode (1088 : NodeIndex) = true := by
  decide +kernel

private theorem node1089 : checkNode (1089 : NodeIndex) = true := by
  decide +kernel

private theorem node1090 : checkNode (1090 : NodeIndex) = true := by
  decide +kernel

private theorem node1091 : checkNode (1091 : NodeIndex) = true := by
  decide +kernel

private theorem node1092 : checkNode (1092 : NodeIndex) = true := by
  decide +kernel

private theorem node1093 : checkNode (1093 : NodeIndex) = true := by
  decide +kernel

private theorem node1094 : checkNode (1094 : NodeIndex) = true := by
  decide +kernel

private theorem node1095 : checkNode (1095 : NodeIndex) = true := by
  decide +kernel

private theorem node1096 : checkNode (1096 : NodeIndex) = true := by
  decide +kernel

private theorem node1097 : checkNode (1097 : NodeIndex) = true := by
  decide +kernel

private theorem node1098 : checkNode (1098 : NodeIndex) = true := by
  decide +kernel

private theorem node1099 : checkNode (1099 : NodeIndex) = true := by
  decide +kernel

private theorem node1100 : checkNode (1100 : NodeIndex) = true := by
  decide +kernel

private theorem node1101 : checkNode (1101 : NodeIndex) = true := by
  decide +kernel

private theorem node1102 : checkNode (1102 : NodeIndex) = true := by
  decide +kernel

private theorem node1103 : checkNode (1103 : NodeIndex) = true := by
  decide +kernel

private theorem node1104 : checkNode (1104 : NodeIndex) = true := by
  decide +kernel

private theorem node1105 : checkNode (1105 : NodeIndex) = true := by
  decide +kernel

private theorem node1106 : checkNode (1106 : NodeIndex) = true := by
  decide +kernel

private theorem node1107 : checkNode (1107 : NodeIndex) = true := by
  decide +kernel

private theorem node1108 : checkNode (1108 : NodeIndex) = true := by
  decide +kernel

private theorem node1109 : checkNode (1109 : NodeIndex) = true := by
  decide +kernel

private theorem node1110 : checkNode (1110 : NodeIndex) = true := by
  decide +kernel

private theorem node1111 : checkNode (1111 : NodeIndex) = true := by
  decide +kernel

private theorem node1112 : checkNode (1112 : NodeIndex) = true := by
  decide +kernel

private theorem node1113 : checkNode (1113 : NodeIndex) = true := by
  decide +kernel

private theorem node1114 : checkNode (1114 : NodeIndex) = true := by
  decide +kernel

private theorem node1115 : checkNode (1115 : NodeIndex) = true := by
  decide +kernel

private theorem node1116 : checkNode (1116 : NodeIndex) = true := by
  decide +kernel

private theorem node1117 : checkNode (1117 : NodeIndex) = true := by
  decide +kernel

private theorem node1118 : checkNode (1118 : NodeIndex) = true := by
  decide +kernel

private theorem node1119 : checkNode (1119 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock034 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1088 + i.val)) = true := by
  fin_cases i
  · exact node1088
  · exact node1089
  · exact node1090
  · exact node1091
  · exact node1092
  · exact node1093
  · exact node1094
  · exact node1095
  · exact node1096
  · exact node1097
  · exact node1098
  · exact node1099
  · exact node1100
  · exact node1101
  · exact node1102
  · exact node1103
  · exact node1104
  · exact node1105
  · exact node1106
  · exact node1107
  · exact node1108
  · exact node1109
  · exact node1110
  · exact node1111
  · exact node1112
  · exact node1113
  · exact node1114
  · exact node1115
  · exact node1116
  · exact node1117
  · exact node1118
  · exact node1119

end Brent.Paper2.JetCertificate
