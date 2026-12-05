import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1120,1152). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1120 : checkNode (1120 : NodeIndex) = true := by
  decide +kernel

private theorem node1121 : checkNode (1121 : NodeIndex) = true := by
  decide +kernel

private theorem node1122 : checkNode (1122 : NodeIndex) = true := by
  decide +kernel

private theorem node1123 : checkNode (1123 : NodeIndex) = true := by
  decide +kernel

private theorem node1124 : checkNode (1124 : NodeIndex) = true := by
  decide +kernel

private theorem node1125 : checkNode (1125 : NodeIndex) = true := by
  decide +kernel

private theorem node1126 : checkNode (1126 : NodeIndex) = true := by
  decide +kernel

private theorem node1127 : checkNode (1127 : NodeIndex) = true := by
  decide +kernel

private theorem node1128 : checkNode (1128 : NodeIndex) = true := by
  decide +kernel

private theorem node1129 : checkNode (1129 : NodeIndex) = true := by
  decide +kernel

private theorem node1130 : checkNode (1130 : NodeIndex) = true := by
  decide +kernel

private theorem node1131 : checkNode (1131 : NodeIndex) = true := by
  decide +kernel

private theorem node1132 : checkNode (1132 : NodeIndex) = true := by
  decide +kernel

private theorem node1133 : checkNode (1133 : NodeIndex) = true := by
  decide +kernel

private theorem node1134 : checkNode (1134 : NodeIndex) = true := by
  decide +kernel

private theorem node1135 : checkNode (1135 : NodeIndex) = true := by
  decide +kernel

private theorem node1136 : checkNode (1136 : NodeIndex) = true := by
  decide +kernel

private theorem node1137 : checkNode (1137 : NodeIndex) = true := by
  decide +kernel

private theorem node1138 : checkNode (1138 : NodeIndex) = true := by
  decide +kernel

private theorem node1139 : checkNode (1139 : NodeIndex) = true := by
  decide +kernel

private theorem node1140 : checkNode (1140 : NodeIndex) = true := by
  decide +kernel

private theorem node1141 : checkNode (1141 : NodeIndex) = true := by
  decide +kernel

private theorem node1142 : checkNode (1142 : NodeIndex) = true := by
  decide +kernel

private theorem node1143 : checkNode (1143 : NodeIndex) = true := by
  decide +kernel

private theorem node1144 : checkNode (1144 : NodeIndex) = true := by
  decide +kernel

private theorem node1145 : checkNode (1145 : NodeIndex) = true := by
  decide +kernel

private theorem node1146 : checkNode (1146 : NodeIndex) = true := by
  decide +kernel

private theorem node1147 : checkNode (1147 : NodeIndex) = true := by
  decide +kernel

private theorem node1148 : checkNode (1148 : NodeIndex) = true := by
  decide +kernel

private theorem node1149 : checkNode (1149 : NodeIndex) = true := by
  decide +kernel

private theorem node1150 : checkNode (1150 : NodeIndex) = true := by
  decide +kernel

private theorem node1151 : checkNode (1151 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock035 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1120 + i.val)) = true := by
  fin_cases i
  · exact node1120
  · exact node1121
  · exact node1122
  · exact node1123
  · exact node1124
  · exact node1125
  · exact node1126
  · exact node1127
  · exact node1128
  · exact node1129
  · exact node1130
  · exact node1131
  · exact node1132
  · exact node1133
  · exact node1134
  · exact node1135
  · exact node1136
  · exact node1137
  · exact node1138
  · exact node1139
  · exact node1140
  · exact node1141
  · exact node1142
  · exact node1143
  · exact node1144
  · exact node1145
  · exact node1146
  · exact node1147
  · exact node1148
  · exact node1149
  · exact node1150
  · exact node1151

end Brent.Paper2.JetCertificate
