import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1152,1184). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1152 : checkNode (1152 : NodeIndex) = true := by
  decide +kernel

private theorem node1153 : checkNode (1153 : NodeIndex) = true := by
  decide +kernel

private theorem node1154 : checkNode (1154 : NodeIndex) = true := by
  decide +kernel

private theorem node1155 : checkNode (1155 : NodeIndex) = true := by
  decide +kernel

private theorem node1156 : checkNode (1156 : NodeIndex) = true := by
  decide +kernel

private theorem node1157 : checkNode (1157 : NodeIndex) = true := by
  decide +kernel

private theorem node1158 : checkNode (1158 : NodeIndex) = true := by
  decide +kernel

private theorem node1159 : checkNode (1159 : NodeIndex) = true := by
  decide +kernel

private theorem node1160 : checkNode (1160 : NodeIndex) = true := by
  decide +kernel

private theorem node1161 : checkNode (1161 : NodeIndex) = true := by
  decide +kernel

private theorem node1162 : checkNode (1162 : NodeIndex) = true := by
  decide +kernel

private theorem node1163 : checkNode (1163 : NodeIndex) = true := by
  decide +kernel

private theorem node1164 : checkNode (1164 : NodeIndex) = true := by
  decide +kernel

private theorem node1165 : checkNode (1165 : NodeIndex) = true := by
  decide +kernel

private theorem node1166 : checkNode (1166 : NodeIndex) = true := by
  decide +kernel

private theorem node1167 : checkNode (1167 : NodeIndex) = true := by
  decide +kernel

private theorem node1168 : checkNode (1168 : NodeIndex) = true := by
  decide +kernel

private theorem node1169 : checkNode (1169 : NodeIndex) = true := by
  decide +kernel

private theorem node1170 : checkNode (1170 : NodeIndex) = true := by
  decide +kernel

private theorem node1171 : checkNode (1171 : NodeIndex) = true := by
  decide +kernel

private theorem node1172 : checkNode (1172 : NodeIndex) = true := by
  decide +kernel

private theorem node1173 : checkNode (1173 : NodeIndex) = true := by
  decide +kernel

private theorem node1174 : checkNode (1174 : NodeIndex) = true := by
  decide +kernel

private theorem node1175 : checkNode (1175 : NodeIndex) = true := by
  decide +kernel

private theorem node1176 : checkNode (1176 : NodeIndex) = true := by
  decide +kernel

private theorem node1177 : checkNode (1177 : NodeIndex) = true := by
  decide +kernel

private theorem node1178 : checkNode (1178 : NodeIndex) = true := by
  decide +kernel

private theorem node1179 : checkNode (1179 : NodeIndex) = true := by
  decide +kernel

private theorem node1180 : checkNode (1180 : NodeIndex) = true := by
  decide +kernel

private theorem node1181 : checkNode (1181 : NodeIndex) = true := by
  decide +kernel

private theorem node1182 : checkNode (1182 : NodeIndex) = true := by
  decide +kernel

private theorem node1183 : checkNode (1183 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock036 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1152 + i.val)) = true := by
  fin_cases i
  · exact node1152
  · exact node1153
  · exact node1154
  · exact node1155
  · exact node1156
  · exact node1157
  · exact node1158
  · exact node1159
  · exact node1160
  · exact node1161
  · exact node1162
  · exact node1163
  · exact node1164
  · exact node1165
  · exact node1166
  · exact node1167
  · exact node1168
  · exact node1169
  · exact node1170
  · exact node1171
  · exact node1172
  · exact node1173
  · exact node1174
  · exact node1175
  · exact node1176
  · exact node1177
  · exact node1178
  · exact node1179
  · exact node1180
  · exact node1181
  · exact node1182
  · exact node1183

end Brent.Paper2.JetCertificate
