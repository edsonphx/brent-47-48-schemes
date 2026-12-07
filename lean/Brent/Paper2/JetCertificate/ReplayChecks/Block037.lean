import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1184,1216). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1184 : checkNode (1184 : NodeIndex) = true := by
  decide +kernel

private theorem node1185 : checkNode (1185 : NodeIndex) = true := by
  decide +kernel

private theorem node1186 : checkNode (1186 : NodeIndex) = true := by
  decide +kernel

private theorem node1187 : checkNode (1187 : NodeIndex) = true := by
  decide +kernel

private theorem node1188 : checkNode (1188 : NodeIndex) = true := by
  decide +kernel

private theorem node1189 : checkNode (1189 : NodeIndex) = true := by
  decide +kernel

private theorem node1190 : checkNode (1190 : NodeIndex) = true := by
  decide +kernel

private theorem node1191 : checkNode (1191 : NodeIndex) = true := by
  decide +kernel

private theorem node1192 : checkNode (1192 : NodeIndex) = true := by
  decide +kernel

private theorem node1193 : checkNode (1193 : NodeIndex) = true := by
  decide +kernel

private theorem node1194 : checkNode (1194 : NodeIndex) = true := by
  decide +kernel

private theorem node1195 : checkNode (1195 : NodeIndex) = true := by
  decide +kernel

private theorem node1196 : checkNode (1196 : NodeIndex) = true := by
  decide +kernel

private theorem node1197 : checkNode (1197 : NodeIndex) = true := by
  decide +kernel

private theorem node1198 : checkNode (1198 : NodeIndex) = true := by
  decide +kernel

private theorem node1199 : checkNode (1199 : NodeIndex) = true := by
  decide +kernel

private theorem node1200 : checkNode (1200 : NodeIndex) = true := by
  decide +kernel

private theorem node1201 : checkNode (1201 : NodeIndex) = true := by
  decide +kernel

private theorem node1202 : checkNode (1202 : NodeIndex) = true := by
  decide +kernel

private theorem node1203 : checkNode (1203 : NodeIndex) = true := by
  decide +kernel

private theorem node1204 : checkNode (1204 : NodeIndex) = true := by
  decide +kernel

private theorem node1205 : checkNode (1205 : NodeIndex) = true := by
  decide +kernel

private theorem node1206 : checkNode (1206 : NodeIndex) = true := by
  decide +kernel

private theorem node1207 : checkNode (1207 : NodeIndex) = true := by
  decide +kernel

private theorem node1208 : checkNode (1208 : NodeIndex) = true := by
  decide +kernel

private theorem node1209 : checkNode (1209 : NodeIndex) = true := by
  decide +kernel

private theorem node1210 : checkNode (1210 : NodeIndex) = true := by
  decide +kernel

private theorem node1211 : checkNode (1211 : NodeIndex) = true := by
  decide +kernel

private theorem node1212 : checkNode (1212 : NodeIndex) = true := by
  decide +kernel

private theorem node1213 : checkNode (1213 : NodeIndex) = true := by
  decide +kernel

private theorem node1214 : checkNode (1214 : NodeIndex) = true := by
  decide +kernel

private theorem node1215 : checkNode (1215 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock037 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1184 + i.val)) = true := by
  fin_cases i
  · exact node1184
  · exact node1185
  · exact node1186
  · exact node1187
  · exact node1188
  · exact node1189
  · exact node1190
  · exact node1191
  · exact node1192
  · exact node1193
  · exact node1194
  · exact node1195
  · exact node1196
  · exact node1197
  · exact node1198
  · exact node1199
  · exact node1200
  · exact node1201
  · exact node1202
  · exact node1203
  · exact node1204
  · exact node1205
  · exact node1206
  · exact node1207
  · exact node1208
  · exact node1209
  · exact node1210
  · exact node1211
  · exact node1212
  · exact node1213
  · exact node1214
  · exact node1215

end Brent.Paper2.JetCertificate
