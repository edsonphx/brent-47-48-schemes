import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1216,1248). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1216 : checkNode (1216 : NodeIndex) = true := by
  decide +kernel

private theorem node1217 : checkNode (1217 : NodeIndex) = true := by
  decide +kernel

private theorem node1218 : checkNode (1218 : NodeIndex) = true := by
  decide +kernel

private theorem node1219 : checkNode (1219 : NodeIndex) = true := by
  decide +kernel

private theorem node1220 : checkNode (1220 : NodeIndex) = true := by
  decide +kernel

private theorem node1221 : checkNode (1221 : NodeIndex) = true := by
  decide +kernel

private theorem node1222 : checkNode (1222 : NodeIndex) = true := by
  decide +kernel

private theorem node1223 : checkNode (1223 : NodeIndex) = true := by
  decide +kernel

private theorem node1224 : checkNode (1224 : NodeIndex) = true := by
  decide +kernel

private theorem node1225 : checkNode (1225 : NodeIndex) = true := by
  decide +kernel

private theorem node1226 : checkNode (1226 : NodeIndex) = true := by
  decide +kernel

private theorem node1227 : checkNode (1227 : NodeIndex) = true := by
  decide +kernel

private theorem node1228 : checkNode (1228 : NodeIndex) = true := by
  decide +kernel

private theorem node1229 : checkNode (1229 : NodeIndex) = true := by
  decide +kernel

private theorem node1230 : checkNode (1230 : NodeIndex) = true := by
  decide +kernel

private theorem node1231 : checkNode (1231 : NodeIndex) = true := by
  decide +kernel

private theorem node1232 : checkNode (1232 : NodeIndex) = true := by
  decide +kernel

private theorem node1233 : checkNode (1233 : NodeIndex) = true := by
  decide +kernel

private theorem node1234 : checkNode (1234 : NodeIndex) = true := by
  decide +kernel

private theorem node1235 : checkNode (1235 : NodeIndex) = true := by
  decide +kernel

private theorem node1236 : checkNode (1236 : NodeIndex) = true := by
  decide +kernel

private theorem node1237 : checkNode (1237 : NodeIndex) = true := by
  decide +kernel

private theorem node1238 : checkNode (1238 : NodeIndex) = true := by
  decide +kernel

private theorem node1239 : checkNode (1239 : NodeIndex) = true := by
  decide +kernel

private theorem node1240 : checkNode (1240 : NodeIndex) = true := by
  decide +kernel

private theorem node1241 : checkNode (1241 : NodeIndex) = true := by
  decide +kernel

private theorem node1242 : checkNode (1242 : NodeIndex) = true := by
  decide +kernel

private theorem node1243 : checkNode (1243 : NodeIndex) = true := by
  decide +kernel

private theorem node1244 : checkNode (1244 : NodeIndex) = true := by
  decide +kernel

private theorem node1245 : checkNode (1245 : NodeIndex) = true := by
  decide +kernel

private theorem node1246 : checkNode (1246 : NodeIndex) = true := by
  decide +kernel

private theorem node1247 : checkNode (1247 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock038 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1216 + i.val)) = true := by
  fin_cases i
  · exact node1216
  · exact node1217
  · exact node1218
  · exact node1219
  · exact node1220
  · exact node1221
  · exact node1222
  · exact node1223
  · exact node1224
  · exact node1225
  · exact node1226
  · exact node1227
  · exact node1228
  · exact node1229
  · exact node1230
  · exact node1231
  · exact node1232
  · exact node1233
  · exact node1234
  · exact node1235
  · exact node1236
  · exact node1237
  · exact node1238
  · exact node1239
  · exact node1240
  · exact node1241
  · exact node1242
  · exact node1243
  · exact node1244
  · exact node1245
  · exact node1246
  · exact node1247

end Brent.Paper2.JetCertificate
