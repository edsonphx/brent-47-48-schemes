import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1248,1280). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1248 : checkNode (1248 : NodeIndex) = true := by
  decide +kernel

private theorem node1249 : checkNode (1249 : NodeIndex) = true := by
  decide +kernel

private theorem node1250 : checkNode (1250 : NodeIndex) = true := by
  decide +kernel

private theorem node1251 : checkNode (1251 : NodeIndex) = true := by
  decide +kernel

private theorem node1252 : checkNode (1252 : NodeIndex) = true := by
  decide +kernel

private theorem node1253 : checkNode (1253 : NodeIndex) = true := by
  decide +kernel

private theorem node1254 : checkNode (1254 : NodeIndex) = true := by
  decide +kernel

private theorem node1255 : checkNode (1255 : NodeIndex) = true := by
  decide +kernel

private theorem node1256 : checkNode (1256 : NodeIndex) = true := by
  decide +kernel

private theorem node1257 : checkNode (1257 : NodeIndex) = true := by
  decide +kernel

private theorem node1258 : checkNode (1258 : NodeIndex) = true := by
  decide +kernel

private theorem node1259 : checkNode (1259 : NodeIndex) = true := by
  decide +kernel

private theorem node1260 : checkNode (1260 : NodeIndex) = true := by
  decide +kernel

private theorem node1261 : checkNode (1261 : NodeIndex) = true := by
  decide +kernel

private theorem node1262 : checkNode (1262 : NodeIndex) = true := by
  decide +kernel

private theorem node1263 : checkNode (1263 : NodeIndex) = true := by
  decide +kernel

private theorem node1264 : checkNode (1264 : NodeIndex) = true := by
  decide +kernel

private theorem node1265 : checkNode (1265 : NodeIndex) = true := by
  decide +kernel

private theorem node1266 : checkNode (1266 : NodeIndex) = true := by
  decide +kernel

private theorem node1267 : checkNode (1267 : NodeIndex) = true := by
  decide +kernel

private theorem node1268 : checkNode (1268 : NodeIndex) = true := by
  decide +kernel

private theorem node1269 : checkNode (1269 : NodeIndex) = true := by
  decide +kernel

private theorem node1270 : checkNode (1270 : NodeIndex) = true := by
  decide +kernel

private theorem node1271 : checkNode (1271 : NodeIndex) = true := by
  decide +kernel

private theorem node1272 : checkNode (1272 : NodeIndex) = true := by
  decide +kernel

private theorem node1273 : checkNode (1273 : NodeIndex) = true := by
  decide +kernel

private theorem node1274 : checkNode (1274 : NodeIndex) = true := by
  decide +kernel

private theorem node1275 : checkNode (1275 : NodeIndex) = true := by
  decide +kernel

private theorem node1276 : checkNode (1276 : NodeIndex) = true := by
  decide +kernel

private theorem node1277 : checkNode (1277 : NodeIndex) = true := by
  decide +kernel

private theorem node1278 : checkNode (1278 : NodeIndex) = true := by
  decide +kernel

private theorem node1279 : checkNode (1279 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock039 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1248 + i.val)) = true := by
  fin_cases i
  · exact node1248
  · exact node1249
  · exact node1250
  · exact node1251
  · exact node1252
  · exact node1253
  · exact node1254
  · exact node1255
  · exact node1256
  · exact node1257
  · exact node1258
  · exact node1259
  · exact node1260
  · exact node1261
  · exact node1262
  · exact node1263
  · exact node1264
  · exact node1265
  · exact node1266
  · exact node1267
  · exact node1268
  · exact node1269
  · exact node1270
  · exact node1271
  · exact node1272
  · exact node1273
  · exact node1274
  · exact node1275
  · exact node1276
  · exact node1277
  · exact node1278
  · exact node1279

end Brent.Paper2.JetCertificate
