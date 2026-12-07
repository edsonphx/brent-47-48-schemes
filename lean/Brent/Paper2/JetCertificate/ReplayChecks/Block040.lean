import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1280,1312). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1280 : checkNode (1280 : NodeIndex) = true := by
  decide +kernel

private theorem node1281 : checkNode (1281 : NodeIndex) = true := by
  decide +kernel

private theorem node1282 : checkNode (1282 : NodeIndex) = true := by
  decide +kernel

private theorem node1283 : checkNode (1283 : NodeIndex) = true := by
  decide +kernel

private theorem node1284 : checkNode (1284 : NodeIndex) = true := by
  decide +kernel

private theorem node1285 : checkNode (1285 : NodeIndex) = true := by
  decide +kernel

private theorem node1286 : checkNode (1286 : NodeIndex) = true := by
  decide +kernel

private theorem node1287 : checkNode (1287 : NodeIndex) = true := by
  decide +kernel

private theorem node1288 : checkNode (1288 : NodeIndex) = true := by
  decide +kernel

private theorem node1289 : checkNode (1289 : NodeIndex) = true := by
  decide +kernel

private theorem node1290 : checkNode (1290 : NodeIndex) = true := by
  decide +kernel

private theorem node1291 : checkNode (1291 : NodeIndex) = true := by
  decide +kernel

private theorem node1292 : checkNode (1292 : NodeIndex) = true := by
  decide +kernel

private theorem node1293 : checkNode (1293 : NodeIndex) = true := by
  decide +kernel

private theorem node1294 : checkNode (1294 : NodeIndex) = true := by
  decide +kernel

private theorem node1295 : checkNode (1295 : NodeIndex) = true := by
  decide +kernel

private theorem node1296 : checkNode (1296 : NodeIndex) = true := by
  decide +kernel

private theorem node1297 : checkNode (1297 : NodeIndex) = true := by
  decide +kernel

private theorem node1298 : checkNode (1298 : NodeIndex) = true := by
  decide +kernel

private theorem node1299 : checkNode (1299 : NodeIndex) = true := by
  decide +kernel

private theorem node1300 : checkNode (1300 : NodeIndex) = true := by
  decide +kernel

private theorem node1301 : checkNode (1301 : NodeIndex) = true := by
  decide +kernel

private theorem node1302 : checkNode (1302 : NodeIndex) = true := by
  decide +kernel

private theorem node1303 : checkNode (1303 : NodeIndex) = true := by
  decide +kernel

private theorem node1304 : checkNode (1304 : NodeIndex) = true := by
  decide +kernel

private theorem node1305 : checkNode (1305 : NodeIndex) = true := by
  decide +kernel

private theorem node1306 : checkNode (1306 : NodeIndex) = true := by
  decide +kernel

private theorem node1307 : checkNode (1307 : NodeIndex) = true := by
  decide +kernel

private theorem node1308 : checkNode (1308 : NodeIndex) = true := by
  decide +kernel

private theorem node1309 : checkNode (1309 : NodeIndex) = true := by
  decide +kernel

private theorem node1310 : checkNode (1310 : NodeIndex) = true := by
  decide +kernel

private theorem node1311 : checkNode (1311 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock040 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1280 + i.val)) = true := by
  fin_cases i
  · exact node1280
  · exact node1281
  · exact node1282
  · exact node1283
  · exact node1284
  · exact node1285
  · exact node1286
  · exact node1287
  · exact node1288
  · exact node1289
  · exact node1290
  · exact node1291
  · exact node1292
  · exact node1293
  · exact node1294
  · exact node1295
  · exact node1296
  · exact node1297
  · exact node1298
  · exact node1299
  · exact node1300
  · exact node1301
  · exact node1302
  · exact node1303
  · exact node1304
  · exact node1305
  · exact node1306
  · exact node1307
  · exact node1308
  · exact node1309
  · exact node1310
  · exact node1311

end Brent.Paper2.JetCertificate
