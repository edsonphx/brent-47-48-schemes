import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1312,1344). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1312 : checkNode (1312 : NodeIndex) = true := by
  decide +kernel

private theorem node1313 : checkNode (1313 : NodeIndex) = true := by
  decide +kernel

private theorem node1314 : checkNode (1314 : NodeIndex) = true := by
  decide +kernel

private theorem node1315 : checkNode (1315 : NodeIndex) = true := by
  decide +kernel

private theorem node1316 : checkNode (1316 : NodeIndex) = true := by
  decide +kernel

private theorem node1317 : checkNode (1317 : NodeIndex) = true := by
  decide +kernel

private theorem node1318 : checkNode (1318 : NodeIndex) = true := by
  decide +kernel

private theorem node1319 : checkNode (1319 : NodeIndex) = true := by
  decide +kernel

private theorem node1320 : checkNode (1320 : NodeIndex) = true := by
  decide +kernel

private theorem node1321 : checkNode (1321 : NodeIndex) = true := by
  decide +kernel

private theorem node1322 : checkNode (1322 : NodeIndex) = true := by
  decide +kernel

private theorem node1323 : checkNode (1323 : NodeIndex) = true := by
  decide +kernel

private theorem node1324 : checkNode (1324 : NodeIndex) = true := by
  decide +kernel

private theorem node1325 : checkNode (1325 : NodeIndex) = true := by
  decide +kernel

private theorem node1326 : checkNode (1326 : NodeIndex) = true := by
  decide +kernel

private theorem node1327 : checkNode (1327 : NodeIndex) = true := by
  decide +kernel

private theorem node1328 : checkNode (1328 : NodeIndex) = true := by
  decide +kernel

private theorem node1329 : checkNode (1329 : NodeIndex) = true := by
  decide +kernel

private theorem node1330 : checkNode (1330 : NodeIndex) = true := by
  decide +kernel

private theorem node1331 : checkNode (1331 : NodeIndex) = true := by
  decide +kernel

private theorem node1332 : checkNode (1332 : NodeIndex) = true := by
  decide +kernel

private theorem node1333 : checkNode (1333 : NodeIndex) = true := by
  decide +kernel

private theorem node1334 : checkNode (1334 : NodeIndex) = true := by
  decide +kernel

private theorem node1335 : checkNode (1335 : NodeIndex) = true := by
  decide +kernel

private theorem node1336 : checkNode (1336 : NodeIndex) = true := by
  decide +kernel

private theorem node1337 : checkNode (1337 : NodeIndex) = true := by
  decide +kernel

private theorem node1338 : checkNode (1338 : NodeIndex) = true := by
  decide +kernel

private theorem node1339 : checkNode (1339 : NodeIndex) = true := by
  decide +kernel

private theorem node1340 : checkNode (1340 : NodeIndex) = true := by
  decide +kernel

private theorem node1341 : checkNode (1341 : NodeIndex) = true := by
  decide +kernel

private theorem node1342 : checkNode (1342 : NodeIndex) = true := by
  decide +kernel

private theorem node1343 : checkNode (1343 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock041 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1312 + i.val)) = true := by
  fin_cases i
  · exact node1312
  · exact node1313
  · exact node1314
  · exact node1315
  · exact node1316
  · exact node1317
  · exact node1318
  · exact node1319
  · exact node1320
  · exact node1321
  · exact node1322
  · exact node1323
  · exact node1324
  · exact node1325
  · exact node1326
  · exact node1327
  · exact node1328
  · exact node1329
  · exact node1330
  · exact node1331
  · exact node1332
  · exact node1333
  · exact node1334
  · exact node1335
  · exact node1336
  · exact node1337
  · exact node1338
  · exact node1339
  · exact node1340
  · exact node1341
  · exact node1342
  · exact node1343

end Brent.Paper2.JetCertificate
