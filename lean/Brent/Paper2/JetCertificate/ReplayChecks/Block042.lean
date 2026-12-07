import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1344,1376). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1344 : checkNode (1344 : NodeIndex) = true := by
  decide +kernel

private theorem node1345 : checkNode (1345 : NodeIndex) = true := by
  decide +kernel

private theorem node1346 : checkNode (1346 : NodeIndex) = true := by
  decide +kernel

private theorem node1347 : checkNode (1347 : NodeIndex) = true := by
  decide +kernel

private theorem node1348 : checkNode (1348 : NodeIndex) = true := by
  decide +kernel

private theorem node1349 : checkNode (1349 : NodeIndex) = true := by
  decide +kernel

private theorem node1350 : checkNode (1350 : NodeIndex) = true := by
  decide +kernel

private theorem node1351 : checkNode (1351 : NodeIndex) = true := by
  decide +kernel

private theorem node1352 : checkNode (1352 : NodeIndex) = true := by
  decide +kernel

private theorem node1353 : checkNode (1353 : NodeIndex) = true := by
  decide +kernel

private theorem node1354 : checkNode (1354 : NodeIndex) = true := by
  decide +kernel

private theorem node1355 : checkNode (1355 : NodeIndex) = true := by
  decide +kernel

private theorem node1356 : checkNode (1356 : NodeIndex) = true := by
  decide +kernel

private theorem node1357 : checkNode (1357 : NodeIndex) = true := by
  decide +kernel

private theorem node1358 : checkNode (1358 : NodeIndex) = true := by
  decide +kernel

private theorem node1359 : checkNode (1359 : NodeIndex) = true := by
  decide +kernel

private theorem node1360 : checkNode (1360 : NodeIndex) = true := by
  decide +kernel

private theorem node1361 : checkNode (1361 : NodeIndex) = true := by
  decide +kernel

private theorem node1362 : checkNode (1362 : NodeIndex) = true := by
  decide +kernel

private theorem node1363 : checkNode (1363 : NodeIndex) = true := by
  decide +kernel

private theorem node1364 : checkNode (1364 : NodeIndex) = true := by
  decide +kernel

private theorem node1365 : checkNode (1365 : NodeIndex) = true := by
  decide +kernel

private theorem node1366 : checkNode (1366 : NodeIndex) = true := by
  decide +kernel

private theorem node1367 : checkNode (1367 : NodeIndex) = true := by
  decide +kernel

private theorem node1368 : checkNode (1368 : NodeIndex) = true := by
  decide +kernel

private theorem node1369 : checkNode (1369 : NodeIndex) = true := by
  decide +kernel

private theorem node1370 : checkNode (1370 : NodeIndex) = true := by
  decide +kernel

private theorem node1371 : checkNode (1371 : NodeIndex) = true := by
  decide +kernel

private theorem node1372 : checkNode (1372 : NodeIndex) = true := by
  decide +kernel

private theorem node1373 : checkNode (1373 : NodeIndex) = true := by
  decide +kernel

private theorem node1374 : checkNode (1374 : NodeIndex) = true := by
  decide +kernel

private theorem node1375 : checkNode (1375 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock042 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1344 + i.val)) = true := by
  fin_cases i
  · exact node1344
  · exact node1345
  · exact node1346
  · exact node1347
  · exact node1348
  · exact node1349
  · exact node1350
  · exact node1351
  · exact node1352
  · exact node1353
  · exact node1354
  · exact node1355
  · exact node1356
  · exact node1357
  · exact node1358
  · exact node1359
  · exact node1360
  · exact node1361
  · exact node1362
  · exact node1363
  · exact node1364
  · exact node1365
  · exact node1366
  · exact node1367
  · exact node1368
  · exact node1369
  · exact node1370
  · exact node1371
  · exact node1372
  · exact node1373
  · exact node1374
  · exact node1375

end Brent.Paper2.JetCertificate
