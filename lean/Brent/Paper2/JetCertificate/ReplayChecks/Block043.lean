import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1376,1408). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1376 : checkNode (1376 : NodeIndex) = true := by
  decide +kernel

private theorem node1377 : checkNode (1377 : NodeIndex) = true := by
  decide +kernel

private theorem node1378 : checkNode (1378 : NodeIndex) = true := by
  decide +kernel

private theorem node1379 : checkNode (1379 : NodeIndex) = true := by
  decide +kernel

private theorem node1380 : checkNode (1380 : NodeIndex) = true := by
  decide +kernel

private theorem node1381 : checkNode (1381 : NodeIndex) = true := by
  decide +kernel

private theorem node1382 : checkNode (1382 : NodeIndex) = true := by
  decide +kernel

private theorem node1383 : checkNode (1383 : NodeIndex) = true := by
  decide +kernel

private theorem node1384 : checkNode (1384 : NodeIndex) = true := by
  decide +kernel

private theorem node1385 : checkNode (1385 : NodeIndex) = true := by
  decide +kernel

private theorem node1386 : checkNode (1386 : NodeIndex) = true := by
  decide +kernel

private theorem node1387 : checkNode (1387 : NodeIndex) = true := by
  decide +kernel

private theorem node1388 : checkNode (1388 : NodeIndex) = true := by
  decide +kernel

private theorem node1389 : checkNode (1389 : NodeIndex) = true := by
  decide +kernel

private theorem node1390 : checkNode (1390 : NodeIndex) = true := by
  decide +kernel

private theorem node1391 : checkNode (1391 : NodeIndex) = true := by
  decide +kernel

private theorem node1392 : checkNode (1392 : NodeIndex) = true := by
  decide +kernel

private theorem node1393 : checkNode (1393 : NodeIndex) = true := by
  decide +kernel

private theorem node1394 : checkNode (1394 : NodeIndex) = true := by
  decide +kernel

private theorem node1395 : checkNode (1395 : NodeIndex) = true := by
  decide +kernel

private theorem node1396 : checkNode (1396 : NodeIndex) = true := by
  decide +kernel

private theorem node1397 : checkNode (1397 : NodeIndex) = true := by
  decide +kernel

private theorem node1398 : checkNode (1398 : NodeIndex) = true := by
  decide +kernel

private theorem node1399 : checkNode (1399 : NodeIndex) = true := by
  decide +kernel

private theorem node1400 : checkNode (1400 : NodeIndex) = true := by
  decide +kernel

private theorem node1401 : checkNode (1401 : NodeIndex) = true := by
  decide +kernel

private theorem node1402 : checkNode (1402 : NodeIndex) = true := by
  decide +kernel

private theorem node1403 : checkNode (1403 : NodeIndex) = true := by
  decide +kernel

private theorem node1404 : checkNode (1404 : NodeIndex) = true := by
  decide +kernel

private theorem node1405 : checkNode (1405 : NodeIndex) = true := by
  decide +kernel

private theorem node1406 : checkNode (1406 : NodeIndex) = true := by
  decide +kernel

private theorem node1407 : checkNode (1407 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock043 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1376 + i.val)) = true := by
  fin_cases i
  · exact node1376
  · exact node1377
  · exact node1378
  · exact node1379
  · exact node1380
  · exact node1381
  · exact node1382
  · exact node1383
  · exact node1384
  · exact node1385
  · exact node1386
  · exact node1387
  · exact node1388
  · exact node1389
  · exact node1390
  · exact node1391
  · exact node1392
  · exact node1393
  · exact node1394
  · exact node1395
  · exact node1396
  · exact node1397
  · exact node1398
  · exact node1399
  · exact node1400
  · exact node1401
  · exact node1402
  · exact node1403
  · exact node1404
  · exact node1405
  · exact node1406
  · exact node1407

end Brent.Paper2.JetCertificate
