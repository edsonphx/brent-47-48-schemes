import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1408,1440). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1408 : checkNode (1408 : NodeIndex) = true := by
  decide +kernel

private theorem node1409 : checkNode (1409 : NodeIndex) = true := by
  decide +kernel

private theorem node1410 : checkNode (1410 : NodeIndex) = true := by
  decide +kernel

private theorem node1411 : checkNode (1411 : NodeIndex) = true := by
  decide +kernel

private theorem node1412 : checkNode (1412 : NodeIndex) = true := by
  decide +kernel

private theorem node1413 : checkNode (1413 : NodeIndex) = true := by
  decide +kernel

private theorem node1414 : checkNode (1414 : NodeIndex) = true := by
  decide +kernel

private theorem node1415 : checkNode (1415 : NodeIndex) = true := by
  decide +kernel

private theorem node1416 : checkNode (1416 : NodeIndex) = true := by
  decide +kernel

private theorem node1417 : checkNode (1417 : NodeIndex) = true := by
  decide +kernel

private theorem node1418 : checkNode (1418 : NodeIndex) = true := by
  decide +kernel

private theorem node1419 : checkNode (1419 : NodeIndex) = true := by
  decide +kernel

private theorem node1420 : checkNode (1420 : NodeIndex) = true := by
  decide +kernel

private theorem node1421 : checkNode (1421 : NodeIndex) = true := by
  decide +kernel

private theorem node1422 : checkNode (1422 : NodeIndex) = true := by
  decide +kernel

private theorem node1423 : checkNode (1423 : NodeIndex) = true := by
  decide +kernel

private theorem node1424 : checkNode (1424 : NodeIndex) = true := by
  decide +kernel

private theorem node1425 : checkNode (1425 : NodeIndex) = true := by
  decide +kernel

private theorem node1426 : checkNode (1426 : NodeIndex) = true := by
  decide +kernel

private theorem node1427 : checkNode (1427 : NodeIndex) = true := by
  decide +kernel

private theorem node1428 : checkNode (1428 : NodeIndex) = true := by
  decide +kernel

private theorem node1429 : checkNode (1429 : NodeIndex) = true := by
  decide +kernel

private theorem node1430 : checkNode (1430 : NodeIndex) = true := by
  decide +kernel

private theorem node1431 : checkNode (1431 : NodeIndex) = true := by
  decide +kernel

private theorem node1432 : checkNode (1432 : NodeIndex) = true := by
  decide +kernel

private theorem node1433 : checkNode (1433 : NodeIndex) = true := by
  decide +kernel

private theorem node1434 : checkNode (1434 : NodeIndex) = true := by
  decide +kernel

private theorem node1435 : checkNode (1435 : NodeIndex) = true := by
  decide +kernel

private theorem node1436 : checkNode (1436 : NodeIndex) = true := by
  decide +kernel

private theorem node1437 : checkNode (1437 : NodeIndex) = true := by
  decide +kernel

private theorem node1438 : checkNode (1438 : NodeIndex) = true := by
  decide +kernel

private theorem node1439 : checkNode (1439 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock044 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1408 + i.val)) = true := by
  fin_cases i
  · exact node1408
  · exact node1409
  · exact node1410
  · exact node1411
  · exact node1412
  · exact node1413
  · exact node1414
  · exact node1415
  · exact node1416
  · exact node1417
  · exact node1418
  · exact node1419
  · exact node1420
  · exact node1421
  · exact node1422
  · exact node1423
  · exact node1424
  · exact node1425
  · exact node1426
  · exact node1427
  · exact node1428
  · exact node1429
  · exact node1430
  · exact node1431
  · exact node1432
  · exact node1433
  · exact node1434
  · exact node1435
  · exact node1436
  · exact node1437
  · exact node1438
  · exact node1439

end Brent.Paper2.JetCertificate
