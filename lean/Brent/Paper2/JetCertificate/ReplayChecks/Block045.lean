import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1440,1472). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1440 : checkNode (1440 : NodeIndex) = true := by
  decide +kernel

private theorem node1441 : checkNode (1441 : NodeIndex) = true := by
  decide +kernel

private theorem node1442 : checkNode (1442 : NodeIndex) = true := by
  decide +kernel

private theorem node1443 : checkNode (1443 : NodeIndex) = true := by
  decide +kernel

private theorem node1444 : checkNode (1444 : NodeIndex) = true := by
  decide +kernel

private theorem node1445 : checkNode (1445 : NodeIndex) = true := by
  decide +kernel

private theorem node1446 : checkNode (1446 : NodeIndex) = true := by
  decide +kernel

private theorem node1447 : checkNode (1447 : NodeIndex) = true := by
  decide +kernel

private theorem node1448 : checkNode (1448 : NodeIndex) = true := by
  decide +kernel

private theorem node1449 : checkNode (1449 : NodeIndex) = true := by
  decide +kernel

private theorem node1450 : checkNode (1450 : NodeIndex) = true := by
  decide +kernel

private theorem node1451 : checkNode (1451 : NodeIndex) = true := by
  decide +kernel

private theorem node1452 : checkNode (1452 : NodeIndex) = true := by
  decide +kernel

private theorem node1453 : checkNode (1453 : NodeIndex) = true := by
  decide +kernel

private theorem node1454 : checkNode (1454 : NodeIndex) = true := by
  decide +kernel

private theorem node1455 : checkNode (1455 : NodeIndex) = true := by
  decide +kernel

private theorem node1456 : checkNode (1456 : NodeIndex) = true := by
  decide +kernel

private theorem node1457 : checkNode (1457 : NodeIndex) = true := by
  decide +kernel

private theorem node1458 : checkNode (1458 : NodeIndex) = true := by
  decide +kernel

private theorem node1459 : checkNode (1459 : NodeIndex) = true := by
  decide +kernel

private theorem node1460 : checkNode (1460 : NodeIndex) = true := by
  decide +kernel

private theorem node1461 : checkNode (1461 : NodeIndex) = true := by
  decide +kernel

private theorem node1462 : checkNode (1462 : NodeIndex) = true := by
  decide +kernel

private theorem node1463 : checkNode (1463 : NodeIndex) = true := by
  decide +kernel

private theorem node1464 : checkNode (1464 : NodeIndex) = true := by
  decide +kernel

private theorem node1465 : checkNode (1465 : NodeIndex) = true := by
  decide +kernel

private theorem node1466 : checkNode (1466 : NodeIndex) = true := by
  decide +kernel

private theorem node1467 : checkNode (1467 : NodeIndex) = true := by
  decide +kernel

private theorem node1468 : checkNode (1468 : NodeIndex) = true := by
  decide +kernel

private theorem node1469 : checkNode (1469 : NodeIndex) = true := by
  decide +kernel

private theorem node1470 : checkNode (1470 : NodeIndex) = true := by
  decide +kernel

private theorem node1471 : checkNode (1471 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock045 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1440 + i.val)) = true := by
  fin_cases i
  · exact node1440
  · exact node1441
  · exact node1442
  · exact node1443
  · exact node1444
  · exact node1445
  · exact node1446
  · exact node1447
  · exact node1448
  · exact node1449
  · exact node1450
  · exact node1451
  · exact node1452
  · exact node1453
  · exact node1454
  · exact node1455
  · exact node1456
  · exact node1457
  · exact node1458
  · exact node1459
  · exact node1460
  · exact node1461
  · exact node1462
  · exact node1463
  · exact node1464
  · exact node1465
  · exact node1466
  · exact node1467
  · exact node1468
  · exact node1469
  · exact node1470
  · exact node1471

end Brent.Paper2.JetCertificate
