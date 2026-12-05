import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1472,1504). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1472 : checkNode (1472 : NodeIndex) = true := by
  decide +kernel

private theorem node1473 : checkNode (1473 : NodeIndex) = true := by
  decide +kernel

private theorem node1474 : checkNode (1474 : NodeIndex) = true := by
  decide +kernel

private theorem node1475 : checkNode (1475 : NodeIndex) = true := by
  decide +kernel

private theorem node1476 : checkNode (1476 : NodeIndex) = true := by
  decide +kernel

private theorem node1477 : checkNode (1477 : NodeIndex) = true := by
  decide +kernel

private theorem node1478 : checkNode (1478 : NodeIndex) = true := by
  decide +kernel

private theorem node1479 : checkNode (1479 : NodeIndex) = true := by
  decide +kernel

private theorem node1480 : checkNode (1480 : NodeIndex) = true := by
  decide +kernel

private theorem node1481 : checkNode (1481 : NodeIndex) = true := by
  decide +kernel

private theorem node1482 : checkNode (1482 : NodeIndex) = true := by
  decide +kernel

private theorem node1483 : checkNode (1483 : NodeIndex) = true := by
  decide +kernel

private theorem node1484 : checkNode (1484 : NodeIndex) = true := by
  decide +kernel

private theorem node1485 : checkNode (1485 : NodeIndex) = true := by
  decide +kernel

private theorem node1486 : checkNode (1486 : NodeIndex) = true := by
  decide +kernel

private theorem node1487 : checkNode (1487 : NodeIndex) = true := by
  decide +kernel

private theorem node1488 : checkNode (1488 : NodeIndex) = true := by
  decide +kernel

private theorem node1489 : checkNode (1489 : NodeIndex) = true := by
  decide +kernel

private theorem node1490 : checkNode (1490 : NodeIndex) = true := by
  decide +kernel

private theorem node1491 : checkNode (1491 : NodeIndex) = true := by
  decide +kernel

private theorem node1492 : checkNode (1492 : NodeIndex) = true := by
  decide +kernel

private theorem node1493 : checkNode (1493 : NodeIndex) = true := by
  decide +kernel

private theorem node1494 : checkNode (1494 : NodeIndex) = true := by
  decide +kernel

private theorem node1495 : checkNode (1495 : NodeIndex) = true := by
  decide +kernel

private theorem node1496 : checkNode (1496 : NodeIndex) = true := by
  decide +kernel

private theorem node1497 : checkNode (1497 : NodeIndex) = true := by
  decide +kernel

private theorem node1498 : checkNode (1498 : NodeIndex) = true := by
  decide +kernel

private theorem node1499 : checkNode (1499 : NodeIndex) = true := by
  decide +kernel

private theorem node1500 : checkNode (1500 : NodeIndex) = true := by
  decide +kernel

private theorem node1501 : checkNode (1501 : NodeIndex) = true := by
  decide +kernel

private theorem node1502 : checkNode (1502 : NodeIndex) = true := by
  decide +kernel

private theorem node1503 : checkNode (1503 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock046 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1472 + i.val)) = true := by
  fin_cases i
  · exact node1472
  · exact node1473
  · exact node1474
  · exact node1475
  · exact node1476
  · exact node1477
  · exact node1478
  · exact node1479
  · exact node1480
  · exact node1481
  · exact node1482
  · exact node1483
  · exact node1484
  · exact node1485
  · exact node1486
  · exact node1487
  · exact node1488
  · exact node1489
  · exact node1490
  · exact node1491
  · exact node1492
  · exact node1493
  · exact node1494
  · exact node1495
  · exact node1496
  · exact node1497
  · exact node1498
  · exact node1499
  · exact node1500
  · exact node1501
  · exact node1502
  · exact node1503

end Brent.Paper2.JetCertificate
