import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1536,1568). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1536 : checkNode (1536 : NodeIndex) = true := by
  decide +kernel

private theorem node1537 : checkNode (1537 : NodeIndex) = true := by
  decide +kernel

private theorem node1538 : checkNode (1538 : NodeIndex) = true := by
  decide +kernel

private theorem node1539 : checkNode (1539 : NodeIndex) = true := by
  decide +kernel

private theorem node1540 : checkNode (1540 : NodeIndex) = true := by
  decide +kernel

private theorem node1541 : checkNode (1541 : NodeIndex) = true := by
  decide +kernel

private theorem node1542 : checkNode (1542 : NodeIndex) = true := by
  decide +kernel

private theorem node1543 : checkNode (1543 : NodeIndex) = true := by
  decide +kernel

private theorem node1544 : checkNode (1544 : NodeIndex) = true := by
  decide +kernel

private theorem node1545 : checkNode (1545 : NodeIndex) = true := by
  decide +kernel

private theorem node1546 : checkNode (1546 : NodeIndex) = true := by
  decide +kernel

private theorem node1547 : checkNode (1547 : NodeIndex) = true := by
  decide +kernel

private theorem node1548 : checkNode (1548 : NodeIndex) = true := by
  decide +kernel

private theorem node1549 : checkNode (1549 : NodeIndex) = true := by
  decide +kernel

private theorem node1550 : checkNode (1550 : NodeIndex) = true := by
  decide +kernel

private theorem node1551 : checkNode (1551 : NodeIndex) = true := by
  decide +kernel

private theorem node1552 : checkNode (1552 : NodeIndex) = true := by
  decide +kernel

private theorem node1553 : checkNode (1553 : NodeIndex) = true := by
  decide +kernel

private theorem node1554 : checkNode (1554 : NodeIndex) = true := by
  decide +kernel

private theorem node1555 : checkNode (1555 : NodeIndex) = true := by
  decide +kernel

private theorem node1556 : checkNode (1556 : NodeIndex) = true := by
  decide +kernel

private theorem node1557 : checkNode (1557 : NodeIndex) = true := by
  decide +kernel

private theorem node1558 : checkNode (1558 : NodeIndex) = true := by
  decide +kernel

private theorem node1559 : checkNode (1559 : NodeIndex) = true := by
  decide +kernel

private theorem node1560 : checkNode (1560 : NodeIndex) = true := by
  decide +kernel

private theorem node1561 : checkNode (1561 : NodeIndex) = true := by
  decide +kernel

private theorem node1562 : checkNode (1562 : NodeIndex) = true := by
  decide +kernel

private theorem node1563 : checkNode (1563 : NodeIndex) = true := by
  decide +kernel

private theorem node1564 : checkNode (1564 : NodeIndex) = true := by
  decide +kernel

private theorem node1565 : checkNode (1565 : NodeIndex) = true := by
  decide +kernel

private theorem node1566 : checkNode (1566 : NodeIndex) = true := by
  decide +kernel

private theorem node1567 : checkNode (1567 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock048 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1536 + i.val)) = true := by
  fin_cases i
  · exact node1536
  · exact node1537
  · exact node1538
  · exact node1539
  · exact node1540
  · exact node1541
  · exact node1542
  · exact node1543
  · exact node1544
  · exact node1545
  · exact node1546
  · exact node1547
  · exact node1548
  · exact node1549
  · exact node1550
  · exact node1551
  · exact node1552
  · exact node1553
  · exact node1554
  · exact node1555
  · exact node1556
  · exact node1557
  · exact node1558
  · exact node1559
  · exact node1560
  · exact node1561
  · exact node1562
  · exact node1563
  · exact node1564
  · exact node1565
  · exact node1566
  · exact node1567

end Brent.Paper2.JetCertificate
