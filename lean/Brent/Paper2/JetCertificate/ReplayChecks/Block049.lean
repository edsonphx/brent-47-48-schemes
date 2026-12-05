import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1568,1600). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1568 : checkNode (1568 : NodeIndex) = true := by
  decide +kernel

private theorem node1569 : checkNode (1569 : NodeIndex) = true := by
  decide +kernel

private theorem node1570 : checkNode (1570 : NodeIndex) = true := by
  decide +kernel

private theorem node1571 : checkNode (1571 : NodeIndex) = true := by
  decide +kernel

private theorem node1572 : checkNode (1572 : NodeIndex) = true := by
  decide +kernel

private theorem node1573 : checkNode (1573 : NodeIndex) = true := by
  decide +kernel

private theorem node1574 : checkNode (1574 : NodeIndex) = true := by
  decide +kernel

private theorem node1575 : checkNode (1575 : NodeIndex) = true := by
  decide +kernel

private theorem node1576 : checkNode (1576 : NodeIndex) = true := by
  decide +kernel

private theorem node1577 : checkNode (1577 : NodeIndex) = true := by
  decide +kernel

private theorem node1578 : checkNode (1578 : NodeIndex) = true := by
  decide +kernel

private theorem node1579 : checkNode (1579 : NodeIndex) = true := by
  decide +kernel

private theorem node1580 : checkNode (1580 : NodeIndex) = true := by
  decide +kernel

private theorem node1581 : checkNode (1581 : NodeIndex) = true := by
  decide +kernel

private theorem node1582 : checkNode (1582 : NodeIndex) = true := by
  decide +kernel

private theorem node1583 : checkNode (1583 : NodeIndex) = true := by
  decide +kernel

private theorem node1584 : checkNode (1584 : NodeIndex) = true := by
  decide +kernel

private theorem node1585 : checkNode (1585 : NodeIndex) = true := by
  decide +kernel

private theorem node1586 : checkNode (1586 : NodeIndex) = true := by
  decide +kernel

private theorem node1587 : checkNode (1587 : NodeIndex) = true := by
  decide +kernel

private theorem node1588 : checkNode (1588 : NodeIndex) = true := by
  decide +kernel

private theorem node1589 : checkNode (1589 : NodeIndex) = true := by
  decide +kernel

private theorem node1590 : checkNode (1590 : NodeIndex) = true := by
  decide +kernel

private theorem node1591 : checkNode (1591 : NodeIndex) = true := by
  decide +kernel

private theorem node1592 : checkNode (1592 : NodeIndex) = true := by
  decide +kernel

private theorem node1593 : checkNode (1593 : NodeIndex) = true := by
  decide +kernel

private theorem node1594 : checkNode (1594 : NodeIndex) = true := by
  decide +kernel

private theorem node1595 : checkNode (1595 : NodeIndex) = true := by
  decide +kernel

private theorem node1596 : checkNode (1596 : NodeIndex) = true := by
  decide +kernel

private theorem node1597 : checkNode (1597 : NodeIndex) = true := by
  decide +kernel

private theorem node1598 : checkNode (1598 : NodeIndex) = true := by
  decide +kernel

private theorem node1599 : checkNode (1599 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock049 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1568 + i.val)) = true := by
  fin_cases i
  · exact node1568
  · exact node1569
  · exact node1570
  · exact node1571
  · exact node1572
  · exact node1573
  · exact node1574
  · exact node1575
  · exact node1576
  · exact node1577
  · exact node1578
  · exact node1579
  · exact node1580
  · exact node1581
  · exact node1582
  · exact node1583
  · exact node1584
  · exact node1585
  · exact node1586
  · exact node1587
  · exact node1588
  · exact node1589
  · exact node1590
  · exact node1591
  · exact node1592
  · exact node1593
  · exact node1594
  · exact node1595
  · exact node1596
  · exact node1597
  · exact node1598
  · exact node1599

end Brent.Paper2.JetCertificate
