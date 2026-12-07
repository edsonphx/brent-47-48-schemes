import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1600,1632). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1600 : checkNode (1600 : NodeIndex) = true := by
  decide +kernel

private theorem node1601 : checkNode (1601 : NodeIndex) = true := by
  decide +kernel

private theorem node1602 : checkNode (1602 : NodeIndex) = true := by
  decide +kernel

private theorem node1603 : checkNode (1603 : NodeIndex) = true := by
  decide +kernel

private theorem node1604 : checkNode (1604 : NodeIndex) = true := by
  decide +kernel

private theorem node1605 : checkNode (1605 : NodeIndex) = true := by
  decide +kernel

private theorem node1606 : checkNode (1606 : NodeIndex) = true := by
  decide +kernel

private theorem node1607 : checkNode (1607 : NodeIndex) = true := by
  decide +kernel

private theorem node1608 : checkNode (1608 : NodeIndex) = true := by
  decide +kernel

private theorem node1609 : checkNode (1609 : NodeIndex) = true := by
  decide +kernel

private theorem node1610 : checkNode (1610 : NodeIndex) = true := by
  decide +kernel

private theorem node1611 : checkNode (1611 : NodeIndex) = true := by
  decide +kernel

private theorem node1612 : checkNode (1612 : NodeIndex) = true := by
  decide +kernel

private theorem node1613 : checkNode (1613 : NodeIndex) = true := by
  decide +kernel

private theorem node1614 : checkNode (1614 : NodeIndex) = true := by
  decide +kernel

private theorem node1615 : checkNode (1615 : NodeIndex) = true := by
  decide +kernel

private theorem node1616 : checkNode (1616 : NodeIndex) = true := by
  decide +kernel

private theorem node1617 : checkNode (1617 : NodeIndex) = true := by
  decide +kernel

private theorem node1618 : checkNode (1618 : NodeIndex) = true := by
  decide +kernel

private theorem node1619 : checkNode (1619 : NodeIndex) = true := by
  decide +kernel

private theorem node1620 : checkNode (1620 : NodeIndex) = true := by
  decide +kernel

private theorem node1621 : checkNode (1621 : NodeIndex) = true := by
  decide +kernel

private theorem node1622 : checkNode (1622 : NodeIndex) = true := by
  decide +kernel

private theorem node1623 : checkNode (1623 : NodeIndex) = true := by
  decide +kernel

private theorem node1624 : checkNode (1624 : NodeIndex) = true := by
  decide +kernel

private theorem node1625 : checkNode (1625 : NodeIndex) = true := by
  decide +kernel

private theorem node1626 : checkNode (1626 : NodeIndex) = true := by
  decide +kernel

private theorem node1627 : checkNode (1627 : NodeIndex) = true := by
  decide +kernel

private theorem node1628 : checkNode (1628 : NodeIndex) = true := by
  decide +kernel

private theorem node1629 : checkNode (1629 : NodeIndex) = true := by
  decide +kernel

private theorem node1630 : checkNode (1630 : NodeIndex) = true := by
  decide +kernel

private theorem node1631 : checkNode (1631 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock050 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1600 + i.val)) = true := by
  fin_cases i
  · exact node1600
  · exact node1601
  · exact node1602
  · exact node1603
  · exact node1604
  · exact node1605
  · exact node1606
  · exact node1607
  · exact node1608
  · exact node1609
  · exact node1610
  · exact node1611
  · exact node1612
  · exact node1613
  · exact node1614
  · exact node1615
  · exact node1616
  · exact node1617
  · exact node1618
  · exact node1619
  · exact node1620
  · exact node1621
  · exact node1622
  · exact node1623
  · exact node1624
  · exact node1625
  · exact node1626
  · exact node1627
  · exact node1628
  · exact node1629
  · exact node1630
  · exact node1631

end Brent.Paper2.JetCertificate
