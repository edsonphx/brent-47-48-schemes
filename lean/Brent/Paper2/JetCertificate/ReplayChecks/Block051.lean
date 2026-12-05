import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1632,1664). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1632 : checkNode (1632 : NodeIndex) = true := by
  decide +kernel

private theorem node1633 : checkNode (1633 : NodeIndex) = true := by
  decide +kernel

private theorem node1634 : checkNode (1634 : NodeIndex) = true := by
  decide +kernel

private theorem node1635 : checkNode (1635 : NodeIndex) = true := by
  decide +kernel

private theorem node1636 : checkNode (1636 : NodeIndex) = true := by
  decide +kernel

private theorem node1637 : checkNode (1637 : NodeIndex) = true := by
  decide +kernel

private theorem node1638 : checkNode (1638 : NodeIndex) = true := by
  decide +kernel

private theorem node1639 : checkNode (1639 : NodeIndex) = true := by
  decide +kernel

private theorem node1640 : checkNode (1640 : NodeIndex) = true := by
  decide +kernel

private theorem node1641 : checkNode (1641 : NodeIndex) = true := by
  decide +kernel

private theorem node1642 : checkNode (1642 : NodeIndex) = true := by
  decide +kernel

private theorem node1643 : checkNode (1643 : NodeIndex) = true := by
  decide +kernel

private theorem node1644 : checkNode (1644 : NodeIndex) = true := by
  decide +kernel

private theorem node1645 : checkNode (1645 : NodeIndex) = true := by
  decide +kernel

private theorem node1646 : checkNode (1646 : NodeIndex) = true := by
  decide +kernel

private theorem node1647 : checkNode (1647 : NodeIndex) = true := by
  decide +kernel

private theorem node1648 : checkNode (1648 : NodeIndex) = true := by
  decide +kernel

private theorem node1649 : checkNode (1649 : NodeIndex) = true := by
  decide +kernel

private theorem node1650 : checkNode (1650 : NodeIndex) = true := by
  decide +kernel

private theorem node1651 : checkNode (1651 : NodeIndex) = true := by
  decide +kernel

private theorem node1652 : checkNode (1652 : NodeIndex) = true := by
  decide +kernel

private theorem node1653 : checkNode (1653 : NodeIndex) = true := by
  decide +kernel

private theorem node1654 : checkNode (1654 : NodeIndex) = true := by
  decide +kernel

private theorem node1655 : checkNode (1655 : NodeIndex) = true := by
  decide +kernel

private theorem node1656 : checkNode (1656 : NodeIndex) = true := by
  decide +kernel

private theorem node1657 : checkNode (1657 : NodeIndex) = true := by
  decide +kernel

private theorem node1658 : checkNode (1658 : NodeIndex) = true := by
  decide +kernel

private theorem node1659 : checkNode (1659 : NodeIndex) = true := by
  decide +kernel

private theorem node1660 : checkNode (1660 : NodeIndex) = true := by
  decide +kernel

private theorem node1661 : checkNode (1661 : NodeIndex) = true := by
  decide +kernel

private theorem node1662 : checkNode (1662 : NodeIndex) = true := by
  decide +kernel

private theorem node1663 : checkNode (1663 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock051 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1632 + i.val)) = true := by
  fin_cases i
  · exact node1632
  · exact node1633
  · exact node1634
  · exact node1635
  · exact node1636
  · exact node1637
  · exact node1638
  · exact node1639
  · exact node1640
  · exact node1641
  · exact node1642
  · exact node1643
  · exact node1644
  · exact node1645
  · exact node1646
  · exact node1647
  · exact node1648
  · exact node1649
  · exact node1650
  · exact node1651
  · exact node1652
  · exact node1653
  · exact node1654
  · exact node1655
  · exact node1656
  · exact node1657
  · exact node1658
  · exact node1659
  · exact node1660
  · exact node1661
  · exact node1662
  · exact node1663

end Brent.Paper2.JetCertificate
