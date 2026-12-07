import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1664,1696). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1664 : checkNode (1664 : NodeIndex) = true := by
  decide +kernel

private theorem node1665 : checkNode (1665 : NodeIndex) = true := by
  decide +kernel

private theorem node1666 : checkNode (1666 : NodeIndex) = true := by
  decide +kernel

private theorem node1667 : checkNode (1667 : NodeIndex) = true := by
  decide +kernel

private theorem node1668 : checkNode (1668 : NodeIndex) = true := by
  decide +kernel

private theorem node1669 : checkNode (1669 : NodeIndex) = true := by
  decide +kernel

private theorem node1670 : checkNode (1670 : NodeIndex) = true := by
  decide +kernel

private theorem node1671 : checkNode (1671 : NodeIndex) = true := by
  decide +kernel

private theorem node1672 : checkNode (1672 : NodeIndex) = true := by
  decide +kernel

private theorem node1673 : checkNode (1673 : NodeIndex) = true := by
  decide +kernel

private theorem node1674 : checkNode (1674 : NodeIndex) = true := by
  decide +kernel

private theorem node1675 : checkNode (1675 : NodeIndex) = true := by
  decide +kernel

private theorem node1676 : checkNode (1676 : NodeIndex) = true := by
  decide +kernel

private theorem node1677 : checkNode (1677 : NodeIndex) = true := by
  decide +kernel

private theorem node1678 : checkNode (1678 : NodeIndex) = true := by
  decide +kernel

private theorem node1679 : checkNode (1679 : NodeIndex) = true := by
  decide +kernel

private theorem node1680 : checkNode (1680 : NodeIndex) = true := by
  decide +kernel

private theorem node1681 : checkNode (1681 : NodeIndex) = true := by
  decide +kernel

private theorem node1682 : checkNode (1682 : NodeIndex) = true := by
  decide +kernel

private theorem node1683 : checkNode (1683 : NodeIndex) = true := by
  decide +kernel

private theorem node1684 : checkNode (1684 : NodeIndex) = true := by
  decide +kernel

private theorem node1685 : checkNode (1685 : NodeIndex) = true := by
  decide +kernel

private theorem node1686 : checkNode (1686 : NodeIndex) = true := by
  decide +kernel

private theorem node1687 : checkNode (1687 : NodeIndex) = true := by
  decide +kernel

private theorem node1688 : checkNode (1688 : NodeIndex) = true := by
  decide +kernel

private theorem node1689 : checkNode (1689 : NodeIndex) = true := by
  decide +kernel

private theorem node1690 : checkNode (1690 : NodeIndex) = true := by
  decide +kernel

private theorem node1691 : checkNode (1691 : NodeIndex) = true := by
  decide +kernel

private theorem node1692 : checkNode (1692 : NodeIndex) = true := by
  decide +kernel

private theorem node1693 : checkNode (1693 : NodeIndex) = true := by
  decide +kernel

private theorem node1694 : checkNode (1694 : NodeIndex) = true := by
  decide +kernel

private theorem node1695 : checkNode (1695 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock052 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1664 + i.val)) = true := by
  fin_cases i
  · exact node1664
  · exact node1665
  · exact node1666
  · exact node1667
  · exact node1668
  · exact node1669
  · exact node1670
  · exact node1671
  · exact node1672
  · exact node1673
  · exact node1674
  · exact node1675
  · exact node1676
  · exact node1677
  · exact node1678
  · exact node1679
  · exact node1680
  · exact node1681
  · exact node1682
  · exact node1683
  · exact node1684
  · exact node1685
  · exact node1686
  · exact node1687
  · exact node1688
  · exact node1689
  · exact node1690
  · exact node1691
  · exact node1692
  · exact node1693
  · exact node1694
  · exact node1695

end Brent.Paper2.JetCertificate
