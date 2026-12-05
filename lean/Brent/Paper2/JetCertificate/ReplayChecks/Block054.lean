import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1728,1760). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1728 : checkNode (1728 : NodeIndex) = true := by
  decide +kernel

private theorem node1729 : checkNode (1729 : NodeIndex) = true := by
  decide +kernel

private theorem node1730 : checkNode (1730 : NodeIndex) = true := by
  decide +kernel

private theorem node1731 : checkNode (1731 : NodeIndex) = true := by
  decide +kernel

private theorem node1732 : checkNode (1732 : NodeIndex) = true := by
  decide +kernel

private theorem node1733 : checkNode (1733 : NodeIndex) = true := by
  decide +kernel

private theorem node1734 : checkNode (1734 : NodeIndex) = true := by
  decide +kernel

private theorem node1735 : checkNode (1735 : NodeIndex) = true := by
  decide +kernel

private theorem node1736 : checkNode (1736 : NodeIndex) = true := by
  decide +kernel

private theorem node1737 : checkNode (1737 : NodeIndex) = true := by
  decide +kernel

private theorem node1738 : checkNode (1738 : NodeIndex) = true := by
  decide +kernel

private theorem node1739 : checkNode (1739 : NodeIndex) = true := by
  decide +kernel

private theorem node1740 : checkNode (1740 : NodeIndex) = true := by
  decide +kernel

private theorem node1741 : checkNode (1741 : NodeIndex) = true := by
  decide +kernel

private theorem node1742 : checkNode (1742 : NodeIndex) = true := by
  decide +kernel

private theorem node1743 : checkNode (1743 : NodeIndex) = true := by
  decide +kernel

private theorem node1744 : checkNode (1744 : NodeIndex) = true := by
  decide +kernel

private theorem node1745 : checkNode (1745 : NodeIndex) = true := by
  decide +kernel

private theorem node1746 : checkNode (1746 : NodeIndex) = true := by
  decide +kernel

private theorem node1747 : checkNode (1747 : NodeIndex) = true := by
  decide +kernel

private theorem node1748 : checkNode (1748 : NodeIndex) = true := by
  decide +kernel

private theorem node1749 : checkNode (1749 : NodeIndex) = true := by
  decide +kernel

private theorem node1750 : checkNode (1750 : NodeIndex) = true := by
  decide +kernel

private theorem node1751 : checkNode (1751 : NodeIndex) = true := by
  decide +kernel

private theorem node1752 : checkNode (1752 : NodeIndex) = true := by
  decide +kernel

private theorem node1753 : checkNode (1753 : NodeIndex) = true := by
  decide +kernel

private theorem node1754 : checkNode (1754 : NodeIndex) = true := by
  decide +kernel

private theorem node1755 : checkNode (1755 : NodeIndex) = true := by
  decide +kernel

private theorem node1756 : checkNode (1756 : NodeIndex) = true := by
  decide +kernel

private theorem node1757 : checkNode (1757 : NodeIndex) = true := by
  decide +kernel

private theorem node1758 : checkNode (1758 : NodeIndex) = true := by
  decide +kernel

private theorem node1759 : checkNode (1759 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock054 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1728 + i.val)) = true := by
  fin_cases i
  · exact node1728
  · exact node1729
  · exact node1730
  · exact node1731
  · exact node1732
  · exact node1733
  · exact node1734
  · exact node1735
  · exact node1736
  · exact node1737
  · exact node1738
  · exact node1739
  · exact node1740
  · exact node1741
  · exact node1742
  · exact node1743
  · exact node1744
  · exact node1745
  · exact node1746
  · exact node1747
  · exact node1748
  · exact node1749
  · exact node1750
  · exact node1751
  · exact node1752
  · exact node1753
  · exact node1754
  · exact node1755
  · exact node1756
  · exact node1757
  · exact node1758
  · exact node1759

end Brent.Paper2.JetCertificate
