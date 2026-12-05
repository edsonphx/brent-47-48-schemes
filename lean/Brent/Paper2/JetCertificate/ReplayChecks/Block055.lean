import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1760,1792). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1760 : checkNode (1760 : NodeIndex) = true := by
  decide +kernel

private theorem node1761 : checkNode (1761 : NodeIndex) = true := by
  decide +kernel

private theorem node1762 : checkNode (1762 : NodeIndex) = true := by
  decide +kernel

private theorem node1763 : checkNode (1763 : NodeIndex) = true := by
  decide +kernel

private theorem node1764 : checkNode (1764 : NodeIndex) = true := by
  decide +kernel

private theorem node1765 : checkNode (1765 : NodeIndex) = true := by
  decide +kernel

private theorem node1766 : checkNode (1766 : NodeIndex) = true := by
  decide +kernel

private theorem node1767 : checkNode (1767 : NodeIndex) = true := by
  decide +kernel

private theorem node1768 : checkNode (1768 : NodeIndex) = true := by
  decide +kernel

private theorem node1769 : checkNode (1769 : NodeIndex) = true := by
  decide +kernel

private theorem node1770 : checkNode (1770 : NodeIndex) = true := by
  decide +kernel

private theorem node1771 : checkNode (1771 : NodeIndex) = true := by
  decide +kernel

private theorem node1772 : checkNode (1772 : NodeIndex) = true := by
  decide +kernel

private theorem node1773 : checkNode (1773 : NodeIndex) = true := by
  decide +kernel

private theorem node1774 : checkNode (1774 : NodeIndex) = true := by
  decide +kernel

private theorem node1775 : checkNode (1775 : NodeIndex) = true := by
  decide +kernel

private theorem node1776 : checkNode (1776 : NodeIndex) = true := by
  decide +kernel

private theorem node1777 : checkNode (1777 : NodeIndex) = true := by
  decide +kernel

private theorem node1778 : checkNode (1778 : NodeIndex) = true := by
  decide +kernel

private theorem node1779 : checkNode (1779 : NodeIndex) = true := by
  decide +kernel

private theorem node1780 : checkNode (1780 : NodeIndex) = true := by
  decide +kernel

private theorem node1781 : checkNode (1781 : NodeIndex) = true := by
  decide +kernel

private theorem node1782 : checkNode (1782 : NodeIndex) = true := by
  decide +kernel

private theorem node1783 : checkNode (1783 : NodeIndex) = true := by
  decide +kernel

private theorem node1784 : checkNode (1784 : NodeIndex) = true := by
  decide +kernel

private theorem node1785 : checkNode (1785 : NodeIndex) = true := by
  decide +kernel

private theorem node1786 : checkNode (1786 : NodeIndex) = true := by
  decide +kernel

private theorem node1787 : checkNode (1787 : NodeIndex) = true := by
  decide +kernel

private theorem node1788 : checkNode (1788 : NodeIndex) = true := by
  decide +kernel

private theorem node1789 : checkNode (1789 : NodeIndex) = true := by
  decide +kernel

private theorem node1790 : checkNode (1790 : NodeIndex) = true := by
  decide +kernel

private theorem node1791 : checkNode (1791 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock055 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1760 + i.val)) = true := by
  fin_cases i
  · exact node1760
  · exact node1761
  · exact node1762
  · exact node1763
  · exact node1764
  · exact node1765
  · exact node1766
  · exact node1767
  · exact node1768
  · exact node1769
  · exact node1770
  · exact node1771
  · exact node1772
  · exact node1773
  · exact node1774
  · exact node1775
  · exact node1776
  · exact node1777
  · exact node1778
  · exact node1779
  · exact node1780
  · exact node1781
  · exact node1782
  · exact node1783
  · exact node1784
  · exact node1785
  · exact node1786
  · exact node1787
  · exact node1788
  · exact node1789
  · exact node1790
  · exact node1791

end Brent.Paper2.JetCertificate
