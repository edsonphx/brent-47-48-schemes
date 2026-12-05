import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1792,1824). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1792 : checkNode (1792 : NodeIndex) = true := by
  decide +kernel

private theorem node1793 : checkNode (1793 : NodeIndex) = true := by
  decide +kernel

private theorem node1794 : checkNode (1794 : NodeIndex) = true := by
  decide +kernel

private theorem node1795 : checkNode (1795 : NodeIndex) = true := by
  decide +kernel

private theorem node1796 : checkNode (1796 : NodeIndex) = true := by
  decide +kernel

private theorem node1797 : checkNode (1797 : NodeIndex) = true := by
  decide +kernel

private theorem node1798 : checkNode (1798 : NodeIndex) = true := by
  decide +kernel

private theorem node1799 : checkNode (1799 : NodeIndex) = true := by
  decide +kernel

private theorem node1800 : checkNode (1800 : NodeIndex) = true := by
  decide +kernel

private theorem node1801 : checkNode (1801 : NodeIndex) = true := by
  decide +kernel

private theorem node1802 : checkNode (1802 : NodeIndex) = true := by
  decide +kernel

private theorem node1803 : checkNode (1803 : NodeIndex) = true := by
  decide +kernel

private theorem node1804 : checkNode (1804 : NodeIndex) = true := by
  decide +kernel

private theorem node1805 : checkNode (1805 : NodeIndex) = true := by
  decide +kernel

private theorem node1806 : checkNode (1806 : NodeIndex) = true := by
  decide +kernel

private theorem node1807 : checkNode (1807 : NodeIndex) = true := by
  decide +kernel

private theorem node1808 : checkNode (1808 : NodeIndex) = true := by
  decide +kernel

private theorem node1809 : checkNode (1809 : NodeIndex) = true := by
  decide +kernel

private theorem node1810 : checkNode (1810 : NodeIndex) = true := by
  decide +kernel

private theorem node1811 : checkNode (1811 : NodeIndex) = true := by
  decide +kernel

private theorem node1812 : checkNode (1812 : NodeIndex) = true := by
  decide +kernel

private theorem node1813 : checkNode (1813 : NodeIndex) = true := by
  decide +kernel

private theorem node1814 : checkNode (1814 : NodeIndex) = true := by
  decide +kernel

private theorem node1815 : checkNode (1815 : NodeIndex) = true := by
  decide +kernel

private theorem node1816 : checkNode (1816 : NodeIndex) = true := by
  decide +kernel

private theorem node1817 : checkNode (1817 : NodeIndex) = true := by
  decide +kernel

private theorem node1818 : checkNode (1818 : NodeIndex) = true := by
  decide +kernel

private theorem node1819 : checkNode (1819 : NodeIndex) = true := by
  decide +kernel

private theorem node1820 : checkNode (1820 : NodeIndex) = true := by
  decide +kernel

private theorem node1821 : checkNode (1821 : NodeIndex) = true := by
  decide +kernel

private theorem node1822 : checkNode (1822 : NodeIndex) = true := by
  decide +kernel

private theorem node1823 : checkNode (1823 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock056 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1792 + i.val)) = true := by
  fin_cases i
  · exact node1792
  · exact node1793
  · exact node1794
  · exact node1795
  · exact node1796
  · exact node1797
  · exact node1798
  · exact node1799
  · exact node1800
  · exact node1801
  · exact node1802
  · exact node1803
  · exact node1804
  · exact node1805
  · exact node1806
  · exact node1807
  · exact node1808
  · exact node1809
  · exact node1810
  · exact node1811
  · exact node1812
  · exact node1813
  · exact node1814
  · exact node1815
  · exact node1816
  · exact node1817
  · exact node1818
  · exact node1819
  · exact node1820
  · exact node1821
  · exact node1822
  · exact node1823

end Brent.Paper2.JetCertificate
