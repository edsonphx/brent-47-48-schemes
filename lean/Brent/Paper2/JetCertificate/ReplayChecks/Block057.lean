import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1824,1856). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1824 : checkNode (1824 : NodeIndex) = true := by
  decide +kernel

private theorem node1825 : checkNode (1825 : NodeIndex) = true := by
  decide +kernel

private theorem node1826 : checkNode (1826 : NodeIndex) = true := by
  decide +kernel

private theorem node1827 : checkNode (1827 : NodeIndex) = true := by
  decide +kernel

private theorem node1828 : checkNode (1828 : NodeIndex) = true := by
  decide +kernel

private theorem node1829 : checkNode (1829 : NodeIndex) = true := by
  decide +kernel

private theorem node1830 : checkNode (1830 : NodeIndex) = true := by
  decide +kernel

private theorem node1831 : checkNode (1831 : NodeIndex) = true := by
  decide +kernel

private theorem node1832 : checkNode (1832 : NodeIndex) = true := by
  decide +kernel

private theorem node1833 : checkNode (1833 : NodeIndex) = true := by
  decide +kernel

private theorem node1834 : checkNode (1834 : NodeIndex) = true := by
  decide +kernel

private theorem node1835 : checkNode (1835 : NodeIndex) = true := by
  decide +kernel

private theorem node1836 : checkNode (1836 : NodeIndex) = true := by
  decide +kernel

private theorem node1837 : checkNode (1837 : NodeIndex) = true := by
  decide +kernel

private theorem node1838 : checkNode (1838 : NodeIndex) = true := by
  decide +kernel

private theorem node1839 : checkNode (1839 : NodeIndex) = true := by
  decide +kernel

private theorem node1840 : checkNode (1840 : NodeIndex) = true := by
  decide +kernel

private theorem node1841 : checkNode (1841 : NodeIndex) = true := by
  decide +kernel

private theorem node1842 : checkNode (1842 : NodeIndex) = true := by
  decide +kernel

private theorem node1843 : checkNode (1843 : NodeIndex) = true := by
  decide +kernel

private theorem node1844 : checkNode (1844 : NodeIndex) = true := by
  decide +kernel

private theorem node1845 : checkNode (1845 : NodeIndex) = true := by
  decide +kernel

private theorem node1846 : checkNode (1846 : NodeIndex) = true := by
  decide +kernel

private theorem node1847 : checkNode (1847 : NodeIndex) = true := by
  decide +kernel

private theorem node1848 : checkNode (1848 : NodeIndex) = true := by
  decide +kernel

private theorem node1849 : checkNode (1849 : NodeIndex) = true := by
  decide +kernel

private theorem node1850 : checkNode (1850 : NodeIndex) = true := by
  decide +kernel

private theorem node1851 : checkNode (1851 : NodeIndex) = true := by
  decide +kernel

private theorem node1852 : checkNode (1852 : NodeIndex) = true := by
  decide +kernel

private theorem node1853 : checkNode (1853 : NodeIndex) = true := by
  decide +kernel

private theorem node1854 : checkNode (1854 : NodeIndex) = true := by
  decide +kernel

private theorem node1855 : checkNode (1855 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock057 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1824 + i.val)) = true := by
  fin_cases i
  · exact node1824
  · exact node1825
  · exact node1826
  · exact node1827
  · exact node1828
  · exact node1829
  · exact node1830
  · exact node1831
  · exact node1832
  · exact node1833
  · exact node1834
  · exact node1835
  · exact node1836
  · exact node1837
  · exact node1838
  · exact node1839
  · exact node1840
  · exact node1841
  · exact node1842
  · exact node1843
  · exact node1844
  · exact node1845
  · exact node1846
  · exact node1847
  · exact node1848
  · exact node1849
  · exact node1850
  · exact node1851
  · exact node1852
  · exact node1853
  · exact node1854
  · exact node1855

end Brent.Paper2.JetCertificate
