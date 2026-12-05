import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1856,1888). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1856 : checkNode (1856 : NodeIndex) = true := by
  decide +kernel

private theorem node1857 : checkNode (1857 : NodeIndex) = true := by
  decide +kernel

private theorem node1858 : checkNode (1858 : NodeIndex) = true := by
  decide +kernel

private theorem node1859 : checkNode (1859 : NodeIndex) = true := by
  decide +kernel

private theorem node1860 : checkNode (1860 : NodeIndex) = true := by
  decide +kernel

private theorem node1861 : checkNode (1861 : NodeIndex) = true := by
  decide +kernel

private theorem node1862 : checkNode (1862 : NodeIndex) = true := by
  decide +kernel

private theorem node1863 : checkNode (1863 : NodeIndex) = true := by
  decide +kernel

private theorem node1864 : checkNode (1864 : NodeIndex) = true := by
  decide +kernel

private theorem node1865 : checkNode (1865 : NodeIndex) = true := by
  decide +kernel

private theorem node1866 : checkNode (1866 : NodeIndex) = true := by
  decide +kernel

private theorem node1867 : checkNode (1867 : NodeIndex) = true := by
  decide +kernel

private theorem node1868 : checkNode (1868 : NodeIndex) = true := by
  decide +kernel

private theorem node1869 : checkNode (1869 : NodeIndex) = true := by
  decide +kernel

private theorem node1870 : checkNode (1870 : NodeIndex) = true := by
  decide +kernel

private theorem node1871 : checkNode (1871 : NodeIndex) = true := by
  decide +kernel

private theorem node1872 : checkNode (1872 : NodeIndex) = true := by
  decide +kernel

private theorem node1873 : checkNode (1873 : NodeIndex) = true := by
  decide +kernel

private theorem node1874 : checkNode (1874 : NodeIndex) = true := by
  decide +kernel

private theorem node1875 : checkNode (1875 : NodeIndex) = true := by
  decide +kernel

private theorem node1876 : checkNode (1876 : NodeIndex) = true := by
  decide +kernel

private theorem node1877 : checkNode (1877 : NodeIndex) = true := by
  decide +kernel

private theorem node1878 : checkNode (1878 : NodeIndex) = true := by
  decide +kernel

private theorem node1879 : checkNode (1879 : NodeIndex) = true := by
  decide +kernel

private theorem node1880 : checkNode (1880 : NodeIndex) = true := by
  decide +kernel

private theorem node1881 : checkNode (1881 : NodeIndex) = true := by
  decide +kernel

private theorem node1882 : checkNode (1882 : NodeIndex) = true := by
  decide +kernel

private theorem node1883 : checkNode (1883 : NodeIndex) = true := by
  decide +kernel

private theorem node1884 : checkNode (1884 : NodeIndex) = true := by
  decide +kernel

private theorem node1885 : checkNode (1885 : NodeIndex) = true := by
  decide +kernel

private theorem node1886 : checkNode (1886 : NodeIndex) = true := by
  decide +kernel

private theorem node1887 : checkNode (1887 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock058 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1856 + i.val)) = true := by
  fin_cases i
  · exact node1856
  · exact node1857
  · exact node1858
  · exact node1859
  · exact node1860
  · exact node1861
  · exact node1862
  · exact node1863
  · exact node1864
  · exact node1865
  · exact node1866
  · exact node1867
  · exact node1868
  · exact node1869
  · exact node1870
  · exact node1871
  · exact node1872
  · exact node1873
  · exact node1874
  · exact node1875
  · exact node1876
  · exact node1877
  · exact node1878
  · exact node1879
  · exact node1880
  · exact node1881
  · exact node1882
  · exact node1883
  · exact node1884
  · exact node1885
  · exact node1886
  · exact node1887

end Brent.Paper2.JetCertificate
