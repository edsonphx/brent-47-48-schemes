import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1888,1920). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1888 : checkNode (1888 : NodeIndex) = true := by
  decide +kernel

private theorem node1889 : checkNode (1889 : NodeIndex) = true := by
  decide +kernel

private theorem node1890 : checkNode (1890 : NodeIndex) = true := by
  decide +kernel

private theorem node1891 : checkNode (1891 : NodeIndex) = true := by
  decide +kernel

private theorem node1892 : checkNode (1892 : NodeIndex) = true := by
  decide +kernel

private theorem node1893 : checkNode (1893 : NodeIndex) = true := by
  decide +kernel

private theorem node1894 : checkNode (1894 : NodeIndex) = true := by
  decide +kernel

private theorem node1895 : checkNode (1895 : NodeIndex) = true := by
  decide +kernel

private theorem node1896 : checkNode (1896 : NodeIndex) = true := by
  decide +kernel

private theorem node1897 : checkNode (1897 : NodeIndex) = true := by
  decide +kernel

private theorem node1898 : checkNode (1898 : NodeIndex) = true := by
  decide +kernel

private theorem node1899 : checkNode (1899 : NodeIndex) = true := by
  decide +kernel

private theorem node1900 : checkNode (1900 : NodeIndex) = true := by
  decide +kernel

private theorem node1901 : checkNode (1901 : NodeIndex) = true := by
  decide +kernel

private theorem node1902 : checkNode (1902 : NodeIndex) = true := by
  decide +kernel

private theorem node1903 : checkNode (1903 : NodeIndex) = true := by
  decide +kernel

private theorem node1904 : checkNode (1904 : NodeIndex) = true := by
  decide +kernel

private theorem node1905 : checkNode (1905 : NodeIndex) = true := by
  decide +kernel

private theorem node1906 : checkNode (1906 : NodeIndex) = true := by
  decide +kernel

private theorem node1907 : checkNode (1907 : NodeIndex) = true := by
  decide +kernel

private theorem node1908 : checkNode (1908 : NodeIndex) = true := by
  decide +kernel

private theorem node1909 : checkNode (1909 : NodeIndex) = true := by
  decide +kernel

private theorem node1910 : checkNode (1910 : NodeIndex) = true := by
  decide +kernel

private theorem node1911 : checkNode (1911 : NodeIndex) = true := by
  decide +kernel

private theorem node1912 : checkNode (1912 : NodeIndex) = true := by
  decide +kernel

private theorem node1913 : checkNode (1913 : NodeIndex) = true := by
  decide +kernel

private theorem node1914 : checkNode (1914 : NodeIndex) = true := by
  decide +kernel

private theorem node1915 : checkNode (1915 : NodeIndex) = true := by
  decide +kernel

private theorem node1916 : checkNode (1916 : NodeIndex) = true := by
  decide +kernel

private theorem node1917 : checkNode (1917 : NodeIndex) = true := by
  decide +kernel

private theorem node1918 : checkNode (1918 : NodeIndex) = true := by
  decide +kernel

private theorem node1919 : checkNode (1919 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock059 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1888 + i.val)) = true := by
  fin_cases i
  · exact node1888
  · exact node1889
  · exact node1890
  · exact node1891
  · exact node1892
  · exact node1893
  · exact node1894
  · exact node1895
  · exact node1896
  · exact node1897
  · exact node1898
  · exact node1899
  · exact node1900
  · exact node1901
  · exact node1902
  · exact node1903
  · exact node1904
  · exact node1905
  · exact node1906
  · exact node1907
  · exact node1908
  · exact node1909
  · exact node1910
  · exact node1911
  · exact node1912
  · exact node1913
  · exact node1914
  · exact node1915
  · exact node1916
  · exact node1917
  · exact node1918
  · exact node1919

end Brent.Paper2.JetCertificate
