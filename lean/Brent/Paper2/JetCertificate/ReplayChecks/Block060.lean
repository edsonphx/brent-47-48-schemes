import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1920,1952). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1920 : checkNode (1920 : NodeIndex) = true := by
  decide +kernel

private theorem node1921 : checkNode (1921 : NodeIndex) = true := by
  decide +kernel

private theorem node1922 : checkNode (1922 : NodeIndex) = true := by
  decide +kernel

private theorem node1923 : checkNode (1923 : NodeIndex) = true := by
  decide +kernel

private theorem node1924 : checkNode (1924 : NodeIndex) = true := by
  decide +kernel

private theorem node1925 : checkNode (1925 : NodeIndex) = true := by
  decide +kernel

private theorem node1926 : checkNode (1926 : NodeIndex) = true := by
  decide +kernel

private theorem node1927 : checkNode (1927 : NodeIndex) = true := by
  decide +kernel

private theorem node1928 : checkNode (1928 : NodeIndex) = true := by
  decide +kernel

private theorem node1929 : checkNode (1929 : NodeIndex) = true := by
  decide +kernel

private theorem node1930 : checkNode (1930 : NodeIndex) = true := by
  decide +kernel

private theorem node1931 : checkNode (1931 : NodeIndex) = true := by
  decide +kernel

private theorem node1932 : checkNode (1932 : NodeIndex) = true := by
  decide +kernel

private theorem node1933 : checkNode (1933 : NodeIndex) = true := by
  decide +kernel

private theorem node1934 : checkNode (1934 : NodeIndex) = true := by
  decide +kernel

private theorem node1935 : checkNode (1935 : NodeIndex) = true := by
  decide +kernel

private theorem node1936 : checkNode (1936 : NodeIndex) = true := by
  decide +kernel

private theorem node1937 : checkNode (1937 : NodeIndex) = true := by
  decide +kernel

private theorem node1938 : checkNode (1938 : NodeIndex) = true := by
  decide +kernel

private theorem node1939 : checkNode (1939 : NodeIndex) = true := by
  decide +kernel

private theorem node1940 : checkNode (1940 : NodeIndex) = true := by
  decide +kernel

private theorem node1941 : checkNode (1941 : NodeIndex) = true := by
  decide +kernel

private theorem node1942 : checkNode (1942 : NodeIndex) = true := by
  decide +kernel

private theorem node1943 : checkNode (1943 : NodeIndex) = true := by
  decide +kernel

private theorem node1944 : checkNode (1944 : NodeIndex) = true := by
  decide +kernel

private theorem node1945 : checkNode (1945 : NodeIndex) = true := by
  decide +kernel

private theorem node1946 : checkNode (1946 : NodeIndex) = true := by
  decide +kernel

private theorem node1947 : checkNode (1947 : NodeIndex) = true := by
  decide +kernel

private theorem node1948 : checkNode (1948 : NodeIndex) = true := by
  decide +kernel

private theorem node1949 : checkNode (1949 : NodeIndex) = true := by
  decide +kernel

private theorem node1950 : checkNode (1950 : NodeIndex) = true := by
  decide +kernel

private theorem node1951 : checkNode (1951 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock060 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1920 + i.val)) = true := by
  fin_cases i
  · exact node1920
  · exact node1921
  · exact node1922
  · exact node1923
  · exact node1924
  · exact node1925
  · exact node1926
  · exact node1927
  · exact node1928
  · exact node1929
  · exact node1930
  · exact node1931
  · exact node1932
  · exact node1933
  · exact node1934
  · exact node1935
  · exact node1936
  · exact node1937
  · exact node1938
  · exact node1939
  · exact node1940
  · exact node1941
  · exact node1942
  · exact node1943
  · exact node1944
  · exact node1945
  · exact node1946
  · exact node1947
  · exact node1948
  · exact node1949
  · exact node1950
  · exact node1951

end Brent.Paper2.JetCertificate
