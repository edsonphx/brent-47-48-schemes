import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1952,1984). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1952 : checkNode (1952 : NodeIndex) = true := by
  decide +kernel

private theorem node1953 : checkNode (1953 : NodeIndex) = true := by
  decide +kernel

private theorem node1954 : checkNode (1954 : NodeIndex) = true := by
  decide +kernel

private theorem node1955 : checkNode (1955 : NodeIndex) = true := by
  decide +kernel

private theorem node1956 : checkNode (1956 : NodeIndex) = true := by
  decide +kernel

private theorem node1957 : checkNode (1957 : NodeIndex) = true := by
  decide +kernel

private theorem node1958 : checkNode (1958 : NodeIndex) = true := by
  decide +kernel

private theorem node1959 : checkNode (1959 : NodeIndex) = true := by
  decide +kernel

private theorem node1960 : checkNode (1960 : NodeIndex) = true := by
  decide +kernel

private theorem node1961 : checkNode (1961 : NodeIndex) = true := by
  decide +kernel

private theorem node1962 : checkNode (1962 : NodeIndex) = true := by
  decide +kernel

private theorem node1963 : checkNode (1963 : NodeIndex) = true := by
  decide +kernel

private theorem node1964 : checkNode (1964 : NodeIndex) = true := by
  decide +kernel

private theorem node1965 : checkNode (1965 : NodeIndex) = true := by
  decide +kernel

private theorem node1966 : checkNode (1966 : NodeIndex) = true := by
  decide +kernel

private theorem node1967 : checkNode (1967 : NodeIndex) = true := by
  decide +kernel

private theorem node1968 : checkNode (1968 : NodeIndex) = true := by
  decide +kernel

private theorem node1969 : checkNode (1969 : NodeIndex) = true := by
  decide +kernel

private theorem node1970 : checkNode (1970 : NodeIndex) = true := by
  decide +kernel

private theorem node1971 : checkNode (1971 : NodeIndex) = true := by
  decide +kernel

private theorem node1972 : checkNode (1972 : NodeIndex) = true := by
  decide +kernel

private theorem node1973 : checkNode (1973 : NodeIndex) = true := by
  decide +kernel

private theorem node1974 : checkNode (1974 : NodeIndex) = true := by
  decide +kernel

private theorem node1975 : checkNode (1975 : NodeIndex) = true := by
  decide +kernel

private theorem node1976 : checkNode (1976 : NodeIndex) = true := by
  decide +kernel

private theorem node1977 : checkNode (1977 : NodeIndex) = true := by
  decide +kernel

private theorem node1978 : checkNode (1978 : NodeIndex) = true := by
  decide +kernel

private theorem node1979 : checkNode (1979 : NodeIndex) = true := by
  decide +kernel

private theorem node1980 : checkNode (1980 : NodeIndex) = true := by
  decide +kernel

private theorem node1981 : checkNode (1981 : NodeIndex) = true := by
  decide +kernel

private theorem node1982 : checkNode (1982 : NodeIndex) = true := by
  decide +kernel

private theorem node1983 : checkNode (1983 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock061 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1952 + i.val)) = true := by
  fin_cases i
  · exact node1952
  · exact node1953
  · exact node1954
  · exact node1955
  · exact node1956
  · exact node1957
  · exact node1958
  · exact node1959
  · exact node1960
  · exact node1961
  · exact node1962
  · exact node1963
  · exact node1964
  · exact node1965
  · exact node1966
  · exact node1967
  · exact node1968
  · exact node1969
  · exact node1970
  · exact node1971
  · exact node1972
  · exact node1973
  · exact node1974
  · exact node1975
  · exact node1976
  · exact node1977
  · exact node1978
  · exact node1979
  · exact node1980
  · exact node1981
  · exact node1982
  · exact node1983

end Brent.Paper2.JetCertificate
