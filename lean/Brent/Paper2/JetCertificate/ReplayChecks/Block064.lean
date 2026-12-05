import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2048,2080). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2048 : checkNode (2048 : NodeIndex) = true := by
  decide +kernel

private theorem node2049 : checkNode (2049 : NodeIndex) = true := by
  decide +kernel

private theorem node2050 : checkNode (2050 : NodeIndex) = true := by
  decide +kernel

private theorem node2051 : checkNode (2051 : NodeIndex) = true := by
  decide +kernel

private theorem node2052 : checkNode (2052 : NodeIndex) = true := by
  decide +kernel

private theorem node2053 : checkNode (2053 : NodeIndex) = true := by
  decide +kernel

private theorem node2054 : checkNode (2054 : NodeIndex) = true := by
  decide +kernel

private theorem node2055 : checkNode (2055 : NodeIndex) = true := by
  decide +kernel

private theorem node2056 : checkNode (2056 : NodeIndex) = true := by
  decide +kernel

private theorem node2057 : checkNode (2057 : NodeIndex) = true := by
  decide +kernel

private theorem node2058 : checkNode (2058 : NodeIndex) = true := by
  decide +kernel

private theorem node2059 : checkNode (2059 : NodeIndex) = true := by
  decide +kernel

private theorem node2060 : checkNode (2060 : NodeIndex) = true := by
  decide +kernel

private theorem node2061 : checkNode (2061 : NodeIndex) = true := by
  decide +kernel

private theorem node2062 : checkNode (2062 : NodeIndex) = true := by
  decide +kernel

private theorem node2063 : checkNode (2063 : NodeIndex) = true := by
  decide +kernel

private theorem node2064 : checkNode (2064 : NodeIndex) = true := by
  decide +kernel

private theorem node2065 : checkNode (2065 : NodeIndex) = true := by
  decide +kernel

private theorem node2066 : checkNode (2066 : NodeIndex) = true := by
  decide +kernel

private theorem node2067 : checkNode (2067 : NodeIndex) = true := by
  decide +kernel

private theorem node2068 : checkNode (2068 : NodeIndex) = true := by
  decide +kernel

private theorem node2069 : checkNode (2069 : NodeIndex) = true := by
  decide +kernel

private theorem node2070 : checkNode (2070 : NodeIndex) = true := by
  decide +kernel

private theorem node2071 : checkNode (2071 : NodeIndex) = true := by
  decide +kernel

private theorem node2072 : checkNode (2072 : NodeIndex) = true := by
  decide +kernel

private theorem node2073 : checkNode (2073 : NodeIndex) = true := by
  decide +kernel

private theorem node2074 : checkNode (2074 : NodeIndex) = true := by
  decide +kernel

private theorem node2075 : checkNode (2075 : NodeIndex) = true := by
  decide +kernel

private theorem node2076 : checkNode (2076 : NodeIndex) = true := by
  decide +kernel

private theorem node2077 : checkNode (2077 : NodeIndex) = true := by
  decide +kernel

private theorem node2078 : checkNode (2078 : NodeIndex) = true := by
  decide +kernel

private theorem node2079 : checkNode (2079 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock064 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2048 + i.val)) = true := by
  fin_cases i
  · exact node2048
  · exact node2049
  · exact node2050
  · exact node2051
  · exact node2052
  · exact node2053
  · exact node2054
  · exact node2055
  · exact node2056
  · exact node2057
  · exact node2058
  · exact node2059
  · exact node2060
  · exact node2061
  · exact node2062
  · exact node2063
  · exact node2064
  · exact node2065
  · exact node2066
  · exact node2067
  · exact node2068
  · exact node2069
  · exact node2070
  · exact node2071
  · exact node2072
  · exact node2073
  · exact node2074
  · exact node2075
  · exact node2076
  · exact node2077
  · exact node2078
  · exact node2079

end Brent.Paper2.JetCertificate
