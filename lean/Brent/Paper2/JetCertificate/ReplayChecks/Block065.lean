import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2080,2112). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2080 : checkNode (2080 : NodeIndex) = true := by
  decide +kernel

private theorem node2081 : checkNode (2081 : NodeIndex) = true := by
  decide +kernel

private theorem node2082 : checkNode (2082 : NodeIndex) = true := by
  decide +kernel

private theorem node2083 : checkNode (2083 : NodeIndex) = true := by
  decide +kernel

private theorem node2084 : checkNode (2084 : NodeIndex) = true := by
  decide +kernel

private theorem node2085 : checkNode (2085 : NodeIndex) = true := by
  decide +kernel

private theorem node2086 : checkNode (2086 : NodeIndex) = true := by
  decide +kernel

private theorem node2087 : checkNode (2087 : NodeIndex) = true := by
  decide +kernel

private theorem node2088 : checkNode (2088 : NodeIndex) = true := by
  decide +kernel

private theorem node2089 : checkNode (2089 : NodeIndex) = true := by
  decide +kernel

private theorem node2090 : checkNode (2090 : NodeIndex) = true := by
  decide +kernel

private theorem node2091 : checkNode (2091 : NodeIndex) = true := by
  decide +kernel

private theorem node2092 : checkNode (2092 : NodeIndex) = true := by
  decide +kernel

private theorem node2093 : checkNode (2093 : NodeIndex) = true := by
  decide +kernel

private theorem node2094 : checkNode (2094 : NodeIndex) = true := by
  decide +kernel

private theorem node2095 : checkNode (2095 : NodeIndex) = true := by
  decide +kernel

private theorem node2096 : checkNode (2096 : NodeIndex) = true := by
  decide +kernel

private theorem node2097 : checkNode (2097 : NodeIndex) = true := by
  decide +kernel

private theorem node2098 : checkNode (2098 : NodeIndex) = true := by
  decide +kernel

private theorem node2099 : checkNode (2099 : NodeIndex) = true := by
  decide +kernel

private theorem node2100 : checkNode (2100 : NodeIndex) = true := by
  decide +kernel

private theorem node2101 : checkNode (2101 : NodeIndex) = true := by
  decide +kernel

private theorem node2102 : checkNode (2102 : NodeIndex) = true := by
  decide +kernel

private theorem node2103 : checkNode (2103 : NodeIndex) = true := by
  decide +kernel

private theorem node2104 : checkNode (2104 : NodeIndex) = true := by
  decide +kernel

private theorem node2105 : checkNode (2105 : NodeIndex) = true := by
  decide +kernel

private theorem node2106 : checkNode (2106 : NodeIndex) = true := by
  decide +kernel

private theorem node2107 : checkNode (2107 : NodeIndex) = true := by
  decide +kernel

private theorem node2108 : checkNode (2108 : NodeIndex) = true := by
  decide +kernel

private theorem node2109 : checkNode (2109 : NodeIndex) = true := by
  decide +kernel

private theorem node2110 : checkNode (2110 : NodeIndex) = true := by
  decide +kernel

private theorem node2111 : checkNode (2111 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock065 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2080 + i.val)) = true := by
  fin_cases i
  · exact node2080
  · exact node2081
  · exact node2082
  · exact node2083
  · exact node2084
  · exact node2085
  · exact node2086
  · exact node2087
  · exact node2088
  · exact node2089
  · exact node2090
  · exact node2091
  · exact node2092
  · exact node2093
  · exact node2094
  · exact node2095
  · exact node2096
  · exact node2097
  · exact node2098
  · exact node2099
  · exact node2100
  · exact node2101
  · exact node2102
  · exact node2103
  · exact node2104
  · exact node2105
  · exact node2106
  · exact node2107
  · exact node2108
  · exact node2109
  · exact node2110
  · exact node2111

end Brent.Paper2.JetCertificate
