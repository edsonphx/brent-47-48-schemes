import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2112,2144). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2112 : checkNode (2112 : NodeIndex) = true := by
  decide +kernel

private theorem node2113 : checkNode (2113 : NodeIndex) = true := by
  decide +kernel

private theorem node2114 : checkNode (2114 : NodeIndex) = true := by
  decide +kernel

private theorem node2115 : checkNode (2115 : NodeIndex) = true := by
  decide +kernel

private theorem node2116 : checkNode (2116 : NodeIndex) = true := by
  decide +kernel

private theorem node2117 : checkNode (2117 : NodeIndex) = true := by
  decide +kernel

private theorem node2118 : checkNode (2118 : NodeIndex) = true := by
  decide +kernel

private theorem node2119 : checkNode (2119 : NodeIndex) = true := by
  decide +kernel

private theorem node2120 : checkNode (2120 : NodeIndex) = true := by
  decide +kernel

private theorem node2121 : checkNode (2121 : NodeIndex) = true := by
  decide +kernel

private theorem node2122 : checkNode (2122 : NodeIndex) = true := by
  decide +kernel

private theorem node2123 : checkNode (2123 : NodeIndex) = true := by
  decide +kernel

private theorem node2124 : checkNode (2124 : NodeIndex) = true := by
  decide +kernel

private theorem node2125 : checkNode (2125 : NodeIndex) = true := by
  decide +kernel

private theorem node2126 : checkNode (2126 : NodeIndex) = true := by
  decide +kernel

private theorem node2127 : checkNode (2127 : NodeIndex) = true := by
  decide +kernel

private theorem node2128 : checkNode (2128 : NodeIndex) = true := by
  decide +kernel

private theorem node2129 : checkNode (2129 : NodeIndex) = true := by
  decide +kernel

private theorem node2130 : checkNode (2130 : NodeIndex) = true := by
  decide +kernel

private theorem node2131 : checkNode (2131 : NodeIndex) = true := by
  decide +kernel

private theorem node2132 : checkNode (2132 : NodeIndex) = true := by
  decide +kernel

private theorem node2133 : checkNode (2133 : NodeIndex) = true := by
  decide +kernel

private theorem node2134 : checkNode (2134 : NodeIndex) = true := by
  decide +kernel

private theorem node2135 : checkNode (2135 : NodeIndex) = true := by
  decide +kernel

private theorem node2136 : checkNode (2136 : NodeIndex) = true := by
  decide +kernel

private theorem node2137 : checkNode (2137 : NodeIndex) = true := by
  decide +kernel

private theorem node2138 : checkNode (2138 : NodeIndex) = true := by
  decide +kernel

private theorem node2139 : checkNode (2139 : NodeIndex) = true := by
  decide +kernel

private theorem node2140 : checkNode (2140 : NodeIndex) = true := by
  decide +kernel

private theorem node2141 : checkNode (2141 : NodeIndex) = true := by
  decide +kernel

private theorem node2142 : checkNode (2142 : NodeIndex) = true := by
  decide +kernel

private theorem node2143 : checkNode (2143 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock066 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2112 + i.val)) = true := by
  fin_cases i
  · exact node2112
  · exact node2113
  · exact node2114
  · exact node2115
  · exact node2116
  · exact node2117
  · exact node2118
  · exact node2119
  · exact node2120
  · exact node2121
  · exact node2122
  · exact node2123
  · exact node2124
  · exact node2125
  · exact node2126
  · exact node2127
  · exact node2128
  · exact node2129
  · exact node2130
  · exact node2131
  · exact node2132
  · exact node2133
  · exact node2134
  · exact node2135
  · exact node2136
  · exact node2137
  · exact node2138
  · exact node2139
  · exact node2140
  · exact node2141
  · exact node2142
  · exact node2143

end Brent.Paper2.JetCertificate
