import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2144,2176). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2144 : checkNode (2144 : NodeIndex) = true := by
  decide +kernel

private theorem node2145 : checkNode (2145 : NodeIndex) = true := by
  decide +kernel

private theorem node2146 : checkNode (2146 : NodeIndex) = true := by
  decide +kernel

private theorem node2147 : checkNode (2147 : NodeIndex) = true := by
  decide +kernel

private theorem node2148 : checkNode (2148 : NodeIndex) = true := by
  decide +kernel

private theorem node2149 : checkNode (2149 : NodeIndex) = true := by
  decide +kernel

private theorem node2150 : checkNode (2150 : NodeIndex) = true := by
  decide +kernel

private theorem node2151 : checkNode (2151 : NodeIndex) = true := by
  decide +kernel

private theorem node2152 : checkNode (2152 : NodeIndex) = true := by
  decide +kernel

private theorem node2153 : checkNode (2153 : NodeIndex) = true := by
  decide +kernel

private theorem node2154 : checkNode (2154 : NodeIndex) = true := by
  decide +kernel

private theorem node2155 : checkNode (2155 : NodeIndex) = true := by
  decide +kernel

private theorem node2156 : checkNode (2156 : NodeIndex) = true := by
  decide +kernel

private theorem node2157 : checkNode (2157 : NodeIndex) = true := by
  decide +kernel

private theorem node2158 : checkNode (2158 : NodeIndex) = true := by
  decide +kernel

private theorem node2159 : checkNode (2159 : NodeIndex) = true := by
  decide +kernel

private theorem node2160 : checkNode (2160 : NodeIndex) = true := by
  decide +kernel

private theorem node2161 : checkNode (2161 : NodeIndex) = true := by
  decide +kernel

private theorem node2162 : checkNode (2162 : NodeIndex) = true := by
  decide +kernel

private theorem node2163 : checkNode (2163 : NodeIndex) = true := by
  decide +kernel

private theorem node2164 : checkNode (2164 : NodeIndex) = true := by
  decide +kernel

private theorem node2165 : checkNode (2165 : NodeIndex) = true := by
  decide +kernel

private theorem node2166 : checkNode (2166 : NodeIndex) = true := by
  decide +kernel

private theorem node2167 : checkNode (2167 : NodeIndex) = true := by
  decide +kernel

private theorem node2168 : checkNode (2168 : NodeIndex) = true := by
  decide +kernel

private theorem node2169 : checkNode (2169 : NodeIndex) = true := by
  decide +kernel

private theorem node2170 : checkNode (2170 : NodeIndex) = true := by
  decide +kernel

private theorem node2171 : checkNode (2171 : NodeIndex) = true := by
  decide +kernel

private theorem node2172 : checkNode (2172 : NodeIndex) = true := by
  decide +kernel

private theorem node2173 : checkNode (2173 : NodeIndex) = true := by
  decide +kernel

private theorem node2174 : checkNode (2174 : NodeIndex) = true := by
  decide +kernel

private theorem node2175 : checkNode (2175 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock067 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2144 + i.val)) = true := by
  fin_cases i
  · exact node2144
  · exact node2145
  · exact node2146
  · exact node2147
  · exact node2148
  · exact node2149
  · exact node2150
  · exact node2151
  · exact node2152
  · exact node2153
  · exact node2154
  · exact node2155
  · exact node2156
  · exact node2157
  · exact node2158
  · exact node2159
  · exact node2160
  · exact node2161
  · exact node2162
  · exact node2163
  · exact node2164
  · exact node2165
  · exact node2166
  · exact node2167
  · exact node2168
  · exact node2169
  · exact node2170
  · exact node2171
  · exact node2172
  · exact node2173
  · exact node2174
  · exact node2175

end Brent.Paper2.JetCertificate
