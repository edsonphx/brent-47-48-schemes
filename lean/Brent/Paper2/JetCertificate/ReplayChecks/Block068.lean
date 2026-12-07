import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2176,2208). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2176 : checkNode (2176 : NodeIndex) = true := by
  decide +kernel

private theorem node2177 : checkNode (2177 : NodeIndex) = true := by
  decide +kernel

private theorem node2178 : checkNode (2178 : NodeIndex) = true := by
  decide +kernel

private theorem node2179 : checkNode (2179 : NodeIndex) = true := by
  decide +kernel

private theorem node2180 : checkNode (2180 : NodeIndex) = true := by
  decide +kernel

private theorem node2181 : checkNode (2181 : NodeIndex) = true := by
  decide +kernel

private theorem node2182 : checkNode (2182 : NodeIndex) = true := by
  decide +kernel

private theorem node2183 : checkNode (2183 : NodeIndex) = true := by
  decide +kernel

private theorem node2184 : checkNode (2184 : NodeIndex) = true := by
  decide +kernel

private theorem node2185 : checkNode (2185 : NodeIndex) = true := by
  decide +kernel

private theorem node2186 : checkNode (2186 : NodeIndex) = true := by
  decide +kernel

private theorem node2187 : checkNode (2187 : NodeIndex) = true := by
  decide +kernel

private theorem node2188 : checkNode (2188 : NodeIndex) = true := by
  decide +kernel

private theorem node2189 : checkNode (2189 : NodeIndex) = true := by
  decide +kernel

private theorem node2190 : checkNode (2190 : NodeIndex) = true := by
  decide +kernel

private theorem node2191 : checkNode (2191 : NodeIndex) = true := by
  decide +kernel

private theorem node2192 : checkNode (2192 : NodeIndex) = true := by
  decide +kernel

private theorem node2193 : checkNode (2193 : NodeIndex) = true := by
  decide +kernel

private theorem node2194 : checkNode (2194 : NodeIndex) = true := by
  decide +kernel

private theorem node2195 : checkNode (2195 : NodeIndex) = true := by
  decide +kernel

private theorem node2196 : checkNode (2196 : NodeIndex) = true := by
  decide +kernel

private theorem node2197 : checkNode (2197 : NodeIndex) = true := by
  decide +kernel

private theorem node2198 : checkNode (2198 : NodeIndex) = true := by
  decide +kernel

private theorem node2199 : checkNode (2199 : NodeIndex) = true := by
  decide +kernel

private theorem node2200 : checkNode (2200 : NodeIndex) = true := by
  decide +kernel

private theorem node2201 : checkNode (2201 : NodeIndex) = true := by
  decide +kernel

private theorem node2202 : checkNode (2202 : NodeIndex) = true := by
  decide +kernel

private theorem node2203 : checkNode (2203 : NodeIndex) = true := by
  decide +kernel

private theorem node2204 : checkNode (2204 : NodeIndex) = true := by
  decide +kernel

private theorem node2205 : checkNode (2205 : NodeIndex) = true := by
  decide +kernel

private theorem node2206 : checkNode (2206 : NodeIndex) = true := by
  decide +kernel

private theorem node2207 : checkNode (2207 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock068 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2176 + i.val)) = true := by
  fin_cases i
  · exact node2176
  · exact node2177
  · exact node2178
  · exact node2179
  · exact node2180
  · exact node2181
  · exact node2182
  · exact node2183
  · exact node2184
  · exact node2185
  · exact node2186
  · exact node2187
  · exact node2188
  · exact node2189
  · exact node2190
  · exact node2191
  · exact node2192
  · exact node2193
  · exact node2194
  · exact node2195
  · exact node2196
  · exact node2197
  · exact node2198
  · exact node2199
  · exact node2200
  · exact node2201
  · exact node2202
  · exact node2203
  · exact node2204
  · exact node2205
  · exact node2206
  · exact node2207

end Brent.Paper2.JetCertificate
