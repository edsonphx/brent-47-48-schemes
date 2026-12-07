import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2208,2240). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2208 : checkNode (2208 : NodeIndex) = true := by
  decide +kernel

private theorem node2209 : checkNode (2209 : NodeIndex) = true := by
  decide +kernel

private theorem node2210 : checkNode (2210 : NodeIndex) = true := by
  decide +kernel

private theorem node2211 : checkNode (2211 : NodeIndex) = true := by
  decide +kernel

private theorem node2212 : checkNode (2212 : NodeIndex) = true := by
  decide +kernel

private theorem node2213 : checkNode (2213 : NodeIndex) = true := by
  decide +kernel

private theorem node2214 : checkNode (2214 : NodeIndex) = true := by
  decide +kernel

private theorem node2215 : checkNode (2215 : NodeIndex) = true := by
  decide +kernel

private theorem node2216 : checkNode (2216 : NodeIndex) = true := by
  decide +kernel

private theorem node2217 : checkNode (2217 : NodeIndex) = true := by
  decide +kernel

private theorem node2218 : checkNode (2218 : NodeIndex) = true := by
  decide +kernel

private theorem node2219 : checkNode (2219 : NodeIndex) = true := by
  decide +kernel

private theorem node2220 : checkNode (2220 : NodeIndex) = true := by
  decide +kernel

private theorem node2221 : checkNode (2221 : NodeIndex) = true := by
  decide +kernel

private theorem node2222 : checkNode (2222 : NodeIndex) = true := by
  decide +kernel

private theorem node2223 : checkNode (2223 : NodeIndex) = true := by
  decide +kernel

private theorem node2224 : checkNode (2224 : NodeIndex) = true := by
  decide +kernel

private theorem node2225 : checkNode (2225 : NodeIndex) = true := by
  decide +kernel

private theorem node2226 : checkNode (2226 : NodeIndex) = true := by
  decide +kernel

private theorem node2227 : checkNode (2227 : NodeIndex) = true := by
  decide +kernel

private theorem node2228 : checkNode (2228 : NodeIndex) = true := by
  decide +kernel

private theorem node2229 : checkNode (2229 : NodeIndex) = true := by
  decide +kernel

private theorem node2230 : checkNode (2230 : NodeIndex) = true := by
  decide +kernel

private theorem node2231 : checkNode (2231 : NodeIndex) = true := by
  decide +kernel

private theorem node2232 : checkNode (2232 : NodeIndex) = true := by
  decide +kernel

private theorem node2233 : checkNode (2233 : NodeIndex) = true := by
  decide +kernel

private theorem node2234 : checkNode (2234 : NodeIndex) = true := by
  decide +kernel

private theorem node2235 : checkNode (2235 : NodeIndex) = true := by
  decide +kernel

private theorem node2236 : checkNode (2236 : NodeIndex) = true := by
  decide +kernel

private theorem node2237 : checkNode (2237 : NodeIndex) = true := by
  decide +kernel

private theorem node2238 : checkNode (2238 : NodeIndex) = true := by
  decide +kernel

private theorem node2239 : checkNode (2239 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock069 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2208 + i.val)) = true := by
  fin_cases i
  · exact node2208
  · exact node2209
  · exact node2210
  · exact node2211
  · exact node2212
  · exact node2213
  · exact node2214
  · exact node2215
  · exact node2216
  · exact node2217
  · exact node2218
  · exact node2219
  · exact node2220
  · exact node2221
  · exact node2222
  · exact node2223
  · exact node2224
  · exact node2225
  · exact node2226
  · exact node2227
  · exact node2228
  · exact node2229
  · exact node2230
  · exact node2231
  · exact node2232
  · exact node2233
  · exact node2234
  · exact node2235
  · exact node2236
  · exact node2237
  · exact node2238
  · exact node2239

end Brent.Paper2.JetCertificate
