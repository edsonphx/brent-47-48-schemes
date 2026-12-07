import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2240,2272). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2240 : checkNode (2240 : NodeIndex) = true := by
  decide +kernel

private theorem node2241 : checkNode (2241 : NodeIndex) = true := by
  decide +kernel

private theorem node2242 : checkNode (2242 : NodeIndex) = true := by
  decide +kernel

private theorem node2243 : checkNode (2243 : NodeIndex) = true := by
  decide +kernel

private theorem node2244 : checkNode (2244 : NodeIndex) = true := by
  decide +kernel

private theorem node2245 : checkNode (2245 : NodeIndex) = true := by
  decide +kernel

private theorem node2246 : checkNode (2246 : NodeIndex) = true := by
  decide +kernel

private theorem node2247 : checkNode (2247 : NodeIndex) = true := by
  decide +kernel

private theorem node2248 : checkNode (2248 : NodeIndex) = true := by
  decide +kernel

private theorem node2249 : checkNode (2249 : NodeIndex) = true := by
  decide +kernel

private theorem node2250 : checkNode (2250 : NodeIndex) = true := by
  decide +kernel

private theorem node2251 : checkNode (2251 : NodeIndex) = true := by
  decide +kernel

private theorem node2252 : checkNode (2252 : NodeIndex) = true := by
  decide +kernel

private theorem node2253 : checkNode (2253 : NodeIndex) = true := by
  decide +kernel

private theorem node2254 : checkNode (2254 : NodeIndex) = true := by
  decide +kernel

private theorem node2255 : checkNode (2255 : NodeIndex) = true := by
  decide +kernel

private theorem node2256 : checkNode (2256 : NodeIndex) = true := by
  decide +kernel

private theorem node2257 : checkNode (2257 : NodeIndex) = true := by
  decide +kernel

private theorem node2258 : checkNode (2258 : NodeIndex) = true := by
  decide +kernel

private theorem node2259 : checkNode (2259 : NodeIndex) = true := by
  decide +kernel

private theorem node2260 : checkNode (2260 : NodeIndex) = true := by
  decide +kernel

private theorem node2261 : checkNode (2261 : NodeIndex) = true := by
  decide +kernel

private theorem node2262 : checkNode (2262 : NodeIndex) = true := by
  decide +kernel

private theorem node2263 : checkNode (2263 : NodeIndex) = true := by
  decide +kernel

private theorem node2264 : checkNode (2264 : NodeIndex) = true := by
  decide +kernel

private theorem node2265 : checkNode (2265 : NodeIndex) = true := by
  decide +kernel

private theorem node2266 : checkNode (2266 : NodeIndex) = true := by
  decide +kernel

private theorem node2267 : checkNode (2267 : NodeIndex) = true := by
  decide +kernel

private theorem node2268 : checkNode (2268 : NodeIndex) = true := by
  decide +kernel

private theorem node2269 : checkNode (2269 : NodeIndex) = true := by
  decide +kernel

private theorem node2270 : checkNode (2270 : NodeIndex) = true := by
  decide +kernel

private theorem node2271 : checkNode (2271 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock070 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2240 + i.val)) = true := by
  fin_cases i
  · exact node2240
  · exact node2241
  · exact node2242
  · exact node2243
  · exact node2244
  · exact node2245
  · exact node2246
  · exact node2247
  · exact node2248
  · exact node2249
  · exact node2250
  · exact node2251
  · exact node2252
  · exact node2253
  · exact node2254
  · exact node2255
  · exact node2256
  · exact node2257
  · exact node2258
  · exact node2259
  · exact node2260
  · exact node2261
  · exact node2262
  · exact node2263
  · exact node2264
  · exact node2265
  · exact node2266
  · exact node2267
  · exact node2268
  · exact node2269
  · exact node2270
  · exact node2271

end Brent.Paper2.JetCertificate
