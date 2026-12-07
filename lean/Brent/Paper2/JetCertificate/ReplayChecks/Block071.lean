import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2272,2304). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2272 : checkNode (2272 : NodeIndex) = true := by
  decide +kernel

private theorem node2273 : checkNode (2273 : NodeIndex) = true := by
  decide +kernel

private theorem node2274 : checkNode (2274 : NodeIndex) = true := by
  decide +kernel

private theorem node2275 : checkNode (2275 : NodeIndex) = true := by
  decide +kernel

private theorem node2276 : checkNode (2276 : NodeIndex) = true := by
  decide +kernel

private theorem node2277 : checkNode (2277 : NodeIndex) = true := by
  decide +kernel

private theorem node2278 : checkNode (2278 : NodeIndex) = true := by
  decide +kernel

private theorem node2279 : checkNode (2279 : NodeIndex) = true := by
  decide +kernel

private theorem node2280 : checkNode (2280 : NodeIndex) = true := by
  decide +kernel

private theorem node2281 : checkNode (2281 : NodeIndex) = true := by
  decide +kernel

private theorem node2282 : checkNode (2282 : NodeIndex) = true := by
  decide +kernel

private theorem node2283 : checkNode (2283 : NodeIndex) = true := by
  decide +kernel

private theorem node2284 : checkNode (2284 : NodeIndex) = true := by
  decide +kernel

private theorem node2285 : checkNode (2285 : NodeIndex) = true := by
  decide +kernel

private theorem node2286 : checkNode (2286 : NodeIndex) = true := by
  decide +kernel

private theorem node2287 : checkNode (2287 : NodeIndex) = true := by
  decide +kernel

private theorem node2288 : checkNode (2288 : NodeIndex) = true := by
  decide +kernel

private theorem node2289 : checkNode (2289 : NodeIndex) = true := by
  decide +kernel

private theorem node2290 : checkNode (2290 : NodeIndex) = true := by
  decide +kernel

private theorem node2291 : checkNode (2291 : NodeIndex) = true := by
  decide +kernel

private theorem node2292 : checkNode (2292 : NodeIndex) = true := by
  decide +kernel

private theorem node2293 : checkNode (2293 : NodeIndex) = true := by
  decide +kernel

private theorem node2294 : checkNode (2294 : NodeIndex) = true := by
  decide +kernel

private theorem node2295 : checkNode (2295 : NodeIndex) = true := by
  decide +kernel

private theorem node2296 : checkNode (2296 : NodeIndex) = true := by
  decide +kernel

private theorem node2297 : checkNode (2297 : NodeIndex) = true := by
  decide +kernel

private theorem node2298 : checkNode (2298 : NodeIndex) = true := by
  decide +kernel

private theorem node2299 : checkNode (2299 : NodeIndex) = true := by
  decide +kernel

private theorem node2300 : checkNode (2300 : NodeIndex) = true := by
  decide +kernel

private theorem node2301 : checkNode (2301 : NodeIndex) = true := by
  decide +kernel

private theorem node2302 : checkNode (2302 : NodeIndex) = true := by
  decide +kernel

private theorem node2303 : checkNode (2303 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock071 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2272 + i.val)) = true := by
  fin_cases i
  · exact node2272
  · exact node2273
  · exact node2274
  · exact node2275
  · exact node2276
  · exact node2277
  · exact node2278
  · exact node2279
  · exact node2280
  · exact node2281
  · exact node2282
  · exact node2283
  · exact node2284
  · exact node2285
  · exact node2286
  · exact node2287
  · exact node2288
  · exact node2289
  · exact node2290
  · exact node2291
  · exact node2292
  · exact node2293
  · exact node2294
  · exact node2295
  · exact node2296
  · exact node2297
  · exact node2298
  · exact node2299
  · exact node2300
  · exact node2301
  · exact node2302
  · exact node2303

end Brent.Paper2.JetCertificate
