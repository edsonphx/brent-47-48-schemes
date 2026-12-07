import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2304,2336). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2304 : checkNode (2304 : NodeIndex) = true := by
  decide +kernel

private theorem node2305 : checkNode (2305 : NodeIndex) = true := by
  decide +kernel

private theorem node2306 : checkNode (2306 : NodeIndex) = true := by
  decide +kernel

private theorem node2307 : checkNode (2307 : NodeIndex) = true := by
  decide +kernel

private theorem node2308 : checkNode (2308 : NodeIndex) = true := by
  decide +kernel

private theorem node2309 : checkNode (2309 : NodeIndex) = true := by
  decide +kernel

private theorem node2310 : checkNode (2310 : NodeIndex) = true := by
  decide +kernel

private theorem node2311 : checkNode (2311 : NodeIndex) = true := by
  decide +kernel

private theorem node2312 : checkNode (2312 : NodeIndex) = true := by
  decide +kernel

private theorem node2313 : checkNode (2313 : NodeIndex) = true := by
  decide +kernel

private theorem node2314 : checkNode (2314 : NodeIndex) = true := by
  decide +kernel

private theorem node2315 : checkNode (2315 : NodeIndex) = true := by
  decide +kernel

private theorem node2316 : checkNode (2316 : NodeIndex) = true := by
  decide +kernel

private theorem node2317 : checkNode (2317 : NodeIndex) = true := by
  decide +kernel

private theorem node2318 : checkNode (2318 : NodeIndex) = true := by
  decide +kernel

private theorem node2319 : checkNode (2319 : NodeIndex) = true := by
  decide +kernel

private theorem node2320 : checkNode (2320 : NodeIndex) = true := by
  decide +kernel

private theorem node2321 : checkNode (2321 : NodeIndex) = true := by
  decide +kernel

private theorem node2322 : checkNode (2322 : NodeIndex) = true := by
  decide +kernel

private theorem node2323 : checkNode (2323 : NodeIndex) = true := by
  decide +kernel

private theorem node2324 : checkNode (2324 : NodeIndex) = true := by
  decide +kernel

private theorem node2325 : checkNode (2325 : NodeIndex) = true := by
  decide +kernel

private theorem node2326 : checkNode (2326 : NodeIndex) = true := by
  decide +kernel

private theorem node2327 : checkNode (2327 : NodeIndex) = true := by
  decide +kernel

private theorem node2328 : checkNode (2328 : NodeIndex) = true := by
  decide +kernel

private theorem node2329 : checkNode (2329 : NodeIndex) = true := by
  decide +kernel

private theorem node2330 : checkNode (2330 : NodeIndex) = true := by
  decide +kernel

private theorem node2331 : checkNode (2331 : NodeIndex) = true := by
  decide +kernel

private theorem node2332 : checkNode (2332 : NodeIndex) = true := by
  decide +kernel

private theorem node2333 : checkNode (2333 : NodeIndex) = true := by
  decide +kernel

private theorem node2334 : checkNode (2334 : NodeIndex) = true := by
  decide +kernel

private theorem node2335 : checkNode (2335 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock072 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2304 + i.val)) = true := by
  fin_cases i
  · exact node2304
  · exact node2305
  · exact node2306
  · exact node2307
  · exact node2308
  · exact node2309
  · exact node2310
  · exact node2311
  · exact node2312
  · exact node2313
  · exact node2314
  · exact node2315
  · exact node2316
  · exact node2317
  · exact node2318
  · exact node2319
  · exact node2320
  · exact node2321
  · exact node2322
  · exact node2323
  · exact node2324
  · exact node2325
  · exact node2326
  · exact node2327
  · exact node2328
  · exact node2329
  · exact node2330
  · exact node2331
  · exact node2332
  · exact node2333
  · exact node2334
  · exact node2335

end Brent.Paper2.JetCertificate
