import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2368,2400). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2368 : checkNode (2368 : NodeIndex) = true := by
  decide +kernel

private theorem node2369 : checkNode (2369 : NodeIndex) = true := by
  decide +kernel

private theorem node2370 : checkNode (2370 : NodeIndex) = true := by
  decide +kernel

private theorem node2371 : checkNode (2371 : NodeIndex) = true := by
  decide +kernel

private theorem node2372 : checkNode (2372 : NodeIndex) = true := by
  decide +kernel

private theorem node2373 : checkNode (2373 : NodeIndex) = true := by
  decide +kernel

private theorem node2374 : checkNode (2374 : NodeIndex) = true := by
  decide +kernel

private theorem node2375 : checkNode (2375 : NodeIndex) = true := by
  decide +kernel

private theorem node2376 : checkNode (2376 : NodeIndex) = true := by
  decide +kernel

private theorem node2377 : checkNode (2377 : NodeIndex) = true := by
  decide +kernel

private theorem node2378 : checkNode (2378 : NodeIndex) = true := by
  decide +kernel

private theorem node2379 : checkNode (2379 : NodeIndex) = true := by
  decide +kernel

private theorem node2380 : checkNode (2380 : NodeIndex) = true := by
  decide +kernel

private theorem node2381 : checkNode (2381 : NodeIndex) = true := by
  decide +kernel

private theorem node2382 : checkNode (2382 : NodeIndex) = true := by
  decide +kernel

private theorem node2383 : checkNode (2383 : NodeIndex) = true := by
  decide +kernel

private theorem node2384 : checkNode (2384 : NodeIndex) = true := by
  decide +kernel

private theorem node2385 : checkNode (2385 : NodeIndex) = true := by
  decide +kernel

private theorem node2386 : checkNode (2386 : NodeIndex) = true := by
  decide +kernel

private theorem node2387 : checkNode (2387 : NodeIndex) = true := by
  decide +kernel

private theorem node2388 : checkNode (2388 : NodeIndex) = true := by
  decide +kernel

private theorem node2389 : checkNode (2389 : NodeIndex) = true := by
  decide +kernel

private theorem node2390 : checkNode (2390 : NodeIndex) = true := by
  decide +kernel

private theorem node2391 : checkNode (2391 : NodeIndex) = true := by
  decide +kernel

private theorem node2392 : checkNode (2392 : NodeIndex) = true := by
  decide +kernel

private theorem node2393 : checkNode (2393 : NodeIndex) = true := by
  decide +kernel

private theorem node2394 : checkNode (2394 : NodeIndex) = true := by
  decide +kernel

private theorem node2395 : checkNode (2395 : NodeIndex) = true := by
  decide +kernel

private theorem node2396 : checkNode (2396 : NodeIndex) = true := by
  decide +kernel

private theorem node2397 : checkNode (2397 : NodeIndex) = true := by
  decide +kernel

private theorem node2398 : checkNode (2398 : NodeIndex) = true := by
  decide +kernel

private theorem node2399 : checkNode (2399 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock074 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2368 + i.val)) = true := by
  fin_cases i
  · exact node2368
  · exact node2369
  · exact node2370
  · exact node2371
  · exact node2372
  · exact node2373
  · exact node2374
  · exact node2375
  · exact node2376
  · exact node2377
  · exact node2378
  · exact node2379
  · exact node2380
  · exact node2381
  · exact node2382
  · exact node2383
  · exact node2384
  · exact node2385
  · exact node2386
  · exact node2387
  · exact node2388
  · exact node2389
  · exact node2390
  · exact node2391
  · exact node2392
  · exact node2393
  · exact node2394
  · exact node2395
  · exact node2396
  · exact node2397
  · exact node2398
  · exact node2399

end Brent.Paper2.JetCertificate
