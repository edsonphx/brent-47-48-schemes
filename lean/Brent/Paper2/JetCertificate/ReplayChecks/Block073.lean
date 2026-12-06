import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2336,2368). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2336 : checkNode (2336 : NodeIndex) = true := by
  decide +kernel

private theorem node2337 : checkNode (2337 : NodeIndex) = true := by
  decide +kernel

private theorem node2338 : checkNode (2338 : NodeIndex) = true := by
  decide +kernel

private theorem node2339 : checkNode (2339 : NodeIndex) = true := by
  decide +kernel

private theorem node2340 : checkNode (2340 : NodeIndex) = true := by
  decide +kernel

private theorem node2341 : checkNode (2341 : NodeIndex) = true := by
  decide +kernel

private theorem node2342 : checkNode (2342 : NodeIndex) = true := by
  decide +kernel

private theorem node2343 : checkNode (2343 : NodeIndex) = true := by
  decide +kernel

private theorem node2344 : checkNode (2344 : NodeIndex) = true := by
  decide +kernel

private theorem node2345 : checkNode (2345 : NodeIndex) = true := by
  decide +kernel

private theorem node2346 : checkNode (2346 : NodeIndex) = true := by
  decide +kernel

private theorem node2347 : checkNode (2347 : NodeIndex) = true := by
  decide +kernel

private theorem node2348 : checkNode (2348 : NodeIndex) = true := by
  decide +kernel

private theorem node2349 : checkNode (2349 : NodeIndex) = true := by
  decide +kernel

private theorem node2350 : checkNode (2350 : NodeIndex) = true := by
  decide +kernel

private theorem node2351 : checkNode (2351 : NodeIndex) = true := by
  decide +kernel

private theorem node2352 : checkNode (2352 : NodeIndex) = true := by
  decide +kernel

private theorem node2353 : checkNode (2353 : NodeIndex) = true := by
  decide +kernel

private theorem node2354 : checkNode (2354 : NodeIndex) = true := by
  decide +kernel

private theorem node2355 : checkNode (2355 : NodeIndex) = true := by
  decide +kernel

private theorem node2356 : checkNode (2356 : NodeIndex) = true := by
  decide +kernel

private theorem node2357 : checkNode (2357 : NodeIndex) = true := by
  decide +kernel

private theorem node2358 : checkNode (2358 : NodeIndex) = true := by
  decide +kernel

private theorem node2359 : checkNode (2359 : NodeIndex) = true := by
  decide +kernel

private theorem node2360 : checkNode (2360 : NodeIndex) = true := by
  decide +kernel

private theorem node2361 : checkNode (2361 : NodeIndex) = true := by
  decide +kernel

private theorem node2362 : checkNode (2362 : NodeIndex) = true := by
  decide +kernel

private theorem node2363 : checkNode (2363 : NodeIndex) = true := by
  decide +kernel

private theorem node2364 : checkNode (2364 : NodeIndex) = true := by
  decide +kernel

private theorem node2365 : checkNode (2365 : NodeIndex) = true := by
  decide +kernel

private theorem node2366 : checkNode (2366 : NodeIndex) = true := by
  decide +kernel

private theorem node2367 : checkNode (2367 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock073 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2336 + i.val)) = true := by
  fin_cases i
  · exact node2336
  · exact node2337
  · exact node2338
  · exact node2339
  · exact node2340
  · exact node2341
  · exact node2342
  · exact node2343
  · exact node2344
  · exact node2345
  · exact node2346
  · exact node2347
  · exact node2348
  · exact node2349
  · exact node2350
  · exact node2351
  · exact node2352
  · exact node2353
  · exact node2354
  · exact node2355
  · exact node2356
  · exact node2357
  · exact node2358
  · exact node2359
  · exact node2360
  · exact node2361
  · exact node2362
  · exact node2363
  · exact node2364
  · exact node2365
  · exact node2366
  · exact node2367

end Brent.Paper2.JetCertificate
