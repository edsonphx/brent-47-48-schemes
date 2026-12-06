import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2432,2464). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2432 : checkNode (2432 : NodeIndex) = true := by
  decide +kernel

private theorem node2433 : checkNode (2433 : NodeIndex) = true := by
  decide +kernel

private theorem node2434 : checkNode (2434 : NodeIndex) = true := by
  decide +kernel

private theorem node2435 : checkNode (2435 : NodeIndex) = true := by
  decide +kernel

private theorem node2436 : checkNode (2436 : NodeIndex) = true := by
  decide +kernel

private theorem node2437 : checkNode (2437 : NodeIndex) = true := by
  decide +kernel

private theorem node2438 : checkNode (2438 : NodeIndex) = true := by
  decide +kernel

private theorem node2439 : checkNode (2439 : NodeIndex) = true := by
  decide +kernel

private theorem node2440 : checkNode (2440 : NodeIndex) = true := by
  decide +kernel

private theorem node2441 : checkNode (2441 : NodeIndex) = true := by
  decide +kernel

private theorem node2442 : checkNode (2442 : NodeIndex) = true := by
  decide +kernel

private theorem node2443 : checkNode (2443 : NodeIndex) = true := by
  decide +kernel

private theorem node2444 : checkNode (2444 : NodeIndex) = true := by
  decide +kernel

private theorem node2445 : checkNode (2445 : NodeIndex) = true := by
  decide +kernel

private theorem node2446 : checkNode (2446 : NodeIndex) = true := by
  decide +kernel

private theorem node2447 : checkNode (2447 : NodeIndex) = true := by
  decide +kernel

private theorem node2448 : checkNode (2448 : NodeIndex) = true := by
  decide +kernel

private theorem node2449 : checkNode (2449 : NodeIndex) = true := by
  decide +kernel

private theorem node2450 : checkNode (2450 : NodeIndex) = true := by
  decide +kernel

private theorem node2451 : checkNode (2451 : NodeIndex) = true := by
  decide +kernel

private theorem node2452 : checkNode (2452 : NodeIndex) = true := by
  decide +kernel

private theorem node2453 : checkNode (2453 : NodeIndex) = true := by
  decide +kernel

private theorem node2454 : checkNode (2454 : NodeIndex) = true := by
  decide +kernel

private theorem node2455 : checkNode (2455 : NodeIndex) = true := by
  decide +kernel

private theorem node2456 : checkNode (2456 : NodeIndex) = true := by
  decide +kernel

private theorem node2457 : checkNode (2457 : NodeIndex) = true := by
  decide +kernel

private theorem node2458 : checkNode (2458 : NodeIndex) = true := by
  decide +kernel

private theorem node2459 : checkNode (2459 : NodeIndex) = true := by
  decide +kernel

private theorem node2460 : checkNode (2460 : NodeIndex) = true := by
  decide +kernel

private theorem node2461 : checkNode (2461 : NodeIndex) = true := by
  decide +kernel

private theorem node2462 : checkNode (2462 : NodeIndex) = true := by
  decide +kernel

private theorem node2463 : checkNode (2463 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock076 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2432 + i.val)) = true := by
  fin_cases i
  · exact node2432
  · exact node2433
  · exact node2434
  · exact node2435
  · exact node2436
  · exact node2437
  · exact node2438
  · exact node2439
  · exact node2440
  · exact node2441
  · exact node2442
  · exact node2443
  · exact node2444
  · exact node2445
  · exact node2446
  · exact node2447
  · exact node2448
  · exact node2449
  · exact node2450
  · exact node2451
  · exact node2452
  · exact node2453
  · exact node2454
  · exact node2455
  · exact node2456
  · exact node2457
  · exact node2458
  · exact node2459
  · exact node2460
  · exact node2461
  · exact node2462
  · exact node2463

end Brent.Paper2.JetCertificate
