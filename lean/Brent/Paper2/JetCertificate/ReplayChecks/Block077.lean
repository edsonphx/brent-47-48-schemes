import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2464,2496). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2464 : checkNode (2464 : NodeIndex) = true := by
  decide +kernel

private theorem node2465 : checkNode (2465 : NodeIndex) = true := by
  decide +kernel

private theorem node2466 : checkNode (2466 : NodeIndex) = true := by
  decide +kernel

private theorem node2467 : checkNode (2467 : NodeIndex) = true := by
  decide +kernel

private theorem node2468 : checkNode (2468 : NodeIndex) = true := by
  decide +kernel

private theorem node2469 : checkNode (2469 : NodeIndex) = true := by
  decide +kernel

private theorem node2470 : checkNode (2470 : NodeIndex) = true := by
  decide +kernel

private theorem node2471 : checkNode (2471 : NodeIndex) = true := by
  decide +kernel

private theorem node2472 : checkNode (2472 : NodeIndex) = true := by
  decide +kernel

private theorem node2473 : checkNode (2473 : NodeIndex) = true := by
  decide +kernel

private theorem node2474 : checkNode (2474 : NodeIndex) = true := by
  decide +kernel

private theorem node2475 : checkNode (2475 : NodeIndex) = true := by
  decide +kernel

private theorem node2476 : checkNode (2476 : NodeIndex) = true := by
  decide +kernel

private theorem node2477 : checkNode (2477 : NodeIndex) = true := by
  decide +kernel

private theorem node2478 : checkNode (2478 : NodeIndex) = true := by
  decide +kernel

private theorem node2479 : checkNode (2479 : NodeIndex) = true := by
  decide +kernel

private theorem node2480 : checkNode (2480 : NodeIndex) = true := by
  decide +kernel

private theorem node2481 : checkNode (2481 : NodeIndex) = true := by
  decide +kernel

private theorem node2482 : checkNode (2482 : NodeIndex) = true := by
  decide +kernel

private theorem node2483 : checkNode (2483 : NodeIndex) = true := by
  decide +kernel

private theorem node2484 : checkNode (2484 : NodeIndex) = true := by
  decide +kernel

private theorem node2485 : checkNode (2485 : NodeIndex) = true := by
  decide +kernel

private theorem node2486 : checkNode (2486 : NodeIndex) = true := by
  decide +kernel

private theorem node2487 : checkNode (2487 : NodeIndex) = true := by
  decide +kernel

private theorem node2488 : checkNode (2488 : NodeIndex) = true := by
  decide +kernel

private theorem node2489 : checkNode (2489 : NodeIndex) = true := by
  decide +kernel

private theorem node2490 : checkNode (2490 : NodeIndex) = true := by
  decide +kernel

private theorem node2491 : checkNode (2491 : NodeIndex) = true := by
  decide +kernel

private theorem node2492 : checkNode (2492 : NodeIndex) = true := by
  decide +kernel

private theorem node2493 : checkNode (2493 : NodeIndex) = true := by
  decide +kernel

private theorem node2494 : checkNode (2494 : NodeIndex) = true := by
  decide +kernel

private theorem node2495 : checkNode (2495 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock077 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2464 + i.val)) = true := by
  fin_cases i
  · exact node2464
  · exact node2465
  · exact node2466
  · exact node2467
  · exact node2468
  · exact node2469
  · exact node2470
  · exact node2471
  · exact node2472
  · exact node2473
  · exact node2474
  · exact node2475
  · exact node2476
  · exact node2477
  · exact node2478
  · exact node2479
  · exact node2480
  · exact node2481
  · exact node2482
  · exact node2483
  · exact node2484
  · exact node2485
  · exact node2486
  · exact node2487
  · exact node2488
  · exact node2489
  · exact node2490
  · exact node2491
  · exact node2492
  · exact node2493
  · exact node2494
  · exact node2495

end Brent.Paper2.JetCertificate
