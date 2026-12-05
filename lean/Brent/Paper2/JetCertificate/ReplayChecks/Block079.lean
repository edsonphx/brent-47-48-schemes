import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2528,2560). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2528 : checkNode (2528 : NodeIndex) = true := by
  decide +kernel

private theorem node2529 : checkNode (2529 : NodeIndex) = true := by
  decide +kernel

private theorem node2530 : checkNode (2530 : NodeIndex) = true := by
  decide +kernel

private theorem node2531 : checkNode (2531 : NodeIndex) = true := by
  decide +kernel

private theorem node2532 : checkNode (2532 : NodeIndex) = true := by
  decide +kernel

private theorem node2533 : checkNode (2533 : NodeIndex) = true := by
  decide +kernel

private theorem node2534 : checkNode (2534 : NodeIndex) = true := by
  decide +kernel

private theorem node2535 : checkNode (2535 : NodeIndex) = true := by
  decide +kernel

private theorem node2536 : checkNode (2536 : NodeIndex) = true := by
  decide +kernel

private theorem node2537 : checkNode (2537 : NodeIndex) = true := by
  decide +kernel

private theorem node2538 : checkNode (2538 : NodeIndex) = true := by
  decide +kernel

private theorem node2539 : checkNode (2539 : NodeIndex) = true := by
  decide +kernel

private theorem node2540 : checkNode (2540 : NodeIndex) = true := by
  decide +kernel

private theorem node2541 : checkNode (2541 : NodeIndex) = true := by
  decide +kernel

private theorem node2542 : checkNode (2542 : NodeIndex) = true := by
  decide +kernel

private theorem node2543 : checkNode (2543 : NodeIndex) = true := by
  decide +kernel

private theorem node2544 : checkNode (2544 : NodeIndex) = true := by
  decide +kernel

private theorem node2545 : checkNode (2545 : NodeIndex) = true := by
  decide +kernel

private theorem node2546 : checkNode (2546 : NodeIndex) = true := by
  decide +kernel

private theorem node2547 : checkNode (2547 : NodeIndex) = true := by
  decide +kernel

private theorem node2548 : checkNode (2548 : NodeIndex) = true := by
  decide +kernel

private theorem node2549 : checkNode (2549 : NodeIndex) = true := by
  decide +kernel

private theorem node2550 : checkNode (2550 : NodeIndex) = true := by
  decide +kernel

private theorem node2551 : checkNode (2551 : NodeIndex) = true := by
  decide +kernel

private theorem node2552 : checkNode (2552 : NodeIndex) = true := by
  decide +kernel

private theorem node2553 : checkNode (2553 : NodeIndex) = true := by
  decide +kernel

private theorem node2554 : checkNode (2554 : NodeIndex) = true := by
  decide +kernel

private theorem node2555 : checkNode (2555 : NodeIndex) = true := by
  decide +kernel

private theorem node2556 : checkNode (2556 : NodeIndex) = true := by
  decide +kernel

private theorem node2557 : checkNode (2557 : NodeIndex) = true := by
  decide +kernel

private theorem node2558 : checkNode (2558 : NodeIndex) = true := by
  decide +kernel

private theorem node2559 : checkNode (2559 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock079 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2528 + i.val)) = true := by
  fin_cases i
  · exact node2528
  · exact node2529
  · exact node2530
  · exact node2531
  · exact node2532
  · exact node2533
  · exact node2534
  · exact node2535
  · exact node2536
  · exact node2537
  · exact node2538
  · exact node2539
  · exact node2540
  · exact node2541
  · exact node2542
  · exact node2543
  · exact node2544
  · exact node2545
  · exact node2546
  · exact node2547
  · exact node2548
  · exact node2549
  · exact node2550
  · exact node2551
  · exact node2552
  · exact node2553
  · exact node2554
  · exact node2555
  · exact node2556
  · exact node2557
  · exact node2558
  · exact node2559

end Brent.Paper2.JetCertificate
