import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2560,2592). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2560 : checkNode (2560 : NodeIndex) = true := by
  decide +kernel

private theorem node2561 : checkNode (2561 : NodeIndex) = true := by
  decide +kernel

private theorem node2562 : checkNode (2562 : NodeIndex) = true := by
  decide +kernel

private theorem node2563 : checkNode (2563 : NodeIndex) = true := by
  decide +kernel

private theorem node2564 : checkNode (2564 : NodeIndex) = true := by
  decide +kernel

private theorem node2565 : checkNode (2565 : NodeIndex) = true := by
  decide +kernel

private theorem node2566 : checkNode (2566 : NodeIndex) = true := by
  decide +kernel

private theorem node2567 : checkNode (2567 : NodeIndex) = true := by
  decide +kernel

private theorem node2568 : checkNode (2568 : NodeIndex) = true := by
  decide +kernel

private theorem node2569 : checkNode (2569 : NodeIndex) = true := by
  decide +kernel

private theorem node2570 : checkNode (2570 : NodeIndex) = true := by
  decide +kernel

private theorem node2571 : checkNode (2571 : NodeIndex) = true := by
  decide +kernel

private theorem node2572 : checkNode (2572 : NodeIndex) = true := by
  decide +kernel

private theorem node2573 : checkNode (2573 : NodeIndex) = true := by
  decide +kernel

private theorem node2574 : checkNode (2574 : NodeIndex) = true := by
  decide +kernel

private theorem node2575 : checkNode (2575 : NodeIndex) = true := by
  decide +kernel

private theorem node2576 : checkNode (2576 : NodeIndex) = true := by
  decide +kernel

private theorem node2577 : checkNode (2577 : NodeIndex) = true := by
  decide +kernel

private theorem node2578 : checkNode (2578 : NodeIndex) = true := by
  decide +kernel

private theorem node2579 : checkNode (2579 : NodeIndex) = true := by
  decide +kernel

private theorem node2580 : checkNode (2580 : NodeIndex) = true := by
  decide +kernel

private theorem node2581 : checkNode (2581 : NodeIndex) = true := by
  decide +kernel

private theorem node2582 : checkNode (2582 : NodeIndex) = true := by
  decide +kernel

private theorem node2583 : checkNode (2583 : NodeIndex) = true := by
  decide +kernel

private theorem node2584 : checkNode (2584 : NodeIndex) = true := by
  decide +kernel

private theorem node2585 : checkNode (2585 : NodeIndex) = true := by
  decide +kernel

private theorem node2586 : checkNode (2586 : NodeIndex) = true := by
  decide +kernel

private theorem node2587 : checkNode (2587 : NodeIndex) = true := by
  decide +kernel

private theorem node2588 : checkNode (2588 : NodeIndex) = true := by
  decide +kernel

private theorem node2589 : checkNode (2589 : NodeIndex) = true := by
  decide +kernel

private theorem node2590 : checkNode (2590 : NodeIndex) = true := by
  decide +kernel

private theorem node2591 : checkNode (2591 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock080 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2560 + i.val)) = true := by
  fin_cases i
  · exact node2560
  · exact node2561
  · exact node2562
  · exact node2563
  · exact node2564
  · exact node2565
  · exact node2566
  · exact node2567
  · exact node2568
  · exact node2569
  · exact node2570
  · exact node2571
  · exact node2572
  · exact node2573
  · exact node2574
  · exact node2575
  · exact node2576
  · exact node2577
  · exact node2578
  · exact node2579
  · exact node2580
  · exact node2581
  · exact node2582
  · exact node2583
  · exact node2584
  · exact node2585
  · exact node2586
  · exact node2587
  · exact node2588
  · exact node2589
  · exact node2590
  · exact node2591

end Brent.Paper2.JetCertificate
