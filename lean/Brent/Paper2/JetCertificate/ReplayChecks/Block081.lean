import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2592,2624). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2592 : checkNode (2592 : NodeIndex) = true := by
  decide +kernel

private theorem node2593 : checkNode (2593 : NodeIndex) = true := by
  decide +kernel

private theorem node2594 : checkNode (2594 : NodeIndex) = true := by
  decide +kernel

private theorem node2595 : checkNode (2595 : NodeIndex) = true := by
  decide +kernel

private theorem node2596 : checkNode (2596 : NodeIndex) = true := by
  decide +kernel

private theorem node2597 : checkNode (2597 : NodeIndex) = true := by
  decide +kernel

private theorem node2598 : checkNode (2598 : NodeIndex) = true := by
  decide +kernel

private theorem node2599 : checkNode (2599 : NodeIndex) = true := by
  decide +kernel

private theorem node2600 : checkNode (2600 : NodeIndex) = true := by
  decide +kernel

private theorem node2601 : checkNode (2601 : NodeIndex) = true := by
  decide +kernel

private theorem node2602 : checkNode (2602 : NodeIndex) = true := by
  decide +kernel

private theorem node2603 : checkNode (2603 : NodeIndex) = true := by
  decide +kernel

private theorem node2604 : checkNode (2604 : NodeIndex) = true := by
  decide +kernel

private theorem node2605 : checkNode (2605 : NodeIndex) = true := by
  decide +kernel

private theorem node2606 : checkNode (2606 : NodeIndex) = true := by
  decide +kernel

private theorem node2607 : checkNode (2607 : NodeIndex) = true := by
  decide +kernel

private theorem node2608 : checkNode (2608 : NodeIndex) = true := by
  decide +kernel

private theorem node2609 : checkNode (2609 : NodeIndex) = true := by
  decide +kernel

private theorem node2610 : checkNode (2610 : NodeIndex) = true := by
  decide +kernel

private theorem node2611 : checkNode (2611 : NodeIndex) = true := by
  decide +kernel

private theorem node2612 : checkNode (2612 : NodeIndex) = true := by
  decide +kernel

private theorem node2613 : checkNode (2613 : NodeIndex) = true := by
  decide +kernel

private theorem node2614 : checkNode (2614 : NodeIndex) = true := by
  decide +kernel

private theorem node2615 : checkNode (2615 : NodeIndex) = true := by
  decide +kernel

private theorem node2616 : checkNode (2616 : NodeIndex) = true := by
  decide +kernel

private theorem node2617 : checkNode (2617 : NodeIndex) = true := by
  decide +kernel

private theorem node2618 : checkNode (2618 : NodeIndex) = true := by
  decide +kernel

private theorem node2619 : checkNode (2619 : NodeIndex) = true := by
  decide +kernel

private theorem node2620 : checkNode (2620 : NodeIndex) = true := by
  decide +kernel

private theorem node2621 : checkNode (2621 : NodeIndex) = true := by
  decide +kernel

private theorem node2622 : checkNode (2622 : NodeIndex) = true := by
  decide +kernel

private theorem node2623 : checkNode (2623 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock081 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2592 + i.val)) = true := by
  fin_cases i
  · exact node2592
  · exact node2593
  · exact node2594
  · exact node2595
  · exact node2596
  · exact node2597
  · exact node2598
  · exact node2599
  · exact node2600
  · exact node2601
  · exact node2602
  · exact node2603
  · exact node2604
  · exact node2605
  · exact node2606
  · exact node2607
  · exact node2608
  · exact node2609
  · exact node2610
  · exact node2611
  · exact node2612
  · exact node2613
  · exact node2614
  · exact node2615
  · exact node2616
  · exact node2617
  · exact node2618
  · exact node2619
  · exact node2620
  · exact node2621
  · exact node2622
  · exact node2623

end Brent.Paper2.JetCertificate
