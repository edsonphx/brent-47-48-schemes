import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2624,2656). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2624 : checkNode (2624 : NodeIndex) = true := by
  decide +kernel

private theorem node2625 : checkNode (2625 : NodeIndex) = true := by
  decide +kernel

private theorem node2626 : checkNode (2626 : NodeIndex) = true := by
  decide +kernel

private theorem node2627 : checkNode (2627 : NodeIndex) = true := by
  decide +kernel

private theorem node2628 : checkNode (2628 : NodeIndex) = true := by
  decide +kernel

private theorem node2629 : checkNode (2629 : NodeIndex) = true := by
  decide +kernel

private theorem node2630 : checkNode (2630 : NodeIndex) = true := by
  decide +kernel

private theorem node2631 : checkNode (2631 : NodeIndex) = true := by
  decide +kernel

private theorem node2632 : checkNode (2632 : NodeIndex) = true := by
  decide +kernel

private theorem node2633 : checkNode (2633 : NodeIndex) = true := by
  decide +kernel

private theorem node2634 : checkNode (2634 : NodeIndex) = true := by
  decide +kernel

private theorem node2635 : checkNode (2635 : NodeIndex) = true := by
  decide +kernel

private theorem node2636 : checkNode (2636 : NodeIndex) = true := by
  decide +kernel

private theorem node2637 : checkNode (2637 : NodeIndex) = true := by
  decide +kernel

private theorem node2638 : checkNode (2638 : NodeIndex) = true := by
  decide +kernel

private theorem node2639 : checkNode (2639 : NodeIndex) = true := by
  decide +kernel

private theorem node2640 : checkNode (2640 : NodeIndex) = true := by
  decide +kernel

private theorem node2641 : checkNode (2641 : NodeIndex) = true := by
  decide +kernel

private theorem node2642 : checkNode (2642 : NodeIndex) = true := by
  decide +kernel

private theorem node2643 : checkNode (2643 : NodeIndex) = true := by
  decide +kernel

private theorem node2644 : checkNode (2644 : NodeIndex) = true := by
  decide +kernel

private theorem node2645 : checkNode (2645 : NodeIndex) = true := by
  decide +kernel

private theorem node2646 : checkNode (2646 : NodeIndex) = true := by
  decide +kernel

private theorem node2647 : checkNode (2647 : NodeIndex) = true := by
  decide +kernel

private theorem node2648 : checkNode (2648 : NodeIndex) = true := by
  decide +kernel

private theorem node2649 : checkNode (2649 : NodeIndex) = true := by
  decide +kernel

private theorem node2650 : checkNode (2650 : NodeIndex) = true := by
  decide +kernel

private theorem node2651 : checkNode (2651 : NodeIndex) = true := by
  decide +kernel

private theorem node2652 : checkNode (2652 : NodeIndex) = true := by
  decide +kernel

private theorem node2653 : checkNode (2653 : NodeIndex) = true := by
  decide +kernel

private theorem node2654 : checkNode (2654 : NodeIndex) = true := by
  decide +kernel

private theorem node2655 : checkNode (2655 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock082 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2624 + i.val)) = true := by
  fin_cases i
  · exact node2624
  · exact node2625
  · exact node2626
  · exact node2627
  · exact node2628
  · exact node2629
  · exact node2630
  · exact node2631
  · exact node2632
  · exact node2633
  · exact node2634
  · exact node2635
  · exact node2636
  · exact node2637
  · exact node2638
  · exact node2639
  · exact node2640
  · exact node2641
  · exact node2642
  · exact node2643
  · exact node2644
  · exact node2645
  · exact node2646
  · exact node2647
  · exact node2648
  · exact node2649
  · exact node2650
  · exact node2651
  · exact node2652
  · exact node2653
  · exact node2654
  · exact node2655

end Brent.Paper2.JetCertificate
