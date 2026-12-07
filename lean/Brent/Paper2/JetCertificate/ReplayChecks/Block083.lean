import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2656,2688). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2656 : checkNode (2656 : NodeIndex) = true := by
  decide +kernel

private theorem node2657 : checkNode (2657 : NodeIndex) = true := by
  decide +kernel

private theorem node2658 : checkNode (2658 : NodeIndex) = true := by
  decide +kernel

private theorem node2659 : checkNode (2659 : NodeIndex) = true := by
  decide +kernel

private theorem node2660 : checkNode (2660 : NodeIndex) = true := by
  decide +kernel

private theorem node2661 : checkNode (2661 : NodeIndex) = true := by
  decide +kernel

private theorem node2662 : checkNode (2662 : NodeIndex) = true := by
  decide +kernel

private theorem node2663 : checkNode (2663 : NodeIndex) = true := by
  decide +kernel

private theorem node2664 : checkNode (2664 : NodeIndex) = true := by
  decide +kernel

private theorem node2665 : checkNode (2665 : NodeIndex) = true := by
  decide +kernel

private theorem node2666 : checkNode (2666 : NodeIndex) = true := by
  decide +kernel

private theorem node2667 : checkNode (2667 : NodeIndex) = true := by
  decide +kernel

private theorem node2668 : checkNode (2668 : NodeIndex) = true := by
  decide +kernel

private theorem node2669 : checkNode (2669 : NodeIndex) = true := by
  decide +kernel

private theorem node2670 : checkNode (2670 : NodeIndex) = true := by
  decide +kernel

private theorem node2671 : checkNode (2671 : NodeIndex) = true := by
  decide +kernel

private theorem node2672 : checkNode (2672 : NodeIndex) = true := by
  decide +kernel

private theorem node2673 : checkNode (2673 : NodeIndex) = true := by
  decide +kernel

private theorem node2674 : checkNode (2674 : NodeIndex) = true := by
  decide +kernel

private theorem node2675 : checkNode (2675 : NodeIndex) = true := by
  decide +kernel

private theorem node2676 : checkNode (2676 : NodeIndex) = true := by
  decide +kernel

private theorem node2677 : checkNode (2677 : NodeIndex) = true := by
  decide +kernel

private theorem node2678 : checkNode (2678 : NodeIndex) = true := by
  decide +kernel

private theorem node2679 : checkNode (2679 : NodeIndex) = true := by
  decide +kernel

private theorem node2680 : checkNode (2680 : NodeIndex) = true := by
  decide +kernel

private theorem node2681 : checkNode (2681 : NodeIndex) = true := by
  decide +kernel

private theorem node2682 : checkNode (2682 : NodeIndex) = true := by
  decide +kernel

private theorem node2683 : checkNode (2683 : NodeIndex) = true := by
  decide +kernel

private theorem node2684 : checkNode (2684 : NodeIndex) = true := by
  decide +kernel

private theorem node2685 : checkNode (2685 : NodeIndex) = true := by
  decide +kernel

private theorem node2686 : checkNode (2686 : NodeIndex) = true := by
  decide +kernel

private theorem node2687 : checkNode (2687 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock083 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2656 + i.val)) = true := by
  fin_cases i
  · exact node2656
  · exact node2657
  · exact node2658
  · exact node2659
  · exact node2660
  · exact node2661
  · exact node2662
  · exact node2663
  · exact node2664
  · exact node2665
  · exact node2666
  · exact node2667
  · exact node2668
  · exact node2669
  · exact node2670
  · exact node2671
  · exact node2672
  · exact node2673
  · exact node2674
  · exact node2675
  · exact node2676
  · exact node2677
  · exact node2678
  · exact node2679
  · exact node2680
  · exact node2681
  · exact node2682
  · exact node2683
  · exact node2684
  · exact node2685
  · exact node2686
  · exact node2687

end Brent.Paper2.JetCertificate
