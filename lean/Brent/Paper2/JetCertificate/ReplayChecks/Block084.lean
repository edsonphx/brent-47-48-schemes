import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2688,2720). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2688 : checkNode (2688 : NodeIndex) = true := by
  decide +kernel

private theorem node2689 : checkNode (2689 : NodeIndex) = true := by
  decide +kernel

private theorem node2690 : checkNode (2690 : NodeIndex) = true := by
  decide +kernel

private theorem node2691 : checkNode (2691 : NodeIndex) = true := by
  decide +kernel

private theorem node2692 : checkNode (2692 : NodeIndex) = true := by
  decide +kernel

private theorem node2693 : checkNode (2693 : NodeIndex) = true := by
  decide +kernel

private theorem node2694 : checkNode (2694 : NodeIndex) = true := by
  decide +kernel

private theorem node2695 : checkNode (2695 : NodeIndex) = true := by
  decide +kernel

private theorem node2696 : checkNode (2696 : NodeIndex) = true := by
  decide +kernel

private theorem node2697 : checkNode (2697 : NodeIndex) = true := by
  decide +kernel

private theorem node2698 : checkNode (2698 : NodeIndex) = true := by
  decide +kernel

private theorem node2699 : checkNode (2699 : NodeIndex) = true := by
  decide +kernel

private theorem node2700 : checkNode (2700 : NodeIndex) = true := by
  decide +kernel

private theorem node2701 : checkNode (2701 : NodeIndex) = true := by
  decide +kernel

private theorem node2702 : checkNode (2702 : NodeIndex) = true := by
  decide +kernel

private theorem node2703 : checkNode (2703 : NodeIndex) = true := by
  decide +kernel

private theorem node2704 : checkNode (2704 : NodeIndex) = true := by
  decide +kernel

private theorem node2705 : checkNode (2705 : NodeIndex) = true := by
  decide +kernel

private theorem node2706 : checkNode (2706 : NodeIndex) = true := by
  decide +kernel

private theorem node2707 : checkNode (2707 : NodeIndex) = true := by
  decide +kernel

private theorem node2708 : checkNode (2708 : NodeIndex) = true := by
  decide +kernel

private theorem node2709 : checkNode (2709 : NodeIndex) = true := by
  decide +kernel

private theorem node2710 : checkNode (2710 : NodeIndex) = true := by
  decide +kernel

private theorem node2711 : checkNode (2711 : NodeIndex) = true := by
  decide +kernel

private theorem node2712 : checkNode (2712 : NodeIndex) = true := by
  decide +kernel

private theorem node2713 : checkNode (2713 : NodeIndex) = true := by
  decide +kernel

private theorem node2714 : checkNode (2714 : NodeIndex) = true := by
  decide +kernel

private theorem node2715 : checkNode (2715 : NodeIndex) = true := by
  decide +kernel

private theorem node2716 : checkNode (2716 : NodeIndex) = true := by
  decide +kernel

private theorem node2717 : checkNode (2717 : NodeIndex) = true := by
  decide +kernel

private theorem node2718 : checkNode (2718 : NodeIndex) = true := by
  decide +kernel

private theorem node2719 : checkNode (2719 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock084 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2688 + i.val)) = true := by
  fin_cases i
  · exact node2688
  · exact node2689
  · exact node2690
  · exact node2691
  · exact node2692
  · exact node2693
  · exact node2694
  · exact node2695
  · exact node2696
  · exact node2697
  · exact node2698
  · exact node2699
  · exact node2700
  · exact node2701
  · exact node2702
  · exact node2703
  · exact node2704
  · exact node2705
  · exact node2706
  · exact node2707
  · exact node2708
  · exact node2709
  · exact node2710
  · exact node2711
  · exact node2712
  · exact node2713
  · exact node2714
  · exact node2715
  · exact node2716
  · exact node2717
  · exact node2718
  · exact node2719

end Brent.Paper2.JetCertificate
