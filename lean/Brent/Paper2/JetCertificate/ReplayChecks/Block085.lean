import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2720,2752). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2720 : checkNode (2720 : NodeIndex) = true := by
  decide +kernel

private theorem node2721 : checkNode (2721 : NodeIndex) = true := by
  decide +kernel

private theorem node2722 : checkNode (2722 : NodeIndex) = true := by
  decide +kernel

private theorem node2723 : checkNode (2723 : NodeIndex) = true := by
  decide +kernel

private theorem node2724 : checkNode (2724 : NodeIndex) = true := by
  decide +kernel

private theorem node2725 : checkNode (2725 : NodeIndex) = true := by
  decide +kernel

private theorem node2726 : checkNode (2726 : NodeIndex) = true := by
  decide +kernel

private theorem node2727 : checkNode (2727 : NodeIndex) = true := by
  decide +kernel

private theorem node2728 : checkNode (2728 : NodeIndex) = true := by
  decide +kernel

private theorem node2729 : checkNode (2729 : NodeIndex) = true := by
  decide +kernel

private theorem node2730 : checkNode (2730 : NodeIndex) = true := by
  decide +kernel

private theorem node2731 : checkNode (2731 : NodeIndex) = true := by
  decide +kernel

private theorem node2732 : checkNode (2732 : NodeIndex) = true := by
  decide +kernel

private theorem node2733 : checkNode (2733 : NodeIndex) = true := by
  decide +kernel

private theorem node2734 : checkNode (2734 : NodeIndex) = true := by
  decide +kernel

private theorem node2735 : checkNode (2735 : NodeIndex) = true := by
  decide +kernel

private theorem node2736 : checkNode (2736 : NodeIndex) = true := by
  decide +kernel

private theorem node2737 : checkNode (2737 : NodeIndex) = true := by
  decide +kernel

private theorem node2738 : checkNode (2738 : NodeIndex) = true := by
  decide +kernel

private theorem node2739 : checkNode (2739 : NodeIndex) = true := by
  decide +kernel

private theorem node2740 : checkNode (2740 : NodeIndex) = true := by
  decide +kernel

private theorem node2741 : checkNode (2741 : NodeIndex) = true := by
  decide +kernel

private theorem node2742 : checkNode (2742 : NodeIndex) = true := by
  decide +kernel

private theorem node2743 : checkNode (2743 : NodeIndex) = true := by
  decide +kernel

private theorem node2744 : checkNode (2744 : NodeIndex) = true := by
  decide +kernel

private theorem node2745 : checkNode (2745 : NodeIndex) = true := by
  decide +kernel

private theorem node2746 : checkNode (2746 : NodeIndex) = true := by
  decide +kernel

private theorem node2747 : checkNode (2747 : NodeIndex) = true := by
  decide +kernel

private theorem node2748 : checkNode (2748 : NodeIndex) = true := by
  decide +kernel

private theorem node2749 : checkNode (2749 : NodeIndex) = true := by
  decide +kernel

private theorem node2750 : checkNode (2750 : NodeIndex) = true := by
  decide +kernel

private theorem node2751 : checkNode (2751 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock085 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2720 + i.val)) = true := by
  fin_cases i
  · exact node2720
  · exact node2721
  · exact node2722
  · exact node2723
  · exact node2724
  · exact node2725
  · exact node2726
  · exact node2727
  · exact node2728
  · exact node2729
  · exact node2730
  · exact node2731
  · exact node2732
  · exact node2733
  · exact node2734
  · exact node2735
  · exact node2736
  · exact node2737
  · exact node2738
  · exact node2739
  · exact node2740
  · exact node2741
  · exact node2742
  · exact node2743
  · exact node2744
  · exact node2745
  · exact node2746
  · exact node2747
  · exact node2748
  · exact node2749
  · exact node2750
  · exact node2751

end Brent.Paper2.JetCertificate
