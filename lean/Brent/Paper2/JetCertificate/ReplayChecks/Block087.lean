import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2784,2816). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2784 : checkNode (2784 : NodeIndex) = true := by
  decide +kernel

private theorem node2785 : checkNode (2785 : NodeIndex) = true := by
  decide +kernel

private theorem node2786 : checkNode (2786 : NodeIndex) = true := by
  decide +kernel

private theorem node2787 : checkNode (2787 : NodeIndex) = true := by
  decide +kernel

private theorem node2788 : checkNode (2788 : NodeIndex) = true := by
  decide +kernel

private theorem node2789 : checkNode (2789 : NodeIndex) = true := by
  decide +kernel

private theorem node2790 : checkNode (2790 : NodeIndex) = true := by
  decide +kernel

private theorem node2791 : checkNode (2791 : NodeIndex) = true := by
  decide +kernel

private theorem node2792 : checkNode (2792 : NodeIndex) = true := by
  decide +kernel

private theorem node2793 : checkNode (2793 : NodeIndex) = true := by
  decide +kernel

private theorem node2794 : checkNode (2794 : NodeIndex) = true := by
  decide +kernel

private theorem node2795 : checkNode (2795 : NodeIndex) = true := by
  decide +kernel

private theorem node2796 : checkNode (2796 : NodeIndex) = true := by
  decide +kernel

private theorem node2797 : checkNode (2797 : NodeIndex) = true := by
  decide +kernel

private theorem node2798 : checkNode (2798 : NodeIndex) = true := by
  decide +kernel

private theorem node2799 : checkNode (2799 : NodeIndex) = true := by
  decide +kernel

private theorem node2800 : checkNode (2800 : NodeIndex) = true := by
  decide +kernel

private theorem node2801 : checkNode (2801 : NodeIndex) = true := by
  decide +kernel

private theorem node2802 : checkNode (2802 : NodeIndex) = true := by
  decide +kernel

private theorem node2803 : checkNode (2803 : NodeIndex) = true := by
  decide +kernel

private theorem node2804 : checkNode (2804 : NodeIndex) = true := by
  decide +kernel

private theorem node2805 : checkNode (2805 : NodeIndex) = true := by
  decide +kernel

private theorem node2806 : checkNode (2806 : NodeIndex) = true := by
  decide +kernel

private theorem node2807 : checkNode (2807 : NodeIndex) = true := by
  decide +kernel

private theorem node2808 : checkNode (2808 : NodeIndex) = true := by
  decide +kernel

private theorem node2809 : checkNode (2809 : NodeIndex) = true := by
  decide +kernel

private theorem node2810 : checkNode (2810 : NodeIndex) = true := by
  decide +kernel

private theorem node2811 : checkNode (2811 : NodeIndex) = true := by
  decide +kernel

private theorem node2812 : checkNode (2812 : NodeIndex) = true := by
  decide +kernel

private theorem node2813 : checkNode (2813 : NodeIndex) = true := by
  decide +kernel

private theorem node2814 : checkNode (2814 : NodeIndex) = true := by
  decide +kernel

private theorem node2815 : checkNode (2815 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock087 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2784 + i.val)) = true := by
  fin_cases i
  · exact node2784
  · exact node2785
  · exact node2786
  · exact node2787
  · exact node2788
  · exact node2789
  · exact node2790
  · exact node2791
  · exact node2792
  · exact node2793
  · exact node2794
  · exact node2795
  · exact node2796
  · exact node2797
  · exact node2798
  · exact node2799
  · exact node2800
  · exact node2801
  · exact node2802
  · exact node2803
  · exact node2804
  · exact node2805
  · exact node2806
  · exact node2807
  · exact node2808
  · exact node2809
  · exact node2810
  · exact node2811
  · exact node2812
  · exact node2813
  · exact node2814
  · exact node2815

end Brent.Paper2.JetCertificate
