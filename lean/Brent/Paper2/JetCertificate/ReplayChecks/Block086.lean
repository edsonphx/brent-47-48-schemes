import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2752,2784). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2752 : checkNode (2752 : NodeIndex) = true := by
  decide +kernel

private theorem node2753 : checkNode (2753 : NodeIndex) = true := by
  decide +kernel

private theorem node2754 : checkNode (2754 : NodeIndex) = true := by
  decide +kernel

private theorem node2755 : checkNode (2755 : NodeIndex) = true := by
  decide +kernel

private theorem node2756 : checkNode (2756 : NodeIndex) = true := by
  decide +kernel

private theorem node2757 : checkNode (2757 : NodeIndex) = true := by
  decide +kernel

private theorem node2758 : checkNode (2758 : NodeIndex) = true := by
  decide +kernel

private theorem node2759 : checkNode (2759 : NodeIndex) = true := by
  decide +kernel

private theorem node2760 : checkNode (2760 : NodeIndex) = true := by
  decide +kernel

private theorem node2761 : checkNode (2761 : NodeIndex) = true := by
  decide +kernel

private theorem node2762 : checkNode (2762 : NodeIndex) = true := by
  decide +kernel

private theorem node2763 : checkNode (2763 : NodeIndex) = true := by
  decide +kernel

private theorem node2764 : checkNode (2764 : NodeIndex) = true := by
  decide +kernel

private theorem node2765 : checkNode (2765 : NodeIndex) = true := by
  decide +kernel

private theorem node2766 : checkNode (2766 : NodeIndex) = true := by
  decide +kernel

private theorem node2767 : checkNode (2767 : NodeIndex) = true := by
  decide +kernel

private theorem node2768 : checkNode (2768 : NodeIndex) = true := by
  decide +kernel

private theorem node2769 : checkNode (2769 : NodeIndex) = true := by
  decide +kernel

private theorem node2770 : checkNode (2770 : NodeIndex) = true := by
  decide +kernel

private theorem node2771 : checkNode (2771 : NodeIndex) = true := by
  decide +kernel

private theorem node2772 : checkNode (2772 : NodeIndex) = true := by
  decide +kernel

private theorem node2773 : checkNode (2773 : NodeIndex) = true := by
  decide +kernel

private theorem node2774 : checkNode (2774 : NodeIndex) = true := by
  decide +kernel

private theorem node2775 : checkNode (2775 : NodeIndex) = true := by
  decide +kernel

private theorem node2776 : checkNode (2776 : NodeIndex) = true := by
  decide +kernel

private theorem node2777 : checkNode (2777 : NodeIndex) = true := by
  decide +kernel

private theorem node2778 : checkNode (2778 : NodeIndex) = true := by
  decide +kernel

private theorem node2779 : checkNode (2779 : NodeIndex) = true := by
  decide +kernel

private theorem node2780 : checkNode (2780 : NodeIndex) = true := by
  decide +kernel

private theorem node2781 : checkNode (2781 : NodeIndex) = true := by
  decide +kernel

private theorem node2782 : checkNode (2782 : NodeIndex) = true := by
  decide +kernel

private theorem node2783 : checkNode (2783 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock086 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2752 + i.val)) = true := by
  fin_cases i
  · exact node2752
  · exact node2753
  · exact node2754
  · exact node2755
  · exact node2756
  · exact node2757
  · exact node2758
  · exact node2759
  · exact node2760
  · exact node2761
  · exact node2762
  · exact node2763
  · exact node2764
  · exact node2765
  · exact node2766
  · exact node2767
  · exact node2768
  · exact node2769
  · exact node2770
  · exact node2771
  · exact node2772
  · exact node2773
  · exact node2774
  · exact node2775
  · exact node2776
  · exact node2777
  · exact node2778
  · exact node2779
  · exact node2780
  · exact node2781
  · exact node2782
  · exact node2783

end Brent.Paper2.JetCertificate
