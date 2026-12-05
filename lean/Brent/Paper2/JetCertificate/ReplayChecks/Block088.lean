import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2816,2848). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2816 : checkNode (2816 : NodeIndex) = true := by
  decide +kernel

private theorem node2817 : checkNode (2817 : NodeIndex) = true := by
  decide +kernel

private theorem node2818 : checkNode (2818 : NodeIndex) = true := by
  decide +kernel

private theorem node2819 : checkNode (2819 : NodeIndex) = true := by
  decide +kernel

private theorem node2820 : checkNode (2820 : NodeIndex) = true := by
  decide +kernel

private theorem node2821 : checkNode (2821 : NodeIndex) = true := by
  decide +kernel

private theorem node2822 : checkNode (2822 : NodeIndex) = true := by
  decide +kernel

private theorem node2823 : checkNode (2823 : NodeIndex) = true := by
  decide +kernel

private theorem node2824 : checkNode (2824 : NodeIndex) = true := by
  decide +kernel

private theorem node2825 : checkNode (2825 : NodeIndex) = true := by
  decide +kernel

private theorem node2826 : checkNode (2826 : NodeIndex) = true := by
  decide +kernel

private theorem node2827 : checkNode (2827 : NodeIndex) = true := by
  decide +kernel

private theorem node2828 : checkNode (2828 : NodeIndex) = true := by
  decide +kernel

private theorem node2829 : checkNode (2829 : NodeIndex) = true := by
  decide +kernel

private theorem node2830 : checkNode (2830 : NodeIndex) = true := by
  decide +kernel

private theorem node2831 : checkNode (2831 : NodeIndex) = true := by
  decide +kernel

private theorem node2832 : checkNode (2832 : NodeIndex) = true := by
  decide +kernel

private theorem node2833 : checkNode (2833 : NodeIndex) = true := by
  decide +kernel

private theorem node2834 : checkNode (2834 : NodeIndex) = true := by
  decide +kernel

private theorem node2835 : checkNode (2835 : NodeIndex) = true := by
  decide +kernel

private theorem node2836 : checkNode (2836 : NodeIndex) = true := by
  decide +kernel

private theorem node2837 : checkNode (2837 : NodeIndex) = true := by
  decide +kernel

private theorem node2838 : checkNode (2838 : NodeIndex) = true := by
  decide +kernel

private theorem node2839 : checkNode (2839 : NodeIndex) = true := by
  decide +kernel

private theorem node2840 : checkNode (2840 : NodeIndex) = true := by
  decide +kernel

private theorem node2841 : checkNode (2841 : NodeIndex) = true := by
  decide +kernel

private theorem node2842 : checkNode (2842 : NodeIndex) = true := by
  decide +kernel

private theorem node2843 : checkNode (2843 : NodeIndex) = true := by
  decide +kernel

private theorem node2844 : checkNode (2844 : NodeIndex) = true := by
  decide +kernel

private theorem node2845 : checkNode (2845 : NodeIndex) = true := by
  decide +kernel

private theorem node2846 : checkNode (2846 : NodeIndex) = true := by
  decide +kernel

private theorem node2847 : checkNode (2847 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock088 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2816 + i.val)) = true := by
  fin_cases i
  · exact node2816
  · exact node2817
  · exact node2818
  · exact node2819
  · exact node2820
  · exact node2821
  · exact node2822
  · exact node2823
  · exact node2824
  · exact node2825
  · exact node2826
  · exact node2827
  · exact node2828
  · exact node2829
  · exact node2830
  · exact node2831
  · exact node2832
  · exact node2833
  · exact node2834
  · exact node2835
  · exact node2836
  · exact node2837
  · exact node2838
  · exact node2839
  · exact node2840
  · exact node2841
  · exact node2842
  · exact node2843
  · exact node2844
  · exact node2845
  · exact node2846
  · exact node2847

end Brent.Paper2.JetCertificate
