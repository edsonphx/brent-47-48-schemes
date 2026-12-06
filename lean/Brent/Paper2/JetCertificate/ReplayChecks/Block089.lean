import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2848,2880). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2848 : checkNode (2848 : NodeIndex) = true := by
  decide +kernel

private theorem node2849 : checkNode (2849 : NodeIndex) = true := by
  decide +kernel

private theorem node2850 : checkNode (2850 : NodeIndex) = true := by
  decide +kernel

private theorem node2851 : checkNode (2851 : NodeIndex) = true := by
  decide +kernel

private theorem node2852 : checkNode (2852 : NodeIndex) = true := by
  decide +kernel

private theorem node2853 : checkNode (2853 : NodeIndex) = true := by
  decide +kernel

private theorem node2854 : checkNode (2854 : NodeIndex) = true := by
  decide +kernel

private theorem node2855 : checkNode (2855 : NodeIndex) = true := by
  decide +kernel

private theorem node2856 : checkNode (2856 : NodeIndex) = true := by
  decide +kernel

private theorem node2857 : checkNode (2857 : NodeIndex) = true := by
  decide +kernel

private theorem node2858 : checkNode (2858 : NodeIndex) = true := by
  decide +kernel

private theorem node2859 : checkNode (2859 : NodeIndex) = true := by
  decide +kernel

private theorem node2860 : checkNode (2860 : NodeIndex) = true := by
  decide +kernel

private theorem node2861 : checkNode (2861 : NodeIndex) = true := by
  decide +kernel

private theorem node2862 : checkNode (2862 : NodeIndex) = true := by
  decide +kernel

private theorem node2863 : checkNode (2863 : NodeIndex) = true := by
  decide +kernel

private theorem node2864 : checkNode (2864 : NodeIndex) = true := by
  decide +kernel

private theorem node2865 : checkNode (2865 : NodeIndex) = true := by
  decide +kernel

private theorem node2866 : checkNode (2866 : NodeIndex) = true := by
  decide +kernel

private theorem node2867 : checkNode (2867 : NodeIndex) = true := by
  decide +kernel

private theorem node2868 : checkNode (2868 : NodeIndex) = true := by
  decide +kernel

private theorem node2869 : checkNode (2869 : NodeIndex) = true := by
  decide +kernel

private theorem node2870 : checkNode (2870 : NodeIndex) = true := by
  decide +kernel

private theorem node2871 : checkNode (2871 : NodeIndex) = true := by
  decide +kernel

private theorem node2872 : checkNode (2872 : NodeIndex) = true := by
  decide +kernel

private theorem node2873 : checkNode (2873 : NodeIndex) = true := by
  decide +kernel

private theorem node2874 : checkNode (2874 : NodeIndex) = true := by
  decide +kernel

private theorem node2875 : checkNode (2875 : NodeIndex) = true := by
  decide +kernel

private theorem node2876 : checkNode (2876 : NodeIndex) = true := by
  decide +kernel

private theorem node2877 : checkNode (2877 : NodeIndex) = true := by
  decide +kernel

private theorem node2878 : checkNode (2878 : NodeIndex) = true := by
  decide +kernel

private theorem node2879 : checkNode (2879 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock089 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2848 + i.val)) = true := by
  fin_cases i
  · exact node2848
  · exact node2849
  · exact node2850
  · exact node2851
  · exact node2852
  · exact node2853
  · exact node2854
  · exact node2855
  · exact node2856
  · exact node2857
  · exact node2858
  · exact node2859
  · exact node2860
  · exact node2861
  · exact node2862
  · exact node2863
  · exact node2864
  · exact node2865
  · exact node2866
  · exact node2867
  · exact node2868
  · exact node2869
  · exact node2870
  · exact node2871
  · exact node2872
  · exact node2873
  · exact node2874
  · exact node2875
  · exact node2876
  · exact node2877
  · exact node2878
  · exact node2879

end Brent.Paper2.JetCertificate
