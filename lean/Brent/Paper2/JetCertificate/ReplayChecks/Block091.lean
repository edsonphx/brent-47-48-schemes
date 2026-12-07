import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2912,2944). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2912 : checkNode (2912 : NodeIndex) = true := by
  decide +kernel

private theorem node2913 : checkNode (2913 : NodeIndex) = true := by
  decide +kernel

private theorem node2914 : checkNode (2914 : NodeIndex) = true := by
  decide +kernel

private theorem node2915 : checkNode (2915 : NodeIndex) = true := by
  decide +kernel

private theorem node2916 : checkNode (2916 : NodeIndex) = true := by
  decide +kernel

private theorem node2917 : checkNode (2917 : NodeIndex) = true := by
  decide +kernel

private theorem node2918 : checkNode (2918 : NodeIndex) = true := by
  decide +kernel

private theorem node2919 : checkNode (2919 : NodeIndex) = true := by
  decide +kernel

private theorem node2920 : checkNode (2920 : NodeIndex) = true := by
  decide +kernel

private theorem node2921 : checkNode (2921 : NodeIndex) = true := by
  decide +kernel

private theorem node2922 : checkNode (2922 : NodeIndex) = true := by
  decide +kernel

private theorem node2923 : checkNode (2923 : NodeIndex) = true := by
  decide +kernel

private theorem node2924 : checkNode (2924 : NodeIndex) = true := by
  decide +kernel

private theorem node2925 : checkNode (2925 : NodeIndex) = true := by
  decide +kernel

private theorem node2926 : checkNode (2926 : NodeIndex) = true := by
  decide +kernel

private theorem node2927 : checkNode (2927 : NodeIndex) = true := by
  decide +kernel

private theorem node2928 : checkNode (2928 : NodeIndex) = true := by
  decide +kernel

private theorem node2929 : checkNode (2929 : NodeIndex) = true := by
  decide +kernel

private theorem node2930 : checkNode (2930 : NodeIndex) = true := by
  decide +kernel

private theorem node2931 : checkNode (2931 : NodeIndex) = true := by
  decide +kernel

private theorem node2932 : checkNode (2932 : NodeIndex) = true := by
  decide +kernel

private theorem node2933 : checkNode (2933 : NodeIndex) = true := by
  decide +kernel

private theorem node2934 : checkNode (2934 : NodeIndex) = true := by
  decide +kernel

private theorem node2935 : checkNode (2935 : NodeIndex) = true := by
  decide +kernel

private theorem node2936 : checkNode (2936 : NodeIndex) = true := by
  decide +kernel

private theorem node2937 : checkNode (2937 : NodeIndex) = true := by
  decide +kernel

private theorem node2938 : checkNode (2938 : NodeIndex) = true := by
  decide +kernel

private theorem node2939 : checkNode (2939 : NodeIndex) = true := by
  decide +kernel

private theorem node2940 : checkNode (2940 : NodeIndex) = true := by
  decide +kernel

private theorem node2941 : checkNode (2941 : NodeIndex) = true := by
  decide +kernel

private theorem node2942 : checkNode (2942 : NodeIndex) = true := by
  decide +kernel

private theorem node2943 : checkNode (2943 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock091 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2912 + i.val)) = true := by
  fin_cases i
  · exact node2912
  · exact node2913
  · exact node2914
  · exact node2915
  · exact node2916
  · exact node2917
  · exact node2918
  · exact node2919
  · exact node2920
  · exact node2921
  · exact node2922
  · exact node2923
  · exact node2924
  · exact node2925
  · exact node2926
  · exact node2927
  · exact node2928
  · exact node2929
  · exact node2930
  · exact node2931
  · exact node2932
  · exact node2933
  · exact node2934
  · exact node2935
  · exact node2936
  · exact node2937
  · exact node2938
  · exact node2939
  · exact node2940
  · exact node2941
  · exact node2942
  · exact node2943

end Brent.Paper2.JetCertificate
