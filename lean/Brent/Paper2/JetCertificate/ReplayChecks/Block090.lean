import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2880,2912). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2880 : checkNode (2880 : NodeIndex) = true := by
  decide +kernel

private theorem node2881 : checkNode (2881 : NodeIndex) = true := by
  decide +kernel

private theorem node2882 : checkNode (2882 : NodeIndex) = true := by
  decide +kernel

private theorem node2883 : checkNode (2883 : NodeIndex) = true := by
  decide +kernel

private theorem node2884 : checkNode (2884 : NodeIndex) = true := by
  decide +kernel

private theorem node2885 : checkNode (2885 : NodeIndex) = true := by
  decide +kernel

private theorem node2886 : checkNode (2886 : NodeIndex) = true := by
  decide +kernel

private theorem node2887 : checkNode (2887 : NodeIndex) = true := by
  decide +kernel

private theorem node2888 : checkNode (2888 : NodeIndex) = true := by
  decide +kernel

private theorem node2889 : checkNode (2889 : NodeIndex) = true := by
  decide +kernel

private theorem node2890 : checkNode (2890 : NodeIndex) = true := by
  decide +kernel

private theorem node2891 : checkNode (2891 : NodeIndex) = true := by
  decide +kernel

private theorem node2892 : checkNode (2892 : NodeIndex) = true := by
  decide +kernel

private theorem node2893 : checkNode (2893 : NodeIndex) = true := by
  decide +kernel

private theorem node2894 : checkNode (2894 : NodeIndex) = true := by
  decide +kernel

private theorem node2895 : checkNode (2895 : NodeIndex) = true := by
  decide +kernel

private theorem node2896 : checkNode (2896 : NodeIndex) = true := by
  decide +kernel

private theorem node2897 : checkNode (2897 : NodeIndex) = true := by
  decide +kernel

private theorem node2898 : checkNode (2898 : NodeIndex) = true := by
  decide +kernel

private theorem node2899 : checkNode (2899 : NodeIndex) = true := by
  decide +kernel

private theorem node2900 : checkNode (2900 : NodeIndex) = true := by
  decide +kernel

private theorem node2901 : checkNode (2901 : NodeIndex) = true := by
  decide +kernel

private theorem node2902 : checkNode (2902 : NodeIndex) = true := by
  decide +kernel

private theorem node2903 : checkNode (2903 : NodeIndex) = true := by
  decide +kernel

private theorem node2904 : checkNode (2904 : NodeIndex) = true := by
  decide +kernel

private theorem node2905 : checkNode (2905 : NodeIndex) = true := by
  decide +kernel

private theorem node2906 : checkNode (2906 : NodeIndex) = true := by
  decide +kernel

private theorem node2907 : checkNode (2907 : NodeIndex) = true := by
  decide +kernel

private theorem node2908 : checkNode (2908 : NodeIndex) = true := by
  decide +kernel

private theorem node2909 : checkNode (2909 : NodeIndex) = true := by
  decide +kernel

private theorem node2910 : checkNode (2910 : NodeIndex) = true := by
  decide +kernel

private theorem node2911 : checkNode (2911 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock090 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2880 + i.val)) = true := by
  fin_cases i
  · exact node2880
  · exact node2881
  · exact node2882
  · exact node2883
  · exact node2884
  · exact node2885
  · exact node2886
  · exact node2887
  · exact node2888
  · exact node2889
  · exact node2890
  · exact node2891
  · exact node2892
  · exact node2893
  · exact node2894
  · exact node2895
  · exact node2896
  · exact node2897
  · exact node2898
  · exact node2899
  · exact node2900
  · exact node2901
  · exact node2902
  · exact node2903
  · exact node2904
  · exact node2905
  · exact node2906
  · exact node2907
  · exact node2908
  · exact node2909
  · exact node2910
  · exact node2911

end Brent.Paper2.JetCertificate
