import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2944,2976). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2944 : checkNode (2944 : NodeIndex) = true := by
  decide +kernel

private theorem node2945 : checkNode (2945 : NodeIndex) = true := by
  decide +kernel

private theorem node2946 : checkNode (2946 : NodeIndex) = true := by
  decide +kernel

private theorem node2947 : checkNode (2947 : NodeIndex) = true := by
  decide +kernel

private theorem node2948 : checkNode (2948 : NodeIndex) = true := by
  decide +kernel

private theorem node2949 : checkNode (2949 : NodeIndex) = true := by
  decide +kernel

private theorem node2950 : checkNode (2950 : NodeIndex) = true := by
  decide +kernel

private theorem node2951 : checkNode (2951 : NodeIndex) = true := by
  decide +kernel

private theorem node2952 : checkNode (2952 : NodeIndex) = true := by
  decide +kernel

private theorem node2953 : checkNode (2953 : NodeIndex) = true := by
  decide +kernel

private theorem node2954 : checkNode (2954 : NodeIndex) = true := by
  decide +kernel

private theorem node2955 : checkNode (2955 : NodeIndex) = true := by
  decide +kernel

private theorem node2956 : checkNode (2956 : NodeIndex) = true := by
  decide +kernel

private theorem node2957 : checkNode (2957 : NodeIndex) = true := by
  decide +kernel

private theorem node2958 : checkNode (2958 : NodeIndex) = true := by
  decide +kernel

private theorem node2959 : checkNode (2959 : NodeIndex) = true := by
  decide +kernel

private theorem node2960 : checkNode (2960 : NodeIndex) = true := by
  decide +kernel

private theorem node2961 : checkNode (2961 : NodeIndex) = true := by
  decide +kernel

private theorem node2962 : checkNode (2962 : NodeIndex) = true := by
  decide +kernel

private theorem node2963 : checkNode (2963 : NodeIndex) = true := by
  decide +kernel

private theorem node2964 : checkNode (2964 : NodeIndex) = true := by
  decide +kernel

private theorem node2965 : checkNode (2965 : NodeIndex) = true := by
  decide +kernel

private theorem node2966 : checkNode (2966 : NodeIndex) = true := by
  decide +kernel

private theorem node2967 : checkNode (2967 : NodeIndex) = true := by
  decide +kernel

private theorem node2968 : checkNode (2968 : NodeIndex) = true := by
  decide +kernel

private theorem node2969 : checkNode (2969 : NodeIndex) = true := by
  decide +kernel

private theorem node2970 : checkNode (2970 : NodeIndex) = true := by
  decide +kernel

private theorem node2971 : checkNode (2971 : NodeIndex) = true := by
  decide +kernel

private theorem node2972 : checkNode (2972 : NodeIndex) = true := by
  decide +kernel

private theorem node2973 : checkNode (2973 : NodeIndex) = true := by
  decide +kernel

private theorem node2974 : checkNode (2974 : NodeIndex) = true := by
  decide +kernel

private theorem node2975 : checkNode (2975 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock092 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2944 + i.val)) = true := by
  fin_cases i
  · exact node2944
  · exact node2945
  · exact node2946
  · exact node2947
  · exact node2948
  · exact node2949
  · exact node2950
  · exact node2951
  · exact node2952
  · exact node2953
  · exact node2954
  · exact node2955
  · exact node2956
  · exact node2957
  · exact node2958
  · exact node2959
  · exact node2960
  · exact node2961
  · exact node2962
  · exact node2963
  · exact node2964
  · exact node2965
  · exact node2966
  · exact node2967
  · exact node2968
  · exact node2969
  · exact node2970
  · exact node2971
  · exact node2972
  · exact node2973
  · exact node2974
  · exact node2975

end Brent.Paper2.JetCertificate
