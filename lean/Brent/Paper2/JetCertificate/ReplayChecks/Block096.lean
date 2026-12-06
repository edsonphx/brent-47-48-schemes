import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3072,3104). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3072 : checkNode (3072 : NodeIndex) = true := by
  decide +kernel

private theorem node3073 : checkNode (3073 : NodeIndex) = true := by
  decide +kernel

private theorem node3074 : checkNode (3074 : NodeIndex) = true := by
  decide +kernel

private theorem node3075 : checkNode (3075 : NodeIndex) = true := by
  decide +kernel

private theorem node3076 : checkNode (3076 : NodeIndex) = true := by
  decide +kernel

private theorem node3077 : checkNode (3077 : NodeIndex) = true := by
  decide +kernel

private theorem node3078 : checkNode (3078 : NodeIndex) = true := by
  decide +kernel

private theorem node3079 : checkNode (3079 : NodeIndex) = true := by
  decide +kernel

private theorem node3080 : checkNode (3080 : NodeIndex) = true := by
  decide +kernel

private theorem node3081 : checkNode (3081 : NodeIndex) = true := by
  decide +kernel

private theorem node3082 : checkNode (3082 : NodeIndex) = true := by
  decide +kernel

private theorem node3083 : checkNode (3083 : NodeIndex) = true := by
  decide +kernel

private theorem node3084 : checkNode (3084 : NodeIndex) = true := by
  decide +kernel

private theorem node3085 : checkNode (3085 : NodeIndex) = true := by
  decide +kernel

private theorem node3086 : checkNode (3086 : NodeIndex) = true := by
  decide +kernel

private theorem node3087 : checkNode (3087 : NodeIndex) = true := by
  decide +kernel

private theorem node3088 : checkNode (3088 : NodeIndex) = true := by
  decide +kernel

private theorem node3089 : checkNode (3089 : NodeIndex) = true := by
  decide +kernel

private theorem node3090 : checkNode (3090 : NodeIndex) = true := by
  decide +kernel

private theorem node3091 : checkNode (3091 : NodeIndex) = true := by
  decide +kernel

private theorem node3092 : checkNode (3092 : NodeIndex) = true := by
  decide +kernel

private theorem node3093 : checkNode (3093 : NodeIndex) = true := by
  decide +kernel

private theorem node3094 : checkNode (3094 : NodeIndex) = true := by
  decide +kernel

private theorem node3095 : checkNode (3095 : NodeIndex) = true := by
  decide +kernel

private theorem node3096 : checkNode (3096 : NodeIndex) = true := by
  decide +kernel

private theorem node3097 : checkNode (3097 : NodeIndex) = true := by
  decide +kernel

private theorem node3098 : checkNode (3098 : NodeIndex) = true := by
  decide +kernel

private theorem node3099 : checkNode (3099 : NodeIndex) = true := by
  decide +kernel

private theorem node3100 : checkNode (3100 : NodeIndex) = true := by
  decide +kernel

private theorem node3101 : checkNode (3101 : NodeIndex) = true := by
  decide +kernel

private theorem node3102 : checkNode (3102 : NodeIndex) = true := by
  decide +kernel

private theorem node3103 : checkNode (3103 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock096 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3072 + i.val)) = true := by
  fin_cases i
  · exact node3072
  · exact node3073
  · exact node3074
  · exact node3075
  · exact node3076
  · exact node3077
  · exact node3078
  · exact node3079
  · exact node3080
  · exact node3081
  · exact node3082
  · exact node3083
  · exact node3084
  · exact node3085
  · exact node3086
  · exact node3087
  · exact node3088
  · exact node3089
  · exact node3090
  · exact node3091
  · exact node3092
  · exact node3093
  · exact node3094
  · exact node3095
  · exact node3096
  · exact node3097
  · exact node3098
  · exact node3099
  · exact node3100
  · exact node3101
  · exact node3102
  · exact node3103

end Brent.Paper2.JetCertificate
