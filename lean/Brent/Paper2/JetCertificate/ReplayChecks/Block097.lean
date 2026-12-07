import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3104,3136). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3104 : checkNode (3104 : NodeIndex) = true := by
  decide +kernel

private theorem node3105 : checkNode (3105 : NodeIndex) = true := by
  decide +kernel

private theorem node3106 : checkNode (3106 : NodeIndex) = true := by
  decide +kernel

private theorem node3107 : checkNode (3107 : NodeIndex) = true := by
  decide +kernel

private theorem node3108 : checkNode (3108 : NodeIndex) = true := by
  decide +kernel

private theorem node3109 : checkNode (3109 : NodeIndex) = true := by
  decide +kernel

private theorem node3110 : checkNode (3110 : NodeIndex) = true := by
  decide +kernel

private theorem node3111 : checkNode (3111 : NodeIndex) = true := by
  decide +kernel

private theorem node3112 : checkNode (3112 : NodeIndex) = true := by
  decide +kernel

private theorem node3113 : checkNode (3113 : NodeIndex) = true := by
  decide +kernel

private theorem node3114 : checkNode (3114 : NodeIndex) = true := by
  decide +kernel

private theorem node3115 : checkNode (3115 : NodeIndex) = true := by
  decide +kernel

private theorem node3116 : checkNode (3116 : NodeIndex) = true := by
  decide +kernel

private theorem node3117 : checkNode (3117 : NodeIndex) = true := by
  decide +kernel

private theorem node3118 : checkNode (3118 : NodeIndex) = true := by
  decide +kernel

private theorem node3119 : checkNode (3119 : NodeIndex) = true := by
  decide +kernel

private theorem node3120 : checkNode (3120 : NodeIndex) = true := by
  decide +kernel

private theorem node3121 : checkNode (3121 : NodeIndex) = true := by
  decide +kernel

private theorem node3122 : checkNode (3122 : NodeIndex) = true := by
  decide +kernel

private theorem node3123 : checkNode (3123 : NodeIndex) = true := by
  decide +kernel

private theorem node3124 : checkNode (3124 : NodeIndex) = true := by
  decide +kernel

private theorem node3125 : checkNode (3125 : NodeIndex) = true := by
  decide +kernel

private theorem node3126 : checkNode (3126 : NodeIndex) = true := by
  decide +kernel

private theorem node3127 : checkNode (3127 : NodeIndex) = true := by
  decide +kernel

private theorem node3128 : checkNode (3128 : NodeIndex) = true := by
  decide +kernel

private theorem node3129 : checkNode (3129 : NodeIndex) = true := by
  decide +kernel

private theorem node3130 : checkNode (3130 : NodeIndex) = true := by
  decide +kernel

private theorem node3131 : checkNode (3131 : NodeIndex) = true := by
  decide +kernel

private theorem node3132 : checkNode (3132 : NodeIndex) = true := by
  decide +kernel

private theorem node3133 : checkNode (3133 : NodeIndex) = true := by
  decide +kernel

private theorem node3134 : checkNode (3134 : NodeIndex) = true := by
  decide +kernel

private theorem node3135 : checkNode (3135 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock097 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3104 + i.val)) = true := by
  fin_cases i
  · exact node3104
  · exact node3105
  · exact node3106
  · exact node3107
  · exact node3108
  · exact node3109
  · exact node3110
  · exact node3111
  · exact node3112
  · exact node3113
  · exact node3114
  · exact node3115
  · exact node3116
  · exact node3117
  · exact node3118
  · exact node3119
  · exact node3120
  · exact node3121
  · exact node3122
  · exact node3123
  · exact node3124
  · exact node3125
  · exact node3126
  · exact node3127
  · exact node3128
  · exact node3129
  · exact node3130
  · exact node3131
  · exact node3132
  · exact node3133
  · exact node3134
  · exact node3135

end Brent.Paper2.JetCertificate
