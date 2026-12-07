import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3136,3168). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3136 : checkNode (3136 : NodeIndex) = true := by
  decide +kernel

private theorem node3137 : checkNode (3137 : NodeIndex) = true := by
  decide +kernel

private theorem node3138 : checkNode (3138 : NodeIndex) = true := by
  decide +kernel

private theorem node3139 : checkNode (3139 : NodeIndex) = true := by
  decide +kernel

private theorem node3140 : checkNode (3140 : NodeIndex) = true := by
  decide +kernel

private theorem node3141 : checkNode (3141 : NodeIndex) = true := by
  decide +kernel

private theorem node3142 : checkNode (3142 : NodeIndex) = true := by
  decide +kernel

private theorem node3143 : checkNode (3143 : NodeIndex) = true := by
  decide +kernel

private theorem node3144 : checkNode (3144 : NodeIndex) = true := by
  decide +kernel

private theorem node3145 : checkNode (3145 : NodeIndex) = true := by
  decide +kernel

private theorem node3146 : checkNode (3146 : NodeIndex) = true := by
  decide +kernel

private theorem node3147 : checkNode (3147 : NodeIndex) = true := by
  decide +kernel

private theorem node3148 : checkNode (3148 : NodeIndex) = true := by
  decide +kernel

private theorem node3149 : checkNode (3149 : NodeIndex) = true := by
  decide +kernel

private theorem node3150 : checkNode (3150 : NodeIndex) = true := by
  decide +kernel

private theorem node3151 : checkNode (3151 : NodeIndex) = true := by
  decide +kernel

private theorem node3152 : checkNode (3152 : NodeIndex) = true := by
  decide +kernel

private theorem node3153 : checkNode (3153 : NodeIndex) = true := by
  decide +kernel

private theorem node3154 : checkNode (3154 : NodeIndex) = true := by
  decide +kernel

private theorem node3155 : checkNode (3155 : NodeIndex) = true := by
  decide +kernel

private theorem node3156 : checkNode (3156 : NodeIndex) = true := by
  decide +kernel

private theorem node3157 : checkNode (3157 : NodeIndex) = true := by
  decide +kernel

private theorem node3158 : checkNode (3158 : NodeIndex) = true := by
  decide +kernel

private theorem node3159 : checkNode (3159 : NodeIndex) = true := by
  decide +kernel

private theorem node3160 : checkNode (3160 : NodeIndex) = true := by
  decide +kernel

private theorem node3161 : checkNode (3161 : NodeIndex) = true := by
  decide +kernel

private theorem node3162 : checkNode (3162 : NodeIndex) = true := by
  decide +kernel

private theorem node3163 : checkNode (3163 : NodeIndex) = true := by
  decide +kernel

private theorem node3164 : checkNode (3164 : NodeIndex) = true := by
  decide +kernel

private theorem node3165 : checkNode (3165 : NodeIndex) = true := by
  decide +kernel

private theorem node3166 : checkNode (3166 : NodeIndex) = true := by
  decide +kernel

private theorem node3167 : checkNode (3167 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock098 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3136 + i.val)) = true := by
  fin_cases i
  · exact node3136
  · exact node3137
  · exact node3138
  · exact node3139
  · exact node3140
  · exact node3141
  · exact node3142
  · exact node3143
  · exact node3144
  · exact node3145
  · exact node3146
  · exact node3147
  · exact node3148
  · exact node3149
  · exact node3150
  · exact node3151
  · exact node3152
  · exact node3153
  · exact node3154
  · exact node3155
  · exact node3156
  · exact node3157
  · exact node3158
  · exact node3159
  · exact node3160
  · exact node3161
  · exact node3162
  · exact node3163
  · exact node3164
  · exact node3165
  · exact node3166
  · exact node3167

end Brent.Paper2.JetCertificate
