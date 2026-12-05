import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3168,3200). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3168 : checkNode (3168 : NodeIndex) = true := by
  decide +kernel

private theorem node3169 : checkNode (3169 : NodeIndex) = true := by
  decide +kernel

private theorem node3170 : checkNode (3170 : NodeIndex) = true := by
  decide +kernel

private theorem node3171 : checkNode (3171 : NodeIndex) = true := by
  decide +kernel

private theorem node3172 : checkNode (3172 : NodeIndex) = true := by
  decide +kernel

private theorem node3173 : checkNode (3173 : NodeIndex) = true := by
  decide +kernel

private theorem node3174 : checkNode (3174 : NodeIndex) = true := by
  decide +kernel

private theorem node3175 : checkNode (3175 : NodeIndex) = true := by
  decide +kernel

private theorem node3176 : checkNode (3176 : NodeIndex) = true := by
  decide +kernel

private theorem node3177 : checkNode (3177 : NodeIndex) = true := by
  decide +kernel

private theorem node3178 : checkNode (3178 : NodeIndex) = true := by
  decide +kernel

private theorem node3179 : checkNode (3179 : NodeIndex) = true := by
  decide +kernel

private theorem node3180 : checkNode (3180 : NodeIndex) = true := by
  decide +kernel

private theorem node3181 : checkNode (3181 : NodeIndex) = true := by
  decide +kernel

private theorem node3182 : checkNode (3182 : NodeIndex) = true := by
  decide +kernel

private theorem node3183 : checkNode (3183 : NodeIndex) = true := by
  decide +kernel

private theorem node3184 : checkNode (3184 : NodeIndex) = true := by
  decide +kernel

private theorem node3185 : checkNode (3185 : NodeIndex) = true := by
  decide +kernel

private theorem node3186 : checkNode (3186 : NodeIndex) = true := by
  decide +kernel

private theorem node3187 : checkNode (3187 : NodeIndex) = true := by
  decide +kernel

private theorem node3188 : checkNode (3188 : NodeIndex) = true := by
  decide +kernel

private theorem node3189 : checkNode (3189 : NodeIndex) = true := by
  decide +kernel

private theorem node3190 : checkNode (3190 : NodeIndex) = true := by
  decide +kernel

private theorem node3191 : checkNode (3191 : NodeIndex) = true := by
  decide +kernel

private theorem node3192 : checkNode (3192 : NodeIndex) = true := by
  decide +kernel

private theorem node3193 : checkNode (3193 : NodeIndex) = true := by
  decide +kernel

private theorem node3194 : checkNode (3194 : NodeIndex) = true := by
  decide +kernel

private theorem node3195 : checkNode (3195 : NodeIndex) = true := by
  decide +kernel

private theorem node3196 : checkNode (3196 : NodeIndex) = true := by
  decide +kernel

private theorem node3197 : checkNode (3197 : NodeIndex) = true := by
  decide +kernel

private theorem node3198 : checkNode (3198 : NodeIndex) = true := by
  decide +kernel

private theorem node3199 : checkNode (3199 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock099 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3168 + i.val)) = true := by
  fin_cases i
  · exact node3168
  · exact node3169
  · exact node3170
  · exact node3171
  · exact node3172
  · exact node3173
  · exact node3174
  · exact node3175
  · exact node3176
  · exact node3177
  · exact node3178
  · exact node3179
  · exact node3180
  · exact node3181
  · exact node3182
  · exact node3183
  · exact node3184
  · exact node3185
  · exact node3186
  · exact node3187
  · exact node3188
  · exact node3189
  · exact node3190
  · exact node3191
  · exact node3192
  · exact node3193
  · exact node3194
  · exact node3195
  · exact node3196
  · exact node3197
  · exact node3198
  · exact node3199

end Brent.Paper2.JetCertificate
