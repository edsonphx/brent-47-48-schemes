import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3200,3232). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3200 : checkNode (3200 : NodeIndex) = true := by
  decide +kernel

private theorem node3201 : checkNode (3201 : NodeIndex) = true := by
  decide +kernel

private theorem node3202 : checkNode (3202 : NodeIndex) = true := by
  decide +kernel

private theorem node3203 : checkNode (3203 : NodeIndex) = true := by
  decide +kernel

private theorem node3204 : checkNode (3204 : NodeIndex) = true := by
  decide +kernel

private theorem node3205 : checkNode (3205 : NodeIndex) = true := by
  decide +kernel

private theorem node3206 : checkNode (3206 : NodeIndex) = true := by
  decide +kernel

private theorem node3207 : checkNode (3207 : NodeIndex) = true := by
  decide +kernel

private theorem node3208 : checkNode (3208 : NodeIndex) = true := by
  decide +kernel

private theorem node3209 : checkNode (3209 : NodeIndex) = true := by
  decide +kernel

private theorem node3210 : checkNode (3210 : NodeIndex) = true := by
  decide +kernel

private theorem node3211 : checkNode (3211 : NodeIndex) = true := by
  decide +kernel

private theorem node3212 : checkNode (3212 : NodeIndex) = true := by
  decide +kernel

private theorem node3213 : checkNode (3213 : NodeIndex) = true := by
  decide +kernel

private theorem node3214 : checkNode (3214 : NodeIndex) = true := by
  decide +kernel

private theorem node3215 : checkNode (3215 : NodeIndex) = true := by
  decide +kernel

private theorem node3216 : checkNode (3216 : NodeIndex) = true := by
  decide +kernel

private theorem node3217 : checkNode (3217 : NodeIndex) = true := by
  decide +kernel

private theorem node3218 : checkNode (3218 : NodeIndex) = true := by
  decide +kernel

private theorem node3219 : checkNode (3219 : NodeIndex) = true := by
  decide +kernel

private theorem node3220 : checkNode (3220 : NodeIndex) = true := by
  decide +kernel

private theorem node3221 : checkNode (3221 : NodeIndex) = true := by
  decide +kernel

private theorem node3222 : checkNode (3222 : NodeIndex) = true := by
  decide +kernel

private theorem node3223 : checkNode (3223 : NodeIndex) = true := by
  decide +kernel

private theorem node3224 : checkNode (3224 : NodeIndex) = true := by
  decide +kernel

private theorem node3225 : checkNode (3225 : NodeIndex) = true := by
  decide +kernel

private theorem node3226 : checkNode (3226 : NodeIndex) = true := by
  decide +kernel

private theorem node3227 : checkNode (3227 : NodeIndex) = true := by
  decide +kernel

private theorem node3228 : checkNode (3228 : NodeIndex) = true := by
  decide +kernel

private theorem node3229 : checkNode (3229 : NodeIndex) = true := by
  decide +kernel

private theorem node3230 : checkNode (3230 : NodeIndex) = true := by
  decide +kernel

private theorem node3231 : checkNode (3231 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock100 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3200 + i.val)) = true := by
  fin_cases i
  · exact node3200
  · exact node3201
  · exact node3202
  · exact node3203
  · exact node3204
  · exact node3205
  · exact node3206
  · exact node3207
  · exact node3208
  · exact node3209
  · exact node3210
  · exact node3211
  · exact node3212
  · exact node3213
  · exact node3214
  · exact node3215
  · exact node3216
  · exact node3217
  · exact node3218
  · exact node3219
  · exact node3220
  · exact node3221
  · exact node3222
  · exact node3223
  · exact node3224
  · exact node3225
  · exact node3226
  · exact node3227
  · exact node3228
  · exact node3229
  · exact node3230
  · exact node3231

end Brent.Paper2.JetCertificate
