import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3232,3264). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3232 : checkNode (3232 : NodeIndex) = true := by
  decide +kernel

private theorem node3233 : checkNode (3233 : NodeIndex) = true := by
  decide +kernel

private theorem node3234 : checkNode (3234 : NodeIndex) = true := by
  decide +kernel

private theorem node3235 : checkNode (3235 : NodeIndex) = true := by
  decide +kernel

private theorem node3236 : checkNode (3236 : NodeIndex) = true := by
  decide +kernel

private theorem node3237 : checkNode (3237 : NodeIndex) = true := by
  decide +kernel

private theorem node3238 : checkNode (3238 : NodeIndex) = true := by
  decide +kernel

private theorem node3239 : checkNode (3239 : NodeIndex) = true := by
  decide +kernel

private theorem node3240 : checkNode (3240 : NodeIndex) = true := by
  decide +kernel

private theorem node3241 : checkNode (3241 : NodeIndex) = true := by
  decide +kernel

private theorem node3242 : checkNode (3242 : NodeIndex) = true := by
  decide +kernel

private theorem node3243 : checkNode (3243 : NodeIndex) = true := by
  decide +kernel

private theorem node3244 : checkNode (3244 : NodeIndex) = true := by
  decide +kernel

private theorem node3245 : checkNode (3245 : NodeIndex) = true := by
  decide +kernel

private theorem node3246 : checkNode (3246 : NodeIndex) = true := by
  decide +kernel

private theorem node3247 : checkNode (3247 : NodeIndex) = true := by
  decide +kernel

private theorem node3248 : checkNode (3248 : NodeIndex) = true := by
  decide +kernel

private theorem node3249 : checkNode (3249 : NodeIndex) = true := by
  decide +kernel

private theorem node3250 : checkNode (3250 : NodeIndex) = true := by
  decide +kernel

private theorem node3251 : checkNode (3251 : NodeIndex) = true := by
  decide +kernel

private theorem node3252 : checkNode (3252 : NodeIndex) = true := by
  decide +kernel

private theorem node3253 : checkNode (3253 : NodeIndex) = true := by
  decide +kernel

private theorem node3254 : checkNode (3254 : NodeIndex) = true := by
  decide +kernel

private theorem node3255 : checkNode (3255 : NodeIndex) = true := by
  decide +kernel

private theorem node3256 : checkNode (3256 : NodeIndex) = true := by
  decide +kernel

private theorem node3257 : checkNode (3257 : NodeIndex) = true := by
  decide +kernel

private theorem node3258 : checkNode (3258 : NodeIndex) = true := by
  decide +kernel

private theorem node3259 : checkNode (3259 : NodeIndex) = true := by
  decide +kernel

private theorem node3260 : checkNode (3260 : NodeIndex) = true := by
  decide +kernel

private theorem node3261 : checkNode (3261 : NodeIndex) = true := by
  decide +kernel

private theorem node3262 : checkNode (3262 : NodeIndex) = true := by
  decide +kernel

private theorem node3263 : checkNode (3263 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock101 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3232 + i.val)) = true := by
  fin_cases i
  · exact node3232
  · exact node3233
  · exact node3234
  · exact node3235
  · exact node3236
  · exact node3237
  · exact node3238
  · exact node3239
  · exact node3240
  · exact node3241
  · exact node3242
  · exact node3243
  · exact node3244
  · exact node3245
  · exact node3246
  · exact node3247
  · exact node3248
  · exact node3249
  · exact node3250
  · exact node3251
  · exact node3252
  · exact node3253
  · exact node3254
  · exact node3255
  · exact node3256
  · exact node3257
  · exact node3258
  · exact node3259
  · exact node3260
  · exact node3261
  · exact node3262
  · exact node3263

end Brent.Paper2.JetCertificate
