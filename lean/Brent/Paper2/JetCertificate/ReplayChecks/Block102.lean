import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3264,3296). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3264 : checkNode (3264 : NodeIndex) = true := by
  decide +kernel

private theorem node3265 : checkNode (3265 : NodeIndex) = true := by
  decide +kernel

private theorem node3266 : checkNode (3266 : NodeIndex) = true := by
  decide +kernel

private theorem node3267 : checkNode (3267 : NodeIndex) = true := by
  decide +kernel

private theorem node3268 : checkNode (3268 : NodeIndex) = true := by
  decide +kernel

private theorem node3269 : checkNode (3269 : NodeIndex) = true := by
  decide +kernel

private theorem node3270 : checkNode (3270 : NodeIndex) = true := by
  decide +kernel

private theorem node3271 : checkNode (3271 : NodeIndex) = true := by
  decide +kernel

private theorem node3272 : checkNode (3272 : NodeIndex) = true := by
  decide +kernel

private theorem node3273 : checkNode (3273 : NodeIndex) = true := by
  decide +kernel

private theorem node3274 : checkNode (3274 : NodeIndex) = true := by
  decide +kernel

private theorem node3275 : checkNode (3275 : NodeIndex) = true := by
  decide +kernel

private theorem node3276 : checkNode (3276 : NodeIndex) = true := by
  decide +kernel

private theorem node3277 : checkNode (3277 : NodeIndex) = true := by
  decide +kernel

private theorem node3278 : checkNode (3278 : NodeIndex) = true := by
  decide +kernel

private theorem node3279 : checkNode (3279 : NodeIndex) = true := by
  decide +kernel

private theorem node3280 : checkNode (3280 : NodeIndex) = true := by
  decide +kernel

private theorem node3281 : checkNode (3281 : NodeIndex) = true := by
  decide +kernel

private theorem node3282 : checkNode (3282 : NodeIndex) = true := by
  decide +kernel

private theorem node3283 : checkNode (3283 : NodeIndex) = true := by
  decide +kernel

private theorem node3284 : checkNode (3284 : NodeIndex) = true := by
  decide +kernel

private theorem node3285 : checkNode (3285 : NodeIndex) = true := by
  decide +kernel

private theorem node3286 : checkNode (3286 : NodeIndex) = true := by
  decide +kernel

private theorem node3287 : checkNode (3287 : NodeIndex) = true := by
  decide +kernel

private theorem node3288 : checkNode (3288 : NodeIndex) = true := by
  decide +kernel

private theorem node3289 : checkNode (3289 : NodeIndex) = true := by
  decide +kernel

private theorem node3290 : checkNode (3290 : NodeIndex) = true := by
  decide +kernel

private theorem node3291 : checkNode (3291 : NodeIndex) = true := by
  decide +kernel

private theorem node3292 : checkNode (3292 : NodeIndex) = true := by
  decide +kernel

private theorem node3293 : checkNode (3293 : NodeIndex) = true := by
  decide +kernel

private theorem node3294 : checkNode (3294 : NodeIndex) = true := by
  decide +kernel

private theorem node3295 : checkNode (3295 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock102 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3264 + i.val)) = true := by
  fin_cases i
  · exact node3264
  · exact node3265
  · exact node3266
  · exact node3267
  · exact node3268
  · exact node3269
  · exact node3270
  · exact node3271
  · exact node3272
  · exact node3273
  · exact node3274
  · exact node3275
  · exact node3276
  · exact node3277
  · exact node3278
  · exact node3279
  · exact node3280
  · exact node3281
  · exact node3282
  · exact node3283
  · exact node3284
  · exact node3285
  · exact node3286
  · exact node3287
  · exact node3288
  · exact node3289
  · exact node3290
  · exact node3291
  · exact node3292
  · exact node3293
  · exact node3294
  · exact node3295

end Brent.Paper2.JetCertificate
