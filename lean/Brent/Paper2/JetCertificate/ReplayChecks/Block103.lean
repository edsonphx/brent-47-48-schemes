import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3296,3328). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3296 : checkNode (3296 : NodeIndex) = true := by
  decide +kernel

private theorem node3297 : checkNode (3297 : NodeIndex) = true := by
  decide +kernel

private theorem node3298 : checkNode (3298 : NodeIndex) = true := by
  decide +kernel

private theorem node3299 : checkNode (3299 : NodeIndex) = true := by
  decide +kernel

private theorem node3300 : checkNode (3300 : NodeIndex) = true := by
  decide +kernel

private theorem node3301 : checkNode (3301 : NodeIndex) = true := by
  decide +kernel

private theorem node3302 : checkNode (3302 : NodeIndex) = true := by
  decide +kernel

private theorem node3303 : checkNode (3303 : NodeIndex) = true := by
  decide +kernel

private theorem node3304 : checkNode (3304 : NodeIndex) = true := by
  decide +kernel

private theorem node3305 : checkNode (3305 : NodeIndex) = true := by
  decide +kernel

private theorem node3306 : checkNode (3306 : NodeIndex) = true := by
  decide +kernel

private theorem node3307 : checkNode (3307 : NodeIndex) = true := by
  decide +kernel

private theorem node3308 : checkNode (3308 : NodeIndex) = true := by
  decide +kernel

private theorem node3309 : checkNode (3309 : NodeIndex) = true := by
  decide +kernel

private theorem node3310 : checkNode (3310 : NodeIndex) = true := by
  decide +kernel

private theorem node3311 : checkNode (3311 : NodeIndex) = true := by
  decide +kernel

private theorem node3312 : checkNode (3312 : NodeIndex) = true := by
  decide +kernel

private theorem node3313 : checkNode (3313 : NodeIndex) = true := by
  decide +kernel

private theorem node3314 : checkNode (3314 : NodeIndex) = true := by
  decide +kernel

private theorem node3315 : checkNode (3315 : NodeIndex) = true := by
  decide +kernel

private theorem node3316 : checkNode (3316 : NodeIndex) = true := by
  decide +kernel

private theorem node3317 : checkNode (3317 : NodeIndex) = true := by
  decide +kernel

private theorem node3318 : checkNode (3318 : NodeIndex) = true := by
  decide +kernel

private theorem node3319 : checkNode (3319 : NodeIndex) = true := by
  decide +kernel

private theorem node3320 : checkNode (3320 : NodeIndex) = true := by
  decide +kernel

private theorem node3321 : checkNode (3321 : NodeIndex) = true := by
  decide +kernel

private theorem node3322 : checkNode (3322 : NodeIndex) = true := by
  decide +kernel

private theorem node3323 : checkNode (3323 : NodeIndex) = true := by
  decide +kernel

private theorem node3324 : checkNode (3324 : NodeIndex) = true := by
  decide +kernel

private theorem node3325 : checkNode (3325 : NodeIndex) = true := by
  decide +kernel

private theorem node3326 : checkNode (3326 : NodeIndex) = true := by
  decide +kernel

private theorem node3327 : checkNode (3327 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock103 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3296 + i.val)) = true := by
  fin_cases i
  · exact node3296
  · exact node3297
  · exact node3298
  · exact node3299
  · exact node3300
  · exact node3301
  · exact node3302
  · exact node3303
  · exact node3304
  · exact node3305
  · exact node3306
  · exact node3307
  · exact node3308
  · exact node3309
  · exact node3310
  · exact node3311
  · exact node3312
  · exact node3313
  · exact node3314
  · exact node3315
  · exact node3316
  · exact node3317
  · exact node3318
  · exact node3319
  · exact node3320
  · exact node3321
  · exact node3322
  · exact node3323
  · exact node3324
  · exact node3325
  · exact node3326
  · exact node3327

end Brent.Paper2.JetCertificate
