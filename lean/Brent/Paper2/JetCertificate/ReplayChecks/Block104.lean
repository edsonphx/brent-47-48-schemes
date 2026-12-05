import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3328,3360). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3328 : checkNode (3328 : NodeIndex) = true := by
  decide +kernel

private theorem node3329 : checkNode (3329 : NodeIndex) = true := by
  decide +kernel

private theorem node3330 : checkNode (3330 : NodeIndex) = true := by
  decide +kernel

private theorem node3331 : checkNode (3331 : NodeIndex) = true := by
  decide +kernel

private theorem node3332 : checkNode (3332 : NodeIndex) = true := by
  decide +kernel

private theorem node3333 : checkNode (3333 : NodeIndex) = true := by
  decide +kernel

private theorem node3334 : checkNode (3334 : NodeIndex) = true := by
  decide +kernel

private theorem node3335 : checkNode (3335 : NodeIndex) = true := by
  decide +kernel

private theorem node3336 : checkNode (3336 : NodeIndex) = true := by
  decide +kernel

private theorem node3337 : checkNode (3337 : NodeIndex) = true := by
  decide +kernel

private theorem node3338 : checkNode (3338 : NodeIndex) = true := by
  decide +kernel

private theorem node3339 : checkNode (3339 : NodeIndex) = true := by
  decide +kernel

private theorem node3340 : checkNode (3340 : NodeIndex) = true := by
  decide +kernel

private theorem node3341 : checkNode (3341 : NodeIndex) = true := by
  decide +kernel

private theorem node3342 : checkNode (3342 : NodeIndex) = true := by
  decide +kernel

private theorem node3343 : checkNode (3343 : NodeIndex) = true := by
  decide +kernel

private theorem node3344 : checkNode (3344 : NodeIndex) = true := by
  decide +kernel

private theorem node3345 : checkNode (3345 : NodeIndex) = true := by
  decide +kernel

private theorem node3346 : checkNode (3346 : NodeIndex) = true := by
  decide +kernel

private theorem node3347 : checkNode (3347 : NodeIndex) = true := by
  decide +kernel

private theorem node3348 : checkNode (3348 : NodeIndex) = true := by
  decide +kernel

private theorem node3349 : checkNode (3349 : NodeIndex) = true := by
  decide +kernel

private theorem node3350 : checkNode (3350 : NodeIndex) = true := by
  decide +kernel

private theorem node3351 : checkNode (3351 : NodeIndex) = true := by
  decide +kernel

private theorem node3352 : checkNode (3352 : NodeIndex) = true := by
  decide +kernel

private theorem node3353 : checkNode (3353 : NodeIndex) = true := by
  decide +kernel

private theorem node3354 : checkNode (3354 : NodeIndex) = true := by
  decide +kernel

private theorem node3355 : checkNode (3355 : NodeIndex) = true := by
  decide +kernel

private theorem node3356 : checkNode (3356 : NodeIndex) = true := by
  decide +kernel

private theorem node3357 : checkNode (3357 : NodeIndex) = true := by
  decide +kernel

private theorem node3358 : checkNode (3358 : NodeIndex) = true := by
  decide +kernel

private theorem node3359 : checkNode (3359 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock104 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3328 + i.val)) = true := by
  fin_cases i
  · exact node3328
  · exact node3329
  · exact node3330
  · exact node3331
  · exact node3332
  · exact node3333
  · exact node3334
  · exact node3335
  · exact node3336
  · exact node3337
  · exact node3338
  · exact node3339
  · exact node3340
  · exact node3341
  · exact node3342
  · exact node3343
  · exact node3344
  · exact node3345
  · exact node3346
  · exact node3347
  · exact node3348
  · exact node3349
  · exact node3350
  · exact node3351
  · exact node3352
  · exact node3353
  · exact node3354
  · exact node3355
  · exact node3356
  · exact node3357
  · exact node3358
  · exact node3359

end Brent.Paper2.JetCertificate
