import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3360,3392). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3360 : checkNode (3360 : NodeIndex) = true := by
  decide +kernel

private theorem node3361 : checkNode (3361 : NodeIndex) = true := by
  decide +kernel

private theorem node3362 : checkNode (3362 : NodeIndex) = true := by
  decide +kernel

private theorem node3363 : checkNode (3363 : NodeIndex) = true := by
  decide +kernel

private theorem node3364 : checkNode (3364 : NodeIndex) = true := by
  decide +kernel

private theorem node3365 : checkNode (3365 : NodeIndex) = true := by
  decide +kernel

private theorem node3366 : checkNode (3366 : NodeIndex) = true := by
  decide +kernel

private theorem node3367 : checkNode (3367 : NodeIndex) = true := by
  decide +kernel

private theorem node3368 : checkNode (3368 : NodeIndex) = true := by
  decide +kernel

private theorem node3369 : checkNode (3369 : NodeIndex) = true := by
  decide +kernel

private theorem node3370 : checkNode (3370 : NodeIndex) = true := by
  decide +kernel

private theorem node3371 : checkNode (3371 : NodeIndex) = true := by
  decide +kernel

private theorem node3372 : checkNode (3372 : NodeIndex) = true := by
  decide +kernel

private theorem node3373 : checkNode (3373 : NodeIndex) = true := by
  decide +kernel

private theorem node3374 : checkNode (3374 : NodeIndex) = true := by
  decide +kernel

private theorem node3375 : checkNode (3375 : NodeIndex) = true := by
  decide +kernel

private theorem node3376 : checkNode (3376 : NodeIndex) = true := by
  decide +kernel

private theorem node3377 : checkNode (3377 : NodeIndex) = true := by
  decide +kernel

private theorem node3378 : checkNode (3378 : NodeIndex) = true := by
  decide +kernel

private theorem node3379 : checkNode (3379 : NodeIndex) = true := by
  decide +kernel

private theorem node3380 : checkNode (3380 : NodeIndex) = true := by
  decide +kernel

private theorem node3381 : checkNode (3381 : NodeIndex) = true := by
  decide +kernel

private theorem node3382 : checkNode (3382 : NodeIndex) = true := by
  decide +kernel

private theorem node3383 : checkNode (3383 : NodeIndex) = true := by
  decide +kernel

private theorem node3384 : checkNode (3384 : NodeIndex) = true := by
  decide +kernel

private theorem node3385 : checkNode (3385 : NodeIndex) = true := by
  decide +kernel

private theorem node3386 : checkNode (3386 : NodeIndex) = true := by
  decide +kernel

private theorem node3387 : checkNode (3387 : NodeIndex) = true := by
  decide +kernel

private theorem node3388 : checkNode (3388 : NodeIndex) = true := by
  decide +kernel

private theorem node3389 : checkNode (3389 : NodeIndex) = true := by
  decide +kernel

private theorem node3390 : checkNode (3390 : NodeIndex) = true := by
  decide +kernel

private theorem node3391 : checkNode (3391 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock105 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3360 + i.val)) = true := by
  fin_cases i
  · exact node3360
  · exact node3361
  · exact node3362
  · exact node3363
  · exact node3364
  · exact node3365
  · exact node3366
  · exact node3367
  · exact node3368
  · exact node3369
  · exact node3370
  · exact node3371
  · exact node3372
  · exact node3373
  · exact node3374
  · exact node3375
  · exact node3376
  · exact node3377
  · exact node3378
  · exact node3379
  · exact node3380
  · exact node3381
  · exact node3382
  · exact node3383
  · exact node3384
  · exact node3385
  · exact node3386
  · exact node3387
  · exact node3388
  · exact node3389
  · exact node3390
  · exact node3391

end Brent.Paper2.JetCertificate
