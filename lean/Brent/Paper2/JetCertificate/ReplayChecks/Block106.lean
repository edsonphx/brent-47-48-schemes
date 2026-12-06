import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3392,3424). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3392 : checkNode (3392 : NodeIndex) = true := by
  decide +kernel

private theorem node3393 : checkNode (3393 : NodeIndex) = true := by
  decide +kernel

private theorem node3394 : checkNode (3394 : NodeIndex) = true := by
  decide +kernel

private theorem node3395 : checkNode (3395 : NodeIndex) = true := by
  decide +kernel

private theorem node3396 : checkNode (3396 : NodeIndex) = true := by
  decide +kernel

private theorem node3397 : checkNode (3397 : NodeIndex) = true := by
  decide +kernel

private theorem node3398 : checkNode (3398 : NodeIndex) = true := by
  decide +kernel

private theorem node3399 : checkNode (3399 : NodeIndex) = true := by
  decide +kernel

private theorem node3400 : checkNode (3400 : NodeIndex) = true := by
  decide +kernel

private theorem node3401 : checkNode (3401 : NodeIndex) = true := by
  decide +kernel

private theorem node3402 : checkNode (3402 : NodeIndex) = true := by
  decide +kernel

private theorem node3403 : checkNode (3403 : NodeIndex) = true := by
  decide +kernel

private theorem node3404 : checkNode (3404 : NodeIndex) = true := by
  decide +kernel

private theorem node3405 : checkNode (3405 : NodeIndex) = true := by
  decide +kernel

private theorem node3406 : checkNode (3406 : NodeIndex) = true := by
  decide +kernel

private theorem node3407 : checkNode (3407 : NodeIndex) = true := by
  decide +kernel

private theorem node3408 : checkNode (3408 : NodeIndex) = true := by
  decide +kernel

private theorem node3409 : checkNode (3409 : NodeIndex) = true := by
  decide +kernel

private theorem node3410 : checkNode (3410 : NodeIndex) = true := by
  decide +kernel

private theorem node3411 : checkNode (3411 : NodeIndex) = true := by
  decide +kernel

private theorem node3412 : checkNode (3412 : NodeIndex) = true := by
  decide +kernel

private theorem node3413 : checkNode (3413 : NodeIndex) = true := by
  decide +kernel

private theorem node3414 : checkNode (3414 : NodeIndex) = true := by
  decide +kernel

private theorem node3415 : checkNode (3415 : NodeIndex) = true := by
  decide +kernel

private theorem node3416 : checkNode (3416 : NodeIndex) = true := by
  decide +kernel

private theorem node3417 : checkNode (3417 : NodeIndex) = true := by
  decide +kernel

private theorem node3418 : checkNode (3418 : NodeIndex) = true := by
  decide +kernel

private theorem node3419 : checkNode (3419 : NodeIndex) = true := by
  decide +kernel

private theorem node3420 : checkNode (3420 : NodeIndex) = true := by
  decide +kernel

private theorem node3421 : checkNode (3421 : NodeIndex) = true := by
  decide +kernel

private theorem node3422 : checkNode (3422 : NodeIndex) = true := by
  decide +kernel

private theorem node3423 : checkNode (3423 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock106 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3392 + i.val)) = true := by
  fin_cases i
  · exact node3392
  · exact node3393
  · exact node3394
  · exact node3395
  · exact node3396
  · exact node3397
  · exact node3398
  · exact node3399
  · exact node3400
  · exact node3401
  · exact node3402
  · exact node3403
  · exact node3404
  · exact node3405
  · exact node3406
  · exact node3407
  · exact node3408
  · exact node3409
  · exact node3410
  · exact node3411
  · exact node3412
  · exact node3413
  · exact node3414
  · exact node3415
  · exact node3416
  · exact node3417
  · exact node3418
  · exact node3419
  · exact node3420
  · exact node3421
  · exact node3422
  · exact node3423

end Brent.Paper2.JetCertificate
