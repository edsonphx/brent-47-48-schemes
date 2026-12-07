import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3456,3488). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3456 : checkNode (3456 : NodeIndex) = true := by
  decide +kernel

private theorem node3457 : checkNode (3457 : NodeIndex) = true := by
  decide +kernel

private theorem node3458 : checkNode (3458 : NodeIndex) = true := by
  decide +kernel

private theorem node3459 : checkNode (3459 : NodeIndex) = true := by
  decide +kernel

private theorem node3460 : checkNode (3460 : NodeIndex) = true := by
  decide +kernel

private theorem node3461 : checkNode (3461 : NodeIndex) = true := by
  decide +kernel

private theorem node3462 : checkNode (3462 : NodeIndex) = true := by
  decide +kernel

private theorem node3463 : checkNode (3463 : NodeIndex) = true := by
  decide +kernel

private theorem node3464 : checkNode (3464 : NodeIndex) = true := by
  decide +kernel

private theorem node3465 : checkNode (3465 : NodeIndex) = true := by
  decide +kernel

private theorem node3466 : checkNode (3466 : NodeIndex) = true := by
  decide +kernel

private theorem node3467 : checkNode (3467 : NodeIndex) = true := by
  decide +kernel

private theorem node3468 : checkNode (3468 : NodeIndex) = true := by
  decide +kernel

private theorem node3469 : checkNode (3469 : NodeIndex) = true := by
  decide +kernel

private theorem node3470 : checkNode (3470 : NodeIndex) = true := by
  decide +kernel

private theorem node3471 : checkNode (3471 : NodeIndex) = true := by
  decide +kernel

private theorem node3472 : checkNode (3472 : NodeIndex) = true := by
  decide +kernel

private theorem node3473 : checkNode (3473 : NodeIndex) = true := by
  decide +kernel

private theorem node3474 : checkNode (3474 : NodeIndex) = true := by
  decide +kernel

private theorem node3475 : checkNode (3475 : NodeIndex) = true := by
  decide +kernel

private theorem node3476 : checkNode (3476 : NodeIndex) = true := by
  decide +kernel

private theorem node3477 : checkNode (3477 : NodeIndex) = true := by
  decide +kernel

private theorem node3478 : checkNode (3478 : NodeIndex) = true := by
  decide +kernel

private theorem node3479 : checkNode (3479 : NodeIndex) = true := by
  decide +kernel

private theorem node3480 : checkNode (3480 : NodeIndex) = true := by
  decide +kernel

private theorem node3481 : checkNode (3481 : NodeIndex) = true := by
  decide +kernel

private theorem node3482 : checkNode (3482 : NodeIndex) = true := by
  decide +kernel

private theorem node3483 : checkNode (3483 : NodeIndex) = true := by
  decide +kernel

private theorem node3484 : checkNode (3484 : NodeIndex) = true := by
  decide +kernel

private theorem node3485 : checkNode (3485 : NodeIndex) = true := by
  decide +kernel

private theorem node3486 : checkNode (3486 : NodeIndex) = true := by
  decide +kernel

private theorem node3487 : checkNode (3487 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock108 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3456 + i.val)) = true := by
  fin_cases i
  · exact node3456
  · exact node3457
  · exact node3458
  · exact node3459
  · exact node3460
  · exact node3461
  · exact node3462
  · exact node3463
  · exact node3464
  · exact node3465
  · exact node3466
  · exact node3467
  · exact node3468
  · exact node3469
  · exact node3470
  · exact node3471
  · exact node3472
  · exact node3473
  · exact node3474
  · exact node3475
  · exact node3476
  · exact node3477
  · exact node3478
  · exact node3479
  · exact node3480
  · exact node3481
  · exact node3482
  · exact node3483
  · exact node3484
  · exact node3485
  · exact node3486
  · exact node3487

end Brent.Paper2.JetCertificate
