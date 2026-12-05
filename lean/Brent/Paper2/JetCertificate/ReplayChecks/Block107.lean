import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3424,3456). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3424 : checkNode (3424 : NodeIndex) = true := by
  decide +kernel

private theorem node3425 : checkNode (3425 : NodeIndex) = true := by
  decide +kernel

private theorem node3426 : checkNode (3426 : NodeIndex) = true := by
  decide +kernel

private theorem node3427 : checkNode (3427 : NodeIndex) = true := by
  decide +kernel

private theorem node3428 : checkNode (3428 : NodeIndex) = true := by
  decide +kernel

private theorem node3429 : checkNode (3429 : NodeIndex) = true := by
  decide +kernel

private theorem node3430 : checkNode (3430 : NodeIndex) = true := by
  decide +kernel

private theorem node3431 : checkNode (3431 : NodeIndex) = true := by
  decide +kernel

private theorem node3432 : checkNode (3432 : NodeIndex) = true := by
  decide +kernel

private theorem node3433 : checkNode (3433 : NodeIndex) = true := by
  decide +kernel

private theorem node3434 : checkNode (3434 : NodeIndex) = true := by
  decide +kernel

private theorem node3435 : checkNode (3435 : NodeIndex) = true := by
  decide +kernel

private theorem node3436 : checkNode (3436 : NodeIndex) = true := by
  decide +kernel

private theorem node3437 : checkNode (3437 : NodeIndex) = true := by
  decide +kernel

private theorem node3438 : checkNode (3438 : NodeIndex) = true := by
  decide +kernel

private theorem node3439 : checkNode (3439 : NodeIndex) = true := by
  decide +kernel

private theorem node3440 : checkNode (3440 : NodeIndex) = true := by
  decide +kernel

private theorem node3441 : checkNode (3441 : NodeIndex) = true := by
  decide +kernel

private theorem node3442 : checkNode (3442 : NodeIndex) = true := by
  decide +kernel

private theorem node3443 : checkNode (3443 : NodeIndex) = true := by
  decide +kernel

private theorem node3444 : checkNode (3444 : NodeIndex) = true := by
  decide +kernel

private theorem node3445 : checkNode (3445 : NodeIndex) = true := by
  decide +kernel

private theorem node3446 : checkNode (3446 : NodeIndex) = true := by
  decide +kernel

private theorem node3447 : checkNode (3447 : NodeIndex) = true := by
  decide +kernel

private theorem node3448 : checkNode (3448 : NodeIndex) = true := by
  decide +kernel

private theorem node3449 : checkNode (3449 : NodeIndex) = true := by
  decide +kernel

private theorem node3450 : checkNode (3450 : NodeIndex) = true := by
  decide +kernel

private theorem node3451 : checkNode (3451 : NodeIndex) = true := by
  decide +kernel

private theorem node3452 : checkNode (3452 : NodeIndex) = true := by
  decide +kernel

private theorem node3453 : checkNode (3453 : NodeIndex) = true := by
  decide +kernel

private theorem node3454 : checkNode (3454 : NodeIndex) = true := by
  decide +kernel

private theorem node3455 : checkNode (3455 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock107 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3424 + i.val)) = true := by
  fin_cases i
  · exact node3424
  · exact node3425
  · exact node3426
  · exact node3427
  · exact node3428
  · exact node3429
  · exact node3430
  · exact node3431
  · exact node3432
  · exact node3433
  · exact node3434
  · exact node3435
  · exact node3436
  · exact node3437
  · exact node3438
  · exact node3439
  · exact node3440
  · exact node3441
  · exact node3442
  · exact node3443
  · exact node3444
  · exact node3445
  · exact node3446
  · exact node3447
  · exact node3448
  · exact node3449
  · exact node3450
  · exact node3451
  · exact node3452
  · exact node3453
  · exact node3454
  · exact node3455

end Brent.Paper2.JetCertificate
