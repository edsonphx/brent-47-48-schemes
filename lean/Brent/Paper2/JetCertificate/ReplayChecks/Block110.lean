import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3520,3552). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3520 : checkNode (3520 : NodeIndex) = true := by
  decide +kernel

private theorem node3521 : checkNode (3521 : NodeIndex) = true := by
  decide +kernel

private theorem node3522 : checkNode (3522 : NodeIndex) = true := by
  decide +kernel

private theorem node3523 : checkNode (3523 : NodeIndex) = true := by
  decide +kernel

private theorem node3524 : checkNode (3524 : NodeIndex) = true := by
  decide +kernel

private theorem node3525 : checkNode (3525 : NodeIndex) = true := by
  decide +kernel

private theorem node3526 : checkNode (3526 : NodeIndex) = true := by
  decide +kernel

private theorem node3527 : checkNode (3527 : NodeIndex) = true := by
  decide +kernel

private theorem node3528 : checkNode (3528 : NodeIndex) = true := by
  decide +kernel

private theorem node3529 : checkNode (3529 : NodeIndex) = true := by
  decide +kernel

private theorem node3530 : checkNode (3530 : NodeIndex) = true := by
  decide +kernel

private theorem node3531 : checkNode (3531 : NodeIndex) = true := by
  decide +kernel

private theorem node3532 : checkNode (3532 : NodeIndex) = true := by
  decide +kernel

private theorem node3533 : checkNode (3533 : NodeIndex) = true := by
  decide +kernel

private theorem node3534 : checkNode (3534 : NodeIndex) = true := by
  decide +kernel

private theorem node3535 : checkNode (3535 : NodeIndex) = true := by
  decide +kernel

private theorem node3536 : checkNode (3536 : NodeIndex) = true := by
  decide +kernel

private theorem node3537 : checkNode (3537 : NodeIndex) = true := by
  decide +kernel

private theorem node3538 : checkNode (3538 : NodeIndex) = true := by
  decide +kernel

private theorem node3539 : checkNode (3539 : NodeIndex) = true := by
  decide +kernel

private theorem node3540 : checkNode (3540 : NodeIndex) = true := by
  decide +kernel

private theorem node3541 : checkNode (3541 : NodeIndex) = true := by
  decide +kernel

private theorem node3542 : checkNode (3542 : NodeIndex) = true := by
  decide +kernel

private theorem node3543 : checkNode (3543 : NodeIndex) = true := by
  decide +kernel

private theorem node3544 : checkNode (3544 : NodeIndex) = true := by
  decide +kernel

private theorem node3545 : checkNode (3545 : NodeIndex) = true := by
  decide +kernel

private theorem node3546 : checkNode (3546 : NodeIndex) = true := by
  decide +kernel

private theorem node3547 : checkNode (3547 : NodeIndex) = true := by
  decide +kernel

private theorem node3548 : checkNode (3548 : NodeIndex) = true := by
  decide +kernel

private theorem node3549 : checkNode (3549 : NodeIndex) = true := by
  decide +kernel

private theorem node3550 : checkNode (3550 : NodeIndex) = true := by
  decide +kernel

private theorem node3551 : checkNode (3551 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock110 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3520 + i.val)) = true := by
  fin_cases i
  · exact node3520
  · exact node3521
  · exact node3522
  · exact node3523
  · exact node3524
  · exact node3525
  · exact node3526
  · exact node3527
  · exact node3528
  · exact node3529
  · exact node3530
  · exact node3531
  · exact node3532
  · exact node3533
  · exact node3534
  · exact node3535
  · exact node3536
  · exact node3537
  · exact node3538
  · exact node3539
  · exact node3540
  · exact node3541
  · exact node3542
  · exact node3543
  · exact node3544
  · exact node3545
  · exact node3546
  · exact node3547
  · exact node3548
  · exact node3549
  · exact node3550
  · exact node3551

end Brent.Paper2.JetCertificate
