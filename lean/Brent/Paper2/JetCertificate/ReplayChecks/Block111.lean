import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3552,3584). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3552 : checkNode (3552 : NodeIndex) = true := by
  decide +kernel

private theorem node3553 : checkNode (3553 : NodeIndex) = true := by
  decide +kernel

private theorem node3554 : checkNode (3554 : NodeIndex) = true := by
  decide +kernel

private theorem node3555 : checkNode (3555 : NodeIndex) = true := by
  decide +kernel

private theorem node3556 : checkNode (3556 : NodeIndex) = true := by
  decide +kernel

private theorem node3557 : checkNode (3557 : NodeIndex) = true := by
  decide +kernel

private theorem node3558 : checkNode (3558 : NodeIndex) = true := by
  decide +kernel

private theorem node3559 : checkNode (3559 : NodeIndex) = true := by
  decide +kernel

private theorem node3560 : checkNode (3560 : NodeIndex) = true := by
  decide +kernel

private theorem node3561 : checkNode (3561 : NodeIndex) = true := by
  decide +kernel

private theorem node3562 : checkNode (3562 : NodeIndex) = true := by
  decide +kernel

private theorem node3563 : checkNode (3563 : NodeIndex) = true := by
  decide +kernel

private theorem node3564 : checkNode (3564 : NodeIndex) = true := by
  decide +kernel

private theorem node3565 : checkNode (3565 : NodeIndex) = true := by
  decide +kernel

private theorem node3566 : checkNode (3566 : NodeIndex) = true := by
  decide +kernel

private theorem node3567 : checkNode (3567 : NodeIndex) = true := by
  decide +kernel

private theorem node3568 : checkNode (3568 : NodeIndex) = true := by
  decide +kernel

private theorem node3569 : checkNode (3569 : NodeIndex) = true := by
  decide +kernel

private theorem node3570 : checkNode (3570 : NodeIndex) = true := by
  decide +kernel

private theorem node3571 : checkNode (3571 : NodeIndex) = true := by
  decide +kernel

private theorem node3572 : checkNode (3572 : NodeIndex) = true := by
  decide +kernel

private theorem node3573 : checkNode (3573 : NodeIndex) = true := by
  decide +kernel

private theorem node3574 : checkNode (3574 : NodeIndex) = true := by
  decide +kernel

private theorem node3575 : checkNode (3575 : NodeIndex) = true := by
  decide +kernel

private theorem node3576 : checkNode (3576 : NodeIndex) = true := by
  decide +kernel

private theorem node3577 : checkNode (3577 : NodeIndex) = true := by
  decide +kernel

private theorem node3578 : checkNode (3578 : NodeIndex) = true := by
  decide +kernel

private theorem node3579 : checkNode (3579 : NodeIndex) = true := by
  decide +kernel

private theorem node3580 : checkNode (3580 : NodeIndex) = true := by
  decide +kernel

private theorem node3581 : checkNode (3581 : NodeIndex) = true := by
  decide +kernel

private theorem node3582 : checkNode (3582 : NodeIndex) = true := by
  decide +kernel

private theorem node3583 : checkNode (3583 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock111 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3552 + i.val)) = true := by
  fin_cases i
  · exact node3552
  · exact node3553
  · exact node3554
  · exact node3555
  · exact node3556
  · exact node3557
  · exact node3558
  · exact node3559
  · exact node3560
  · exact node3561
  · exact node3562
  · exact node3563
  · exact node3564
  · exact node3565
  · exact node3566
  · exact node3567
  · exact node3568
  · exact node3569
  · exact node3570
  · exact node3571
  · exact node3572
  · exact node3573
  · exact node3574
  · exact node3575
  · exact node3576
  · exact node3577
  · exact node3578
  · exact node3579
  · exact node3580
  · exact node3581
  · exact node3582
  · exact node3583

end Brent.Paper2.JetCertificate
