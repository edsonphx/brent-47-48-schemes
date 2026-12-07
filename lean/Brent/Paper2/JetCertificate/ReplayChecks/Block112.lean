import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3584,3616). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3584 : checkNode (3584 : NodeIndex) = true := by
  decide +kernel

private theorem node3585 : checkNode (3585 : NodeIndex) = true := by
  decide +kernel

private theorem node3586 : checkNode (3586 : NodeIndex) = true := by
  decide +kernel

private theorem node3587 : checkNode (3587 : NodeIndex) = true := by
  decide +kernel

private theorem node3588 : checkNode (3588 : NodeIndex) = true := by
  decide +kernel

private theorem node3589 : checkNode (3589 : NodeIndex) = true := by
  decide +kernel

private theorem node3590 : checkNode (3590 : NodeIndex) = true := by
  decide +kernel

private theorem node3591 : checkNode (3591 : NodeIndex) = true := by
  decide +kernel

private theorem node3592 : checkNode (3592 : NodeIndex) = true := by
  decide +kernel

private theorem node3593 : checkNode (3593 : NodeIndex) = true := by
  decide +kernel

private theorem node3594 : checkNode (3594 : NodeIndex) = true := by
  decide +kernel

private theorem node3595 : checkNode (3595 : NodeIndex) = true := by
  decide +kernel

private theorem node3596 : checkNode (3596 : NodeIndex) = true := by
  decide +kernel

private theorem node3597 : checkNode (3597 : NodeIndex) = true := by
  decide +kernel

private theorem node3598 : checkNode (3598 : NodeIndex) = true := by
  decide +kernel

private theorem node3599 : checkNode (3599 : NodeIndex) = true := by
  decide +kernel

private theorem node3600 : checkNode (3600 : NodeIndex) = true := by
  decide +kernel

private theorem node3601 : checkNode (3601 : NodeIndex) = true := by
  decide +kernel

private theorem node3602 : checkNode (3602 : NodeIndex) = true := by
  decide +kernel

private theorem node3603 : checkNode (3603 : NodeIndex) = true := by
  decide +kernel

private theorem node3604 : checkNode (3604 : NodeIndex) = true := by
  decide +kernel

private theorem node3605 : checkNode (3605 : NodeIndex) = true := by
  decide +kernel

private theorem node3606 : checkNode (3606 : NodeIndex) = true := by
  decide +kernel

private theorem node3607 : checkNode (3607 : NodeIndex) = true := by
  decide +kernel

private theorem node3608 : checkNode (3608 : NodeIndex) = true := by
  decide +kernel

private theorem node3609 : checkNode (3609 : NodeIndex) = true := by
  decide +kernel

private theorem node3610 : checkNode (3610 : NodeIndex) = true := by
  decide +kernel

private theorem node3611 : checkNode (3611 : NodeIndex) = true := by
  decide +kernel

private theorem node3612 : checkNode (3612 : NodeIndex) = true := by
  decide +kernel

private theorem node3613 : checkNode (3613 : NodeIndex) = true := by
  decide +kernel

private theorem node3614 : checkNode (3614 : NodeIndex) = true := by
  decide +kernel

private theorem node3615 : checkNode (3615 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock112 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3584 + i.val)) = true := by
  fin_cases i
  · exact node3584
  · exact node3585
  · exact node3586
  · exact node3587
  · exact node3588
  · exact node3589
  · exact node3590
  · exact node3591
  · exact node3592
  · exact node3593
  · exact node3594
  · exact node3595
  · exact node3596
  · exact node3597
  · exact node3598
  · exact node3599
  · exact node3600
  · exact node3601
  · exact node3602
  · exact node3603
  · exact node3604
  · exact node3605
  · exact node3606
  · exact node3607
  · exact node3608
  · exact node3609
  · exact node3610
  · exact node3611
  · exact node3612
  · exact node3613
  · exact node3614
  · exact node3615

end Brent.Paper2.JetCertificate
