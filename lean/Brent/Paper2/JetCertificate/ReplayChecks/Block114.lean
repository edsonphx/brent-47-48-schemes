import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3648,3680). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3648 : checkNode (3648 : NodeIndex) = true := by
  decide +kernel

private theorem node3649 : checkNode (3649 : NodeIndex) = true := by
  decide +kernel

private theorem node3650 : checkNode (3650 : NodeIndex) = true := by
  decide +kernel

private theorem node3651 : checkNode (3651 : NodeIndex) = true := by
  decide +kernel

private theorem node3652 : checkNode (3652 : NodeIndex) = true := by
  decide +kernel

private theorem node3653 : checkNode (3653 : NodeIndex) = true := by
  decide +kernel

private theorem node3654 : checkNode (3654 : NodeIndex) = true := by
  decide +kernel

private theorem node3655 : checkNode (3655 : NodeIndex) = true := by
  decide +kernel

private theorem node3656 : checkNode (3656 : NodeIndex) = true := by
  decide +kernel

private theorem node3657 : checkNode (3657 : NodeIndex) = true := by
  decide +kernel

private theorem node3658 : checkNode (3658 : NodeIndex) = true := by
  decide +kernel

private theorem node3659 : checkNode (3659 : NodeIndex) = true := by
  decide +kernel

private theorem node3660 : checkNode (3660 : NodeIndex) = true := by
  decide +kernel

private theorem node3661 : checkNode (3661 : NodeIndex) = true := by
  decide +kernel

private theorem node3662 : checkNode (3662 : NodeIndex) = true := by
  decide +kernel

private theorem node3663 : checkNode (3663 : NodeIndex) = true := by
  decide +kernel

private theorem node3664 : checkNode (3664 : NodeIndex) = true := by
  decide +kernel

private theorem node3665 : checkNode (3665 : NodeIndex) = true := by
  decide +kernel

private theorem node3666 : checkNode (3666 : NodeIndex) = true := by
  decide +kernel

private theorem node3667 : checkNode (3667 : NodeIndex) = true := by
  decide +kernel

private theorem node3668 : checkNode (3668 : NodeIndex) = true := by
  decide +kernel

private theorem node3669 : checkNode (3669 : NodeIndex) = true := by
  decide +kernel

private theorem node3670 : checkNode (3670 : NodeIndex) = true := by
  decide +kernel

private theorem node3671 : checkNode (3671 : NodeIndex) = true := by
  decide +kernel

private theorem node3672 : checkNode (3672 : NodeIndex) = true := by
  decide +kernel

private theorem node3673 : checkNode (3673 : NodeIndex) = true := by
  decide +kernel

private theorem node3674 : checkNode (3674 : NodeIndex) = true := by
  decide +kernel

private theorem node3675 : checkNode (3675 : NodeIndex) = true := by
  decide +kernel

private theorem node3676 : checkNode (3676 : NodeIndex) = true := by
  decide +kernel

private theorem node3677 : checkNode (3677 : NodeIndex) = true := by
  decide +kernel

private theorem node3678 : checkNode (3678 : NodeIndex) = true := by
  decide +kernel

private theorem node3679 : checkNode (3679 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock114 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3648 + i.val)) = true := by
  fin_cases i
  · exact node3648
  · exact node3649
  · exact node3650
  · exact node3651
  · exact node3652
  · exact node3653
  · exact node3654
  · exact node3655
  · exact node3656
  · exact node3657
  · exact node3658
  · exact node3659
  · exact node3660
  · exact node3661
  · exact node3662
  · exact node3663
  · exact node3664
  · exact node3665
  · exact node3666
  · exact node3667
  · exact node3668
  · exact node3669
  · exact node3670
  · exact node3671
  · exact node3672
  · exact node3673
  · exact node3674
  · exact node3675
  · exact node3676
  · exact node3677
  · exact node3678
  · exact node3679

end Brent.Paper2.JetCertificate
