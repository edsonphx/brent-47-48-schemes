import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3712,3744). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3712 : checkNode (3712 : NodeIndex) = true := by
  decide +kernel

private theorem node3713 : checkNode (3713 : NodeIndex) = true := by
  decide +kernel

private theorem node3714 : checkNode (3714 : NodeIndex) = true := by
  decide +kernel

private theorem node3715 : checkNode (3715 : NodeIndex) = true := by
  decide +kernel

private theorem node3716 : checkNode (3716 : NodeIndex) = true := by
  decide +kernel

private theorem node3717 : checkNode (3717 : NodeIndex) = true := by
  decide +kernel

private theorem node3718 : checkNode (3718 : NodeIndex) = true := by
  decide +kernel

private theorem node3719 : checkNode (3719 : NodeIndex) = true := by
  decide +kernel

private theorem node3720 : checkNode (3720 : NodeIndex) = true := by
  decide +kernel

private theorem node3721 : checkNode (3721 : NodeIndex) = true := by
  decide +kernel

private theorem node3722 : checkNode (3722 : NodeIndex) = true := by
  decide +kernel

private theorem node3723 : checkNode (3723 : NodeIndex) = true := by
  decide +kernel

private theorem node3724 : checkNode (3724 : NodeIndex) = true := by
  decide +kernel

private theorem node3725 : checkNode (3725 : NodeIndex) = true := by
  decide +kernel

private theorem node3726 : checkNode (3726 : NodeIndex) = true := by
  decide +kernel

private theorem node3727 : checkNode (3727 : NodeIndex) = true := by
  decide +kernel

private theorem node3728 : checkNode (3728 : NodeIndex) = true := by
  decide +kernel

private theorem node3729 : checkNode (3729 : NodeIndex) = true := by
  decide +kernel

private theorem node3730 : checkNode (3730 : NodeIndex) = true := by
  decide +kernel

private theorem node3731 : checkNode (3731 : NodeIndex) = true := by
  decide +kernel

private theorem node3732 : checkNode (3732 : NodeIndex) = true := by
  decide +kernel

private theorem node3733 : checkNode (3733 : NodeIndex) = true := by
  decide +kernel

private theorem node3734 : checkNode (3734 : NodeIndex) = true := by
  decide +kernel

private theorem node3735 : checkNode (3735 : NodeIndex) = true := by
  decide +kernel

private theorem node3736 : checkNode (3736 : NodeIndex) = true := by
  decide +kernel

private theorem node3737 : checkNode (3737 : NodeIndex) = true := by
  decide +kernel

private theorem node3738 : checkNode (3738 : NodeIndex) = true := by
  decide +kernel

private theorem node3739 : checkNode (3739 : NodeIndex) = true := by
  decide +kernel

private theorem node3740 : checkNode (3740 : NodeIndex) = true := by
  decide +kernel

private theorem node3741 : checkNode (3741 : NodeIndex) = true := by
  decide +kernel

private theorem node3742 : checkNode (3742 : NodeIndex) = true := by
  decide +kernel

private theorem node3743 : checkNode (3743 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock116 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3712 + i.val)) = true := by
  fin_cases i
  · exact node3712
  · exact node3713
  · exact node3714
  · exact node3715
  · exact node3716
  · exact node3717
  · exact node3718
  · exact node3719
  · exact node3720
  · exact node3721
  · exact node3722
  · exact node3723
  · exact node3724
  · exact node3725
  · exact node3726
  · exact node3727
  · exact node3728
  · exact node3729
  · exact node3730
  · exact node3731
  · exact node3732
  · exact node3733
  · exact node3734
  · exact node3735
  · exact node3736
  · exact node3737
  · exact node3738
  · exact node3739
  · exact node3740
  · exact node3741
  · exact node3742
  · exact node3743

end Brent.Paper2.JetCertificate
