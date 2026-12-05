import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3776,3808). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3776 : checkNode (3776 : NodeIndex) = true := by
  decide +kernel

private theorem node3777 : checkNode (3777 : NodeIndex) = true := by
  decide +kernel

private theorem node3778 : checkNode (3778 : NodeIndex) = true := by
  decide +kernel

private theorem node3779 : checkNode (3779 : NodeIndex) = true := by
  decide +kernel

private theorem node3780 : checkNode (3780 : NodeIndex) = true := by
  decide +kernel

private theorem node3781 : checkNode (3781 : NodeIndex) = true := by
  decide +kernel

private theorem node3782 : checkNode (3782 : NodeIndex) = true := by
  decide +kernel

private theorem node3783 : checkNode (3783 : NodeIndex) = true := by
  decide +kernel

private theorem node3784 : checkNode (3784 : NodeIndex) = true := by
  decide +kernel

private theorem node3785 : checkNode (3785 : NodeIndex) = true := by
  decide +kernel

private theorem node3786 : checkNode (3786 : NodeIndex) = true := by
  decide +kernel

private theorem node3787 : checkNode (3787 : NodeIndex) = true := by
  decide +kernel

private theorem node3788 : checkNode (3788 : NodeIndex) = true := by
  decide +kernel

private theorem node3789 : checkNode (3789 : NodeIndex) = true := by
  decide +kernel

private theorem node3790 : checkNode (3790 : NodeIndex) = true := by
  decide +kernel

private theorem node3791 : checkNode (3791 : NodeIndex) = true := by
  decide +kernel

private theorem node3792 : checkNode (3792 : NodeIndex) = true := by
  decide +kernel

private theorem node3793 : checkNode (3793 : NodeIndex) = true := by
  decide +kernel

private theorem node3794 : checkNode (3794 : NodeIndex) = true := by
  decide +kernel

private theorem node3795 : checkNode (3795 : NodeIndex) = true := by
  decide +kernel

private theorem node3796 : checkNode (3796 : NodeIndex) = true := by
  decide +kernel

private theorem node3797 : checkNode (3797 : NodeIndex) = true := by
  decide +kernel

private theorem node3798 : checkNode (3798 : NodeIndex) = true := by
  decide +kernel

private theorem node3799 : checkNode (3799 : NodeIndex) = true := by
  decide +kernel

private theorem node3800 : checkNode (3800 : NodeIndex) = true := by
  decide +kernel

private theorem node3801 : checkNode (3801 : NodeIndex) = true := by
  decide +kernel

private theorem node3802 : checkNode (3802 : NodeIndex) = true := by
  decide +kernel

private theorem node3803 : checkNode (3803 : NodeIndex) = true := by
  decide +kernel

private theorem node3804 : checkNode (3804 : NodeIndex) = true := by
  decide +kernel

private theorem node3805 : checkNode (3805 : NodeIndex) = true := by
  decide +kernel

private theorem node3806 : checkNode (3806 : NodeIndex) = true := by
  decide +kernel

private theorem node3807 : checkNode (3807 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock118 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3776 + i.val)) = true := by
  fin_cases i
  · exact node3776
  · exact node3777
  · exact node3778
  · exact node3779
  · exact node3780
  · exact node3781
  · exact node3782
  · exact node3783
  · exact node3784
  · exact node3785
  · exact node3786
  · exact node3787
  · exact node3788
  · exact node3789
  · exact node3790
  · exact node3791
  · exact node3792
  · exact node3793
  · exact node3794
  · exact node3795
  · exact node3796
  · exact node3797
  · exact node3798
  · exact node3799
  · exact node3800
  · exact node3801
  · exact node3802
  · exact node3803
  · exact node3804
  · exact node3805
  · exact node3806
  · exact node3807

end Brent.Paper2.JetCertificate
