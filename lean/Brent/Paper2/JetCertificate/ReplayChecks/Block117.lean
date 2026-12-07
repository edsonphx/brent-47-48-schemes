import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3744,3776). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3744 : checkNode (3744 : NodeIndex) = true := by
  decide +kernel

private theorem node3745 : checkNode (3745 : NodeIndex) = true := by
  decide +kernel

private theorem node3746 : checkNode (3746 : NodeIndex) = true := by
  decide +kernel

private theorem node3747 : checkNode (3747 : NodeIndex) = true := by
  decide +kernel

private theorem node3748 : checkNode (3748 : NodeIndex) = true := by
  decide +kernel

private theorem node3749 : checkNode (3749 : NodeIndex) = true := by
  decide +kernel

private theorem node3750 : checkNode (3750 : NodeIndex) = true := by
  decide +kernel

private theorem node3751 : checkNode (3751 : NodeIndex) = true := by
  decide +kernel

private theorem node3752 : checkNode (3752 : NodeIndex) = true := by
  decide +kernel

private theorem node3753 : checkNode (3753 : NodeIndex) = true := by
  decide +kernel

private theorem node3754 : checkNode (3754 : NodeIndex) = true := by
  decide +kernel

private theorem node3755 : checkNode (3755 : NodeIndex) = true := by
  decide +kernel

private theorem node3756 : checkNode (3756 : NodeIndex) = true := by
  decide +kernel

private theorem node3757 : checkNode (3757 : NodeIndex) = true := by
  decide +kernel

private theorem node3758 : checkNode (3758 : NodeIndex) = true := by
  decide +kernel

private theorem node3759 : checkNode (3759 : NodeIndex) = true := by
  decide +kernel

private theorem node3760 : checkNode (3760 : NodeIndex) = true := by
  decide +kernel

private theorem node3761 : checkNode (3761 : NodeIndex) = true := by
  decide +kernel

private theorem node3762 : checkNode (3762 : NodeIndex) = true := by
  decide +kernel

private theorem node3763 : checkNode (3763 : NodeIndex) = true := by
  decide +kernel

private theorem node3764 : checkNode (3764 : NodeIndex) = true := by
  decide +kernel

private theorem node3765 : checkNode (3765 : NodeIndex) = true := by
  decide +kernel

private theorem node3766 : checkNode (3766 : NodeIndex) = true := by
  decide +kernel

private theorem node3767 : checkNode (3767 : NodeIndex) = true := by
  decide +kernel

private theorem node3768 : checkNode (3768 : NodeIndex) = true := by
  decide +kernel

private theorem node3769 : checkNode (3769 : NodeIndex) = true := by
  decide +kernel

private theorem node3770 : checkNode (3770 : NodeIndex) = true := by
  decide +kernel

private theorem node3771 : checkNode (3771 : NodeIndex) = true := by
  decide +kernel

private theorem node3772 : checkNode (3772 : NodeIndex) = true := by
  decide +kernel

private theorem node3773 : checkNode (3773 : NodeIndex) = true := by
  decide +kernel

private theorem node3774 : checkNode (3774 : NodeIndex) = true := by
  decide +kernel

private theorem node3775 : checkNode (3775 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock117 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3744 + i.val)) = true := by
  fin_cases i
  · exact node3744
  · exact node3745
  · exact node3746
  · exact node3747
  · exact node3748
  · exact node3749
  · exact node3750
  · exact node3751
  · exact node3752
  · exact node3753
  · exact node3754
  · exact node3755
  · exact node3756
  · exact node3757
  · exact node3758
  · exact node3759
  · exact node3760
  · exact node3761
  · exact node3762
  · exact node3763
  · exact node3764
  · exact node3765
  · exact node3766
  · exact node3767
  · exact node3768
  · exact node3769
  · exact node3770
  · exact node3771
  · exact node3772
  · exact node3773
  · exact node3774
  · exact node3775

end Brent.Paper2.JetCertificate
