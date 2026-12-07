import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3808,3840). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3808 : checkNode (3808 : NodeIndex) = true := by
  decide +kernel

private theorem node3809 : checkNode (3809 : NodeIndex) = true := by
  decide +kernel

private theorem node3810 : checkNode (3810 : NodeIndex) = true := by
  decide +kernel

private theorem node3811 : checkNode (3811 : NodeIndex) = true := by
  decide +kernel

private theorem node3812 : checkNode (3812 : NodeIndex) = true := by
  decide +kernel

private theorem node3813 : checkNode (3813 : NodeIndex) = true := by
  decide +kernel

private theorem node3814 : checkNode (3814 : NodeIndex) = true := by
  decide +kernel

private theorem node3815 : checkNode (3815 : NodeIndex) = true := by
  decide +kernel

private theorem node3816 : checkNode (3816 : NodeIndex) = true := by
  decide +kernel

private theorem node3817 : checkNode (3817 : NodeIndex) = true := by
  decide +kernel

private theorem node3818 : checkNode (3818 : NodeIndex) = true := by
  decide +kernel

private theorem node3819 : checkNode (3819 : NodeIndex) = true := by
  decide +kernel

private theorem node3820 : checkNode (3820 : NodeIndex) = true := by
  decide +kernel

private theorem node3821 : checkNode (3821 : NodeIndex) = true := by
  decide +kernel

private theorem node3822 : checkNode (3822 : NodeIndex) = true := by
  decide +kernel

private theorem node3823 : checkNode (3823 : NodeIndex) = true := by
  decide +kernel

private theorem node3824 : checkNode (3824 : NodeIndex) = true := by
  decide +kernel

private theorem node3825 : checkNode (3825 : NodeIndex) = true := by
  decide +kernel

private theorem node3826 : checkNode (3826 : NodeIndex) = true := by
  decide +kernel

private theorem node3827 : checkNode (3827 : NodeIndex) = true := by
  decide +kernel

private theorem node3828 : checkNode (3828 : NodeIndex) = true := by
  decide +kernel

private theorem node3829 : checkNode (3829 : NodeIndex) = true := by
  decide +kernel

private theorem node3830 : checkNode (3830 : NodeIndex) = true := by
  decide +kernel

private theorem node3831 : checkNode (3831 : NodeIndex) = true := by
  decide +kernel

private theorem node3832 : checkNode (3832 : NodeIndex) = true := by
  decide +kernel

private theorem node3833 : checkNode (3833 : NodeIndex) = true := by
  decide +kernel

private theorem node3834 : checkNode (3834 : NodeIndex) = true := by
  decide +kernel

private theorem node3835 : checkNode (3835 : NodeIndex) = true := by
  decide +kernel

private theorem node3836 : checkNode (3836 : NodeIndex) = true := by
  decide +kernel

private theorem node3837 : checkNode (3837 : NodeIndex) = true := by
  decide +kernel

private theorem node3838 : checkNode (3838 : NodeIndex) = true := by
  decide +kernel

private theorem node3839 : checkNode (3839 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock119 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3808 + i.val)) = true := by
  fin_cases i
  · exact node3808
  · exact node3809
  · exact node3810
  · exact node3811
  · exact node3812
  · exact node3813
  · exact node3814
  · exact node3815
  · exact node3816
  · exact node3817
  · exact node3818
  · exact node3819
  · exact node3820
  · exact node3821
  · exact node3822
  · exact node3823
  · exact node3824
  · exact node3825
  · exact node3826
  · exact node3827
  · exact node3828
  · exact node3829
  · exact node3830
  · exact node3831
  · exact node3832
  · exact node3833
  · exact node3834
  · exact node3835
  · exact node3836
  · exact node3837
  · exact node3838
  · exact node3839

end Brent.Paper2.JetCertificate
