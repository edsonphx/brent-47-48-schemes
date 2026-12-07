import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3840,3872). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3840 : checkNode (3840 : NodeIndex) = true := by
  decide +kernel

private theorem node3841 : checkNode (3841 : NodeIndex) = true := by
  decide +kernel

private theorem node3842 : checkNode (3842 : NodeIndex) = true := by
  decide +kernel

private theorem node3843 : checkNode (3843 : NodeIndex) = true := by
  decide +kernel

private theorem node3844 : checkNode (3844 : NodeIndex) = true := by
  decide +kernel

private theorem node3845 : checkNode (3845 : NodeIndex) = true := by
  decide +kernel

private theorem node3846 : checkNode (3846 : NodeIndex) = true := by
  decide +kernel

private theorem node3847 : checkNode (3847 : NodeIndex) = true := by
  decide +kernel

private theorem node3848 : checkNode (3848 : NodeIndex) = true := by
  decide +kernel

private theorem node3849 : checkNode (3849 : NodeIndex) = true := by
  decide +kernel

private theorem node3850 : checkNode (3850 : NodeIndex) = true := by
  decide +kernel

private theorem node3851 : checkNode (3851 : NodeIndex) = true := by
  decide +kernel

private theorem node3852 : checkNode (3852 : NodeIndex) = true := by
  decide +kernel

private theorem node3853 : checkNode (3853 : NodeIndex) = true := by
  decide +kernel

private theorem node3854 : checkNode (3854 : NodeIndex) = true := by
  decide +kernel

private theorem node3855 : checkNode (3855 : NodeIndex) = true := by
  decide +kernel

private theorem node3856 : checkNode (3856 : NodeIndex) = true := by
  decide +kernel

private theorem node3857 : checkNode (3857 : NodeIndex) = true := by
  decide +kernel

private theorem node3858 : checkNode (3858 : NodeIndex) = true := by
  decide +kernel

private theorem node3859 : checkNode (3859 : NodeIndex) = true := by
  decide +kernel

private theorem node3860 : checkNode (3860 : NodeIndex) = true := by
  decide +kernel

private theorem node3861 : checkNode (3861 : NodeIndex) = true := by
  decide +kernel

private theorem node3862 : checkNode (3862 : NodeIndex) = true := by
  decide +kernel

private theorem node3863 : checkNode (3863 : NodeIndex) = true := by
  decide +kernel

private theorem node3864 : checkNode (3864 : NodeIndex) = true := by
  decide +kernel

private theorem node3865 : checkNode (3865 : NodeIndex) = true := by
  decide +kernel

private theorem node3866 : checkNode (3866 : NodeIndex) = true := by
  decide +kernel

private theorem node3867 : checkNode (3867 : NodeIndex) = true := by
  decide +kernel

private theorem node3868 : checkNode (3868 : NodeIndex) = true := by
  decide +kernel

private theorem node3869 : checkNode (3869 : NodeIndex) = true := by
  decide +kernel

private theorem node3870 : checkNode (3870 : NodeIndex) = true := by
  decide +kernel

private theorem node3871 : checkNode (3871 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock120 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3840 + i.val)) = true := by
  fin_cases i
  · exact node3840
  · exact node3841
  · exact node3842
  · exact node3843
  · exact node3844
  · exact node3845
  · exact node3846
  · exact node3847
  · exact node3848
  · exact node3849
  · exact node3850
  · exact node3851
  · exact node3852
  · exact node3853
  · exact node3854
  · exact node3855
  · exact node3856
  · exact node3857
  · exact node3858
  · exact node3859
  · exact node3860
  · exact node3861
  · exact node3862
  · exact node3863
  · exact node3864
  · exact node3865
  · exact node3866
  · exact node3867
  · exact node3868
  · exact node3869
  · exact node3870
  · exact node3871

end Brent.Paper2.JetCertificate
