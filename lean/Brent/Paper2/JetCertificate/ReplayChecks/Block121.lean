import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3872,3904). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3872 : checkNode (3872 : NodeIndex) = true := by
  decide +kernel

private theorem node3873 : checkNode (3873 : NodeIndex) = true := by
  decide +kernel

private theorem node3874 : checkNode (3874 : NodeIndex) = true := by
  decide +kernel

private theorem node3875 : checkNode (3875 : NodeIndex) = true := by
  decide +kernel

private theorem node3876 : checkNode (3876 : NodeIndex) = true := by
  decide +kernel

private theorem node3877 : checkNode (3877 : NodeIndex) = true := by
  decide +kernel

private theorem node3878 : checkNode (3878 : NodeIndex) = true := by
  decide +kernel

private theorem node3879 : checkNode (3879 : NodeIndex) = true := by
  decide +kernel

private theorem node3880 : checkNode (3880 : NodeIndex) = true := by
  decide +kernel

private theorem node3881 : checkNode (3881 : NodeIndex) = true := by
  decide +kernel

private theorem node3882 : checkNode (3882 : NodeIndex) = true := by
  decide +kernel

private theorem node3883 : checkNode (3883 : NodeIndex) = true := by
  decide +kernel

private theorem node3884 : checkNode (3884 : NodeIndex) = true := by
  decide +kernel

private theorem node3885 : checkNode (3885 : NodeIndex) = true := by
  decide +kernel

private theorem node3886 : checkNode (3886 : NodeIndex) = true := by
  decide +kernel

private theorem node3887 : checkNode (3887 : NodeIndex) = true := by
  decide +kernel

private theorem node3888 : checkNode (3888 : NodeIndex) = true := by
  decide +kernel

private theorem node3889 : checkNode (3889 : NodeIndex) = true := by
  decide +kernel

private theorem node3890 : checkNode (3890 : NodeIndex) = true := by
  decide +kernel

private theorem node3891 : checkNode (3891 : NodeIndex) = true := by
  decide +kernel

private theorem node3892 : checkNode (3892 : NodeIndex) = true := by
  decide +kernel

private theorem node3893 : checkNode (3893 : NodeIndex) = true := by
  decide +kernel

private theorem node3894 : checkNode (3894 : NodeIndex) = true := by
  decide +kernel

private theorem node3895 : checkNode (3895 : NodeIndex) = true := by
  decide +kernel

private theorem node3896 : checkNode (3896 : NodeIndex) = true := by
  decide +kernel

private theorem node3897 : checkNode (3897 : NodeIndex) = true := by
  decide +kernel

private theorem node3898 : checkNode (3898 : NodeIndex) = true := by
  decide +kernel

private theorem node3899 : checkNode (3899 : NodeIndex) = true := by
  decide +kernel

private theorem node3900 : checkNode (3900 : NodeIndex) = true := by
  decide +kernel

private theorem node3901 : checkNode (3901 : NodeIndex) = true := by
  decide +kernel

private theorem node3902 : checkNode (3902 : NodeIndex) = true := by
  decide +kernel

private theorem node3903 : checkNode (3903 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock121 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3872 + i.val)) = true := by
  fin_cases i
  · exact node3872
  · exact node3873
  · exact node3874
  · exact node3875
  · exact node3876
  · exact node3877
  · exact node3878
  · exact node3879
  · exact node3880
  · exact node3881
  · exact node3882
  · exact node3883
  · exact node3884
  · exact node3885
  · exact node3886
  · exact node3887
  · exact node3888
  · exact node3889
  · exact node3890
  · exact node3891
  · exact node3892
  · exact node3893
  · exact node3894
  · exact node3895
  · exact node3896
  · exact node3897
  · exact node3898
  · exact node3899
  · exact node3900
  · exact node3901
  · exact node3902
  · exact node3903

end Brent.Paper2.JetCertificate
