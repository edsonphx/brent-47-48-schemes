import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3904,3936). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3904 : checkNode (3904 : NodeIndex) = true := by
  decide +kernel

private theorem node3905 : checkNode (3905 : NodeIndex) = true := by
  decide +kernel

private theorem node3906 : checkNode (3906 : NodeIndex) = true := by
  decide +kernel

private theorem node3907 : checkNode (3907 : NodeIndex) = true := by
  decide +kernel

private theorem node3908 : checkNode (3908 : NodeIndex) = true := by
  decide +kernel

private theorem node3909 : checkNode (3909 : NodeIndex) = true := by
  decide +kernel

private theorem node3910 : checkNode (3910 : NodeIndex) = true := by
  decide +kernel

private theorem node3911 : checkNode (3911 : NodeIndex) = true := by
  decide +kernel

private theorem node3912 : checkNode (3912 : NodeIndex) = true := by
  decide +kernel

private theorem node3913 : checkNode (3913 : NodeIndex) = true := by
  decide +kernel

private theorem node3914 : checkNode (3914 : NodeIndex) = true := by
  decide +kernel

private theorem node3915 : checkNode (3915 : NodeIndex) = true := by
  decide +kernel

private theorem node3916 : checkNode (3916 : NodeIndex) = true := by
  decide +kernel

private theorem node3917 : checkNode (3917 : NodeIndex) = true := by
  decide +kernel

private theorem node3918 : checkNode (3918 : NodeIndex) = true := by
  decide +kernel

private theorem node3919 : checkNode (3919 : NodeIndex) = true := by
  decide +kernel

private theorem node3920 : checkNode (3920 : NodeIndex) = true := by
  decide +kernel

private theorem node3921 : checkNode (3921 : NodeIndex) = true := by
  decide +kernel

private theorem node3922 : checkNode (3922 : NodeIndex) = true := by
  decide +kernel

private theorem node3923 : checkNode (3923 : NodeIndex) = true := by
  decide +kernel

private theorem node3924 : checkNode (3924 : NodeIndex) = true := by
  decide +kernel

private theorem node3925 : checkNode (3925 : NodeIndex) = true := by
  decide +kernel

private theorem node3926 : checkNode (3926 : NodeIndex) = true := by
  decide +kernel

private theorem node3927 : checkNode (3927 : NodeIndex) = true := by
  decide +kernel

private theorem node3928 : checkNode (3928 : NodeIndex) = true := by
  decide +kernel

private theorem node3929 : checkNode (3929 : NodeIndex) = true := by
  decide +kernel

private theorem node3930 : checkNode (3930 : NodeIndex) = true := by
  decide +kernel

private theorem node3931 : checkNode (3931 : NodeIndex) = true := by
  decide +kernel

private theorem node3932 : checkNode (3932 : NodeIndex) = true := by
  decide +kernel

private theorem node3933 : checkNode (3933 : NodeIndex) = true := by
  decide +kernel

private theorem node3934 : checkNode (3934 : NodeIndex) = true := by
  decide +kernel

private theorem node3935 : checkNode (3935 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock122 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3904 + i.val)) = true := by
  fin_cases i
  · exact node3904
  · exact node3905
  · exact node3906
  · exact node3907
  · exact node3908
  · exact node3909
  · exact node3910
  · exact node3911
  · exact node3912
  · exact node3913
  · exact node3914
  · exact node3915
  · exact node3916
  · exact node3917
  · exact node3918
  · exact node3919
  · exact node3920
  · exact node3921
  · exact node3922
  · exact node3923
  · exact node3924
  · exact node3925
  · exact node3926
  · exact node3927
  · exact node3928
  · exact node3929
  · exact node3930
  · exact node3931
  · exact node3932
  · exact node3933
  · exact node3934
  · exact node3935

end Brent.Paper2.JetCertificate
