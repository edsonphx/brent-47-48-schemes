import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4896,4928). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4896 : checkNode (4896 : NodeIndex) = true := by
  decide +kernel

private theorem node4897 : checkNode (4897 : NodeIndex) = true := by
  decide +kernel

private theorem node4898 : checkNode (4898 : NodeIndex) = true := by
  decide +kernel

private theorem node4899 : checkNode (4899 : NodeIndex) = true := by
  decide +kernel

private theorem node4900 : checkNode (4900 : NodeIndex) = true := by
  decide +kernel

private theorem node4901 : checkNode (4901 : NodeIndex) = true := by
  decide +kernel

private theorem node4902 : checkNode (4902 : NodeIndex) = true := by
  decide +kernel

private theorem node4903 : checkNode (4903 : NodeIndex) = true := by
  decide +kernel

private theorem node4904 : checkNode (4904 : NodeIndex) = true := by
  decide +kernel

private theorem node4905 : checkNode (4905 : NodeIndex) = true := by
  decide +kernel

private theorem node4906 : checkNode (4906 : NodeIndex) = true := by
  decide +kernel

private theorem node4907 : checkNode (4907 : NodeIndex) = true := by
  decide +kernel

private theorem node4908 : checkNode (4908 : NodeIndex) = true := by
  decide +kernel

private theorem node4909 : checkNode (4909 : NodeIndex) = true := by
  decide +kernel

private theorem node4910 : checkNode (4910 : NodeIndex) = true := by
  decide +kernel

private theorem node4911 : checkNode (4911 : NodeIndex) = true := by
  decide +kernel

private theorem node4912 : checkNode (4912 : NodeIndex) = true := by
  decide +kernel

private theorem node4913 : checkNode (4913 : NodeIndex) = true := by
  decide +kernel

private theorem node4914 : checkNode (4914 : NodeIndex) = true := by
  decide +kernel

private theorem node4915 : checkNode (4915 : NodeIndex) = true := by
  decide +kernel

private theorem node4916 : checkNode (4916 : NodeIndex) = true := by
  decide +kernel

private theorem node4917 : checkNode (4917 : NodeIndex) = true := by
  decide +kernel

private theorem node4918 : checkNode (4918 : NodeIndex) = true := by
  decide +kernel

private theorem node4919 : checkNode (4919 : NodeIndex) = true := by
  decide +kernel

private theorem node4920 : checkNode (4920 : NodeIndex) = true := by
  decide +kernel

private theorem node4921 : checkNode (4921 : NodeIndex) = true := by
  decide +kernel

private theorem node4922 : checkNode (4922 : NodeIndex) = true := by
  decide +kernel

private theorem node4923 : checkNode (4923 : NodeIndex) = true := by
  decide +kernel

private theorem node4924 : checkNode (4924 : NodeIndex) = true := by
  decide +kernel

private theorem node4925 : checkNode (4925 : NodeIndex) = true := by
  decide +kernel

private theorem node4926 : checkNode (4926 : NodeIndex) = true := by
  decide +kernel

private theorem node4927 : checkNode (4927 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock153 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4896 + i.val)) = true := by
  fin_cases i
  · exact node4896
  · exact node4897
  · exact node4898
  · exact node4899
  · exact node4900
  · exact node4901
  · exact node4902
  · exact node4903
  · exact node4904
  · exact node4905
  · exact node4906
  · exact node4907
  · exact node4908
  · exact node4909
  · exact node4910
  · exact node4911
  · exact node4912
  · exact node4913
  · exact node4914
  · exact node4915
  · exact node4916
  · exact node4917
  · exact node4918
  · exact node4919
  · exact node4920
  · exact node4921
  · exact node4922
  · exact node4923
  · exact node4924
  · exact node4925
  · exact node4926
  · exact node4927

end Brent.Paper2.JetCertificate
