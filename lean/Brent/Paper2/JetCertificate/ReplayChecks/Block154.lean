import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4928,4960). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4928 : checkNode (4928 : NodeIndex) = true := by
  decide +kernel

private theorem node4929 : checkNode (4929 : NodeIndex) = true := by
  decide +kernel

private theorem node4930 : checkNode (4930 : NodeIndex) = true := by
  decide +kernel

private theorem node4931 : checkNode (4931 : NodeIndex) = true := by
  decide +kernel

private theorem node4932 : checkNode (4932 : NodeIndex) = true := by
  decide +kernel

private theorem node4933 : checkNode (4933 : NodeIndex) = true := by
  decide +kernel

private theorem node4934 : checkNode (4934 : NodeIndex) = true := by
  decide +kernel

private theorem node4935 : checkNode (4935 : NodeIndex) = true := by
  decide +kernel

private theorem node4936 : checkNode (4936 : NodeIndex) = true := by
  decide +kernel

private theorem node4937 : checkNode (4937 : NodeIndex) = true := by
  decide +kernel

private theorem node4938 : checkNode (4938 : NodeIndex) = true := by
  decide +kernel

private theorem node4939 : checkNode (4939 : NodeIndex) = true := by
  decide +kernel

private theorem node4940 : checkNode (4940 : NodeIndex) = true := by
  decide +kernel

private theorem node4941 : checkNode (4941 : NodeIndex) = true := by
  decide +kernel

private theorem node4942 : checkNode (4942 : NodeIndex) = true := by
  decide +kernel

private theorem node4943 : checkNode (4943 : NodeIndex) = true := by
  decide +kernel

private theorem node4944 : checkNode (4944 : NodeIndex) = true := by
  decide +kernel

private theorem node4945 : checkNode (4945 : NodeIndex) = true := by
  decide +kernel

private theorem node4946 : checkNode (4946 : NodeIndex) = true := by
  decide +kernel

private theorem node4947 : checkNode (4947 : NodeIndex) = true := by
  decide +kernel

private theorem node4948 : checkNode (4948 : NodeIndex) = true := by
  decide +kernel

private theorem node4949 : checkNode (4949 : NodeIndex) = true := by
  decide +kernel

private theorem node4950 : checkNode (4950 : NodeIndex) = true := by
  decide +kernel

private theorem node4951 : checkNode (4951 : NodeIndex) = true := by
  decide +kernel

private theorem node4952 : checkNode (4952 : NodeIndex) = true := by
  decide +kernel

private theorem node4953 : checkNode (4953 : NodeIndex) = true := by
  decide +kernel

private theorem node4954 : checkNode (4954 : NodeIndex) = true := by
  decide +kernel

private theorem node4955 : checkNode (4955 : NodeIndex) = true := by
  decide +kernel

private theorem node4956 : checkNode (4956 : NodeIndex) = true := by
  decide +kernel

private theorem node4957 : checkNode (4957 : NodeIndex) = true := by
  decide +kernel

private theorem node4958 : checkNode (4958 : NodeIndex) = true := by
  decide +kernel

private theorem node4959 : checkNode (4959 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock154 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4928 + i.val)) = true := by
  fin_cases i
  · exact node4928
  · exact node4929
  · exact node4930
  · exact node4931
  · exact node4932
  · exact node4933
  · exact node4934
  · exact node4935
  · exact node4936
  · exact node4937
  · exact node4938
  · exact node4939
  · exact node4940
  · exact node4941
  · exact node4942
  · exact node4943
  · exact node4944
  · exact node4945
  · exact node4946
  · exact node4947
  · exact node4948
  · exact node4949
  · exact node4950
  · exact node4951
  · exact node4952
  · exact node4953
  · exact node4954
  · exact node4955
  · exact node4956
  · exact node4957
  · exact node4958
  · exact node4959

end Brent.Paper2.JetCertificate
