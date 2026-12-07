import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4960,4992). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4960 : checkNode (4960 : NodeIndex) = true := by
  decide +kernel

private theorem node4961 : checkNode (4961 : NodeIndex) = true := by
  decide +kernel

private theorem node4962 : checkNode (4962 : NodeIndex) = true := by
  decide +kernel

private theorem node4963 : checkNode (4963 : NodeIndex) = true := by
  decide +kernel

private theorem node4964 : checkNode (4964 : NodeIndex) = true := by
  decide +kernel

private theorem node4965 : checkNode (4965 : NodeIndex) = true := by
  decide +kernel

private theorem node4966 : checkNode (4966 : NodeIndex) = true := by
  decide +kernel

private theorem node4967 : checkNode (4967 : NodeIndex) = true := by
  decide +kernel

private theorem node4968 : checkNode (4968 : NodeIndex) = true := by
  decide +kernel

private theorem node4969 : checkNode (4969 : NodeIndex) = true := by
  decide +kernel

private theorem node4970 : checkNode (4970 : NodeIndex) = true := by
  decide +kernel

private theorem node4971 : checkNode (4971 : NodeIndex) = true := by
  decide +kernel

private theorem node4972 : checkNode (4972 : NodeIndex) = true := by
  decide +kernel

private theorem node4973 : checkNode (4973 : NodeIndex) = true := by
  decide +kernel

private theorem node4974 : checkNode (4974 : NodeIndex) = true := by
  decide +kernel

private theorem node4975 : checkNode (4975 : NodeIndex) = true := by
  decide +kernel

private theorem node4976 : checkNode (4976 : NodeIndex) = true := by
  decide +kernel

private theorem node4977 : checkNode (4977 : NodeIndex) = true := by
  decide +kernel

private theorem node4978 : checkNode (4978 : NodeIndex) = true := by
  decide +kernel

private theorem node4979 : checkNode (4979 : NodeIndex) = true := by
  decide +kernel

private theorem node4980 : checkNode (4980 : NodeIndex) = true := by
  decide +kernel

private theorem node4981 : checkNode (4981 : NodeIndex) = true := by
  decide +kernel

private theorem node4982 : checkNode (4982 : NodeIndex) = true := by
  decide +kernel

private theorem node4983 : checkNode (4983 : NodeIndex) = true := by
  decide +kernel

private theorem node4984 : checkNode (4984 : NodeIndex) = true := by
  decide +kernel

private theorem node4985 : checkNode (4985 : NodeIndex) = true := by
  decide +kernel

private theorem node4986 : checkNode (4986 : NodeIndex) = true := by
  decide +kernel

private theorem node4987 : checkNode (4987 : NodeIndex) = true := by
  decide +kernel

private theorem node4988 : checkNode (4988 : NodeIndex) = true := by
  decide +kernel

private theorem node4989 : checkNode (4989 : NodeIndex) = true := by
  decide +kernel

private theorem node4990 : checkNode (4990 : NodeIndex) = true := by
  decide +kernel

private theorem node4991 : checkNode (4991 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock155 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4960 + i.val)) = true := by
  fin_cases i
  · exact node4960
  · exact node4961
  · exact node4962
  · exact node4963
  · exact node4964
  · exact node4965
  · exact node4966
  · exact node4967
  · exact node4968
  · exact node4969
  · exact node4970
  · exact node4971
  · exact node4972
  · exact node4973
  · exact node4974
  · exact node4975
  · exact node4976
  · exact node4977
  · exact node4978
  · exact node4979
  · exact node4980
  · exact node4981
  · exact node4982
  · exact node4983
  · exact node4984
  · exact node4985
  · exact node4986
  · exact node4987
  · exact node4988
  · exact node4989
  · exact node4990
  · exact node4991

end Brent.Paper2.JetCertificate
