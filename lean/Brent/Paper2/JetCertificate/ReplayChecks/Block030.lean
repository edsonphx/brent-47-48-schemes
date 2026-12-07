import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [960,992). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0960 : checkNode (960 : NodeIndex) = true := by
  decide +kernel

private theorem node0961 : checkNode (961 : NodeIndex) = true := by
  decide +kernel

private theorem node0962 : checkNode (962 : NodeIndex) = true := by
  decide +kernel

private theorem node0963 : checkNode (963 : NodeIndex) = true := by
  decide +kernel

private theorem node0964 : checkNode (964 : NodeIndex) = true := by
  decide +kernel

private theorem node0965 : checkNode (965 : NodeIndex) = true := by
  decide +kernel

private theorem node0966 : checkNode (966 : NodeIndex) = true := by
  decide +kernel

private theorem node0967 : checkNode (967 : NodeIndex) = true := by
  decide +kernel

private theorem node0968 : checkNode (968 : NodeIndex) = true := by
  decide +kernel

private theorem node0969 : checkNode (969 : NodeIndex) = true := by
  decide +kernel

private theorem node0970 : checkNode (970 : NodeIndex) = true := by
  decide +kernel

private theorem node0971 : checkNode (971 : NodeIndex) = true := by
  decide +kernel

private theorem node0972 : checkNode (972 : NodeIndex) = true := by
  decide +kernel

private theorem node0973 : checkNode (973 : NodeIndex) = true := by
  decide +kernel

private theorem node0974 : checkNode (974 : NodeIndex) = true := by
  decide +kernel

private theorem node0975 : checkNode (975 : NodeIndex) = true := by
  decide +kernel

private theorem node0976 : checkNode (976 : NodeIndex) = true := by
  decide +kernel

private theorem node0977 : checkNode (977 : NodeIndex) = true := by
  decide +kernel

private theorem node0978 : checkNode (978 : NodeIndex) = true := by
  decide +kernel

private theorem node0979 : checkNode (979 : NodeIndex) = true := by
  decide +kernel

private theorem node0980 : checkNode (980 : NodeIndex) = true := by
  decide +kernel

private theorem node0981 : checkNode (981 : NodeIndex) = true := by
  decide +kernel

private theorem node0982 : checkNode (982 : NodeIndex) = true := by
  decide +kernel

private theorem node0983 : checkNode (983 : NodeIndex) = true := by
  decide +kernel

private theorem node0984 : checkNode (984 : NodeIndex) = true := by
  decide +kernel

private theorem node0985 : checkNode (985 : NodeIndex) = true := by
  decide +kernel

private theorem node0986 : checkNode (986 : NodeIndex) = true := by
  decide +kernel

private theorem node0987 : checkNode (987 : NodeIndex) = true := by
  decide +kernel

private theorem node0988 : checkNode (988 : NodeIndex) = true := by
  decide +kernel

private theorem node0989 : checkNode (989 : NodeIndex) = true := by
  decide +kernel

private theorem node0990 : checkNode (990 : NodeIndex) = true := by
  decide +kernel

private theorem node0991 : checkNode (991 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock030 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (960 + i.val)) = true := by
  fin_cases i
  · exact node0960
  · exact node0961
  · exact node0962
  · exact node0963
  · exact node0964
  · exact node0965
  · exact node0966
  · exact node0967
  · exact node0968
  · exact node0969
  · exact node0970
  · exact node0971
  · exact node0972
  · exact node0973
  · exact node0974
  · exact node0975
  · exact node0976
  · exact node0977
  · exact node0978
  · exact node0979
  · exact node0980
  · exact node0981
  · exact node0982
  · exact node0983
  · exact node0984
  · exact node0985
  · exact node0986
  · exact node0987
  · exact node0988
  · exact node0989
  · exact node0990
  · exact node0991

end Brent.Paper2.JetCertificate
