import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3968,4000). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3968 : checkNode (3968 : NodeIndex) = true := by
  decide +kernel

private theorem node3969 : checkNode (3969 : NodeIndex) = true := by
  decide +kernel

private theorem node3970 : checkNode (3970 : NodeIndex) = true := by
  decide +kernel

private theorem node3971 : checkNode (3971 : NodeIndex) = true := by
  decide +kernel

private theorem node3972 : checkNode (3972 : NodeIndex) = true := by
  decide +kernel

private theorem node3973 : checkNode (3973 : NodeIndex) = true := by
  decide +kernel

private theorem node3974 : checkNode (3974 : NodeIndex) = true := by
  decide +kernel

private theorem node3975 : checkNode (3975 : NodeIndex) = true := by
  decide +kernel

private theorem node3976 : checkNode (3976 : NodeIndex) = true := by
  decide +kernel

private theorem node3977 : checkNode (3977 : NodeIndex) = true := by
  decide +kernel

private theorem node3978 : checkNode (3978 : NodeIndex) = true := by
  decide +kernel

private theorem node3979 : checkNode (3979 : NodeIndex) = true := by
  decide +kernel

private theorem node3980 : checkNode (3980 : NodeIndex) = true := by
  decide +kernel

private theorem node3981 : checkNode (3981 : NodeIndex) = true := by
  decide +kernel

private theorem node3982 : checkNode (3982 : NodeIndex) = true := by
  decide +kernel

private theorem node3983 : checkNode (3983 : NodeIndex) = true := by
  decide +kernel

private theorem node3984 : checkNode (3984 : NodeIndex) = true := by
  decide +kernel

private theorem node3985 : checkNode (3985 : NodeIndex) = true := by
  decide +kernel

private theorem node3986 : checkNode (3986 : NodeIndex) = true := by
  decide +kernel

private theorem node3987 : checkNode (3987 : NodeIndex) = true := by
  decide +kernel

private theorem node3988 : checkNode (3988 : NodeIndex) = true := by
  decide +kernel

private theorem node3989 : checkNode (3989 : NodeIndex) = true := by
  decide +kernel

private theorem node3990 : checkNode (3990 : NodeIndex) = true := by
  decide +kernel

private theorem node3991 : checkNode (3991 : NodeIndex) = true := by
  decide +kernel

private theorem node3992 : checkNode (3992 : NodeIndex) = true := by
  decide +kernel

private theorem node3993 : checkNode (3993 : NodeIndex) = true := by
  decide +kernel

private theorem node3994 : checkNode (3994 : NodeIndex) = true := by
  decide +kernel

private theorem node3995 : checkNode (3995 : NodeIndex) = true := by
  decide +kernel

private theorem node3996 : checkNode (3996 : NodeIndex) = true := by
  decide +kernel

private theorem node3997 : checkNode (3997 : NodeIndex) = true := by
  decide +kernel

private theorem node3998 : checkNode (3998 : NodeIndex) = true := by
  decide +kernel

private theorem node3999 : checkNode (3999 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock124 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3968 + i.val)) = true := by
  fin_cases i
  · exact node3968
  · exact node3969
  · exact node3970
  · exact node3971
  · exact node3972
  · exact node3973
  · exact node3974
  · exact node3975
  · exact node3976
  · exact node3977
  · exact node3978
  · exact node3979
  · exact node3980
  · exact node3981
  · exact node3982
  · exact node3983
  · exact node3984
  · exact node3985
  · exact node3986
  · exact node3987
  · exact node3988
  · exact node3989
  · exact node3990
  · exact node3991
  · exact node3992
  · exact node3993
  · exact node3994
  · exact node3995
  · exact node3996
  · exact node3997
  · exact node3998
  · exact node3999

end Brent.Paper2.JetCertificate
