import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1056,1088). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1056 : checkNode (1056 : NodeIndex) = true := by
  decide +kernel

private theorem node1057 : checkNode (1057 : NodeIndex) = true := by
  decide +kernel

private theorem node1058 : checkNode (1058 : NodeIndex) = true := by
  decide +kernel

private theorem node1059 : checkNode (1059 : NodeIndex) = true := by
  decide +kernel

private theorem node1060 : checkNode (1060 : NodeIndex) = true := by
  decide +kernel

private theorem node1061 : checkNode (1061 : NodeIndex) = true := by
  decide +kernel

private theorem node1062 : checkNode (1062 : NodeIndex) = true := by
  decide +kernel

private theorem node1063 : checkNode (1063 : NodeIndex) = true := by
  decide +kernel

private theorem node1064 : checkNode (1064 : NodeIndex) = true := by
  decide +kernel

private theorem node1065 : checkNode (1065 : NodeIndex) = true := by
  decide +kernel

private theorem node1066 : checkNode (1066 : NodeIndex) = true := by
  decide +kernel

private theorem node1067 : checkNode (1067 : NodeIndex) = true := by
  decide +kernel

private theorem node1068 : checkNode (1068 : NodeIndex) = true := by
  decide +kernel

private theorem node1069 : checkNode (1069 : NodeIndex) = true := by
  decide +kernel

private theorem node1070 : checkNode (1070 : NodeIndex) = true := by
  decide +kernel

private theorem node1071 : checkNode (1071 : NodeIndex) = true := by
  decide +kernel

private theorem node1072 : checkNode (1072 : NodeIndex) = true := by
  decide +kernel

private theorem node1073 : checkNode (1073 : NodeIndex) = true := by
  decide +kernel

private theorem node1074 : checkNode (1074 : NodeIndex) = true := by
  decide +kernel

private theorem node1075 : checkNode (1075 : NodeIndex) = true := by
  decide +kernel

private theorem node1076 : checkNode (1076 : NodeIndex) = true := by
  decide +kernel

private theorem node1077 : checkNode (1077 : NodeIndex) = true := by
  decide +kernel

private theorem node1078 : checkNode (1078 : NodeIndex) = true := by
  decide +kernel

private theorem node1079 : checkNode (1079 : NodeIndex) = true := by
  decide +kernel

private theorem node1080 : checkNode (1080 : NodeIndex) = true := by
  decide +kernel

private theorem node1081 : checkNode (1081 : NodeIndex) = true := by
  decide +kernel

private theorem node1082 : checkNode (1082 : NodeIndex) = true := by
  decide +kernel

private theorem node1083 : checkNode (1083 : NodeIndex) = true := by
  decide +kernel

private theorem node1084 : checkNode (1084 : NodeIndex) = true := by
  decide +kernel

private theorem node1085 : checkNode (1085 : NodeIndex) = true := by
  decide +kernel

private theorem node1086 : checkNode (1086 : NodeIndex) = true := by
  decide +kernel

private theorem node1087 : checkNode (1087 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock033 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1056 + i.val)) = true := by
  fin_cases i
  · exact node1056
  · exact node1057
  · exact node1058
  · exact node1059
  · exact node1060
  · exact node1061
  · exact node1062
  · exact node1063
  · exact node1064
  · exact node1065
  · exact node1066
  · exact node1067
  · exact node1068
  · exact node1069
  · exact node1070
  · exact node1071
  · exact node1072
  · exact node1073
  · exact node1074
  · exact node1075
  · exact node1076
  · exact node1077
  · exact node1078
  · exact node1079
  · exact node1080
  · exact node1081
  · exact node1082
  · exact node1083
  · exact node1084
  · exact node1085
  · exact node1086
  · exact node1087

end Brent.Paper2.JetCertificate
