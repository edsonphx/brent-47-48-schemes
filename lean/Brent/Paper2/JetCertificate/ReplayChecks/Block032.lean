import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1024,1056). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1024 : checkNode (1024 : NodeIndex) = true := by
  decide +kernel

private theorem node1025 : checkNode (1025 : NodeIndex) = true := by
  decide +kernel

private theorem node1026 : checkNode (1026 : NodeIndex) = true := by
  decide +kernel

private theorem node1027 : checkNode (1027 : NodeIndex) = true := by
  decide +kernel

private theorem node1028 : checkNode (1028 : NodeIndex) = true := by
  decide +kernel

private theorem node1029 : checkNode (1029 : NodeIndex) = true := by
  decide +kernel

private theorem node1030 : checkNode (1030 : NodeIndex) = true := by
  decide +kernel

private theorem node1031 : checkNode (1031 : NodeIndex) = true := by
  decide +kernel

private theorem node1032 : checkNode (1032 : NodeIndex) = true := by
  decide +kernel

private theorem node1033 : checkNode (1033 : NodeIndex) = true := by
  decide +kernel

private theorem node1034 : checkNode (1034 : NodeIndex) = true := by
  decide +kernel

private theorem node1035 : checkNode (1035 : NodeIndex) = true := by
  decide +kernel

private theorem node1036 : checkNode (1036 : NodeIndex) = true := by
  decide +kernel

private theorem node1037 : checkNode (1037 : NodeIndex) = true := by
  decide +kernel

private theorem node1038 : checkNode (1038 : NodeIndex) = true := by
  decide +kernel

private theorem node1039 : checkNode (1039 : NodeIndex) = true := by
  decide +kernel

private theorem node1040 : checkNode (1040 : NodeIndex) = true := by
  decide +kernel

private theorem node1041 : checkNode (1041 : NodeIndex) = true := by
  decide +kernel

private theorem node1042 : checkNode (1042 : NodeIndex) = true := by
  decide +kernel

private theorem node1043 : checkNode (1043 : NodeIndex) = true := by
  decide +kernel

private theorem node1044 : checkNode (1044 : NodeIndex) = true := by
  decide +kernel

private theorem node1045 : checkNode (1045 : NodeIndex) = true := by
  decide +kernel

private theorem node1046 : checkNode (1046 : NodeIndex) = true := by
  decide +kernel

private theorem node1047 : checkNode (1047 : NodeIndex) = true := by
  decide +kernel

private theorem node1048 : checkNode (1048 : NodeIndex) = true := by
  decide +kernel

private theorem node1049 : checkNode (1049 : NodeIndex) = true := by
  decide +kernel

private theorem node1050 : checkNode (1050 : NodeIndex) = true := by
  decide +kernel

private theorem node1051 : checkNode (1051 : NodeIndex) = true := by
  decide +kernel

private theorem node1052 : checkNode (1052 : NodeIndex) = true := by
  decide +kernel

private theorem node1053 : checkNode (1053 : NodeIndex) = true := by
  decide +kernel

private theorem node1054 : checkNode (1054 : NodeIndex) = true := by
  decide +kernel

private theorem node1055 : checkNode (1055 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock032 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1024 + i.val)) = true := by
  fin_cases i
  · exact node1024
  · exact node1025
  · exact node1026
  · exact node1027
  · exact node1028
  · exact node1029
  · exact node1030
  · exact node1031
  · exact node1032
  · exact node1033
  · exact node1034
  · exact node1035
  · exact node1036
  · exact node1037
  · exact node1038
  · exact node1039
  · exact node1040
  · exact node1041
  · exact node1042
  · exact node1043
  · exact node1044
  · exact node1045
  · exact node1046
  · exact node1047
  · exact node1048
  · exact node1049
  · exact node1050
  · exact node1051
  · exact node1052
  · exact node1053
  · exact node1054
  · exact node1055

end Brent.Paper2.JetCertificate
