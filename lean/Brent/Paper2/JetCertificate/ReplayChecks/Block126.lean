import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4032,4064). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4032 : checkNode (4032 : NodeIndex) = true := by
  decide +kernel

private theorem node4033 : checkNode (4033 : NodeIndex) = true := by
  decide +kernel

private theorem node4034 : checkNode (4034 : NodeIndex) = true := by
  decide +kernel

private theorem node4035 : checkNode (4035 : NodeIndex) = true := by
  decide +kernel

private theorem node4036 : checkNode (4036 : NodeIndex) = true := by
  decide +kernel

private theorem node4037 : checkNode (4037 : NodeIndex) = true := by
  decide +kernel

private theorem node4038 : checkNode (4038 : NodeIndex) = true := by
  decide +kernel

private theorem node4039 : checkNode (4039 : NodeIndex) = true := by
  decide +kernel

private theorem node4040 : checkNode (4040 : NodeIndex) = true := by
  decide +kernel

private theorem node4041 : checkNode (4041 : NodeIndex) = true := by
  decide +kernel

private theorem node4042 : checkNode (4042 : NodeIndex) = true := by
  decide +kernel

private theorem node4043 : checkNode (4043 : NodeIndex) = true := by
  decide +kernel

private theorem node4044 : checkNode (4044 : NodeIndex) = true := by
  decide +kernel

private theorem node4045 : checkNode (4045 : NodeIndex) = true := by
  decide +kernel

private theorem node4046 : checkNode (4046 : NodeIndex) = true := by
  decide +kernel

private theorem node4047 : checkNode (4047 : NodeIndex) = true := by
  decide +kernel

private theorem node4048 : checkNode (4048 : NodeIndex) = true := by
  decide +kernel

private theorem node4049 : checkNode (4049 : NodeIndex) = true := by
  decide +kernel

private theorem node4050 : checkNode (4050 : NodeIndex) = true := by
  decide +kernel

private theorem node4051 : checkNode (4051 : NodeIndex) = true := by
  decide +kernel

private theorem node4052 : checkNode (4052 : NodeIndex) = true := by
  decide +kernel

private theorem node4053 : checkNode (4053 : NodeIndex) = true := by
  decide +kernel

private theorem node4054 : checkNode (4054 : NodeIndex) = true := by
  decide +kernel

private theorem node4055 : checkNode (4055 : NodeIndex) = true := by
  decide +kernel

private theorem node4056 : checkNode (4056 : NodeIndex) = true := by
  decide +kernel

private theorem node4057 : checkNode (4057 : NodeIndex) = true := by
  decide +kernel

private theorem node4058 : checkNode (4058 : NodeIndex) = true := by
  decide +kernel

private theorem node4059 : checkNode (4059 : NodeIndex) = true := by
  decide +kernel

private theorem node4060 : checkNode (4060 : NodeIndex) = true := by
  decide +kernel

private theorem node4061 : checkNode (4061 : NodeIndex) = true := by
  decide +kernel

private theorem node4062 : checkNode (4062 : NodeIndex) = true := by
  decide +kernel

private theorem node4063 : checkNode (4063 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock126 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4032 + i.val)) = true := by
  fin_cases i
  · exact node4032
  · exact node4033
  · exact node4034
  · exact node4035
  · exact node4036
  · exact node4037
  · exact node4038
  · exact node4039
  · exact node4040
  · exact node4041
  · exact node4042
  · exact node4043
  · exact node4044
  · exact node4045
  · exact node4046
  · exact node4047
  · exact node4048
  · exact node4049
  · exact node4050
  · exact node4051
  · exact node4052
  · exact node4053
  · exact node4054
  · exact node4055
  · exact node4056
  · exact node4057
  · exact node4058
  · exact node4059
  · exact node4060
  · exact node4061
  · exact node4062
  · exact node4063

end Brent.Paper2.JetCertificate
