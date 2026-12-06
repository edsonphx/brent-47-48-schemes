import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4096,4128). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4096 : checkNode (4096 : NodeIndex) = true := by
  decide +kernel

private theorem node4097 : checkNode (4097 : NodeIndex) = true := by
  decide +kernel

private theorem node4098 : checkNode (4098 : NodeIndex) = true := by
  decide +kernel

private theorem node4099 : checkNode (4099 : NodeIndex) = true := by
  decide +kernel

private theorem node4100 : checkNode (4100 : NodeIndex) = true := by
  decide +kernel

private theorem node4101 : checkNode (4101 : NodeIndex) = true := by
  decide +kernel

private theorem node4102 : checkNode (4102 : NodeIndex) = true := by
  decide +kernel

private theorem node4103 : checkNode (4103 : NodeIndex) = true := by
  decide +kernel

private theorem node4104 : checkNode (4104 : NodeIndex) = true := by
  decide +kernel

private theorem node4105 : checkNode (4105 : NodeIndex) = true := by
  decide +kernel

private theorem node4106 : checkNode (4106 : NodeIndex) = true := by
  decide +kernel

private theorem node4107 : checkNode (4107 : NodeIndex) = true := by
  decide +kernel

private theorem node4108 : checkNode (4108 : NodeIndex) = true := by
  decide +kernel

private theorem node4109 : checkNode (4109 : NodeIndex) = true := by
  decide +kernel

private theorem node4110 : checkNode (4110 : NodeIndex) = true := by
  decide +kernel

private theorem node4111 : checkNode (4111 : NodeIndex) = true := by
  decide +kernel

private theorem node4112 : checkNode (4112 : NodeIndex) = true := by
  decide +kernel

private theorem node4113 : checkNode (4113 : NodeIndex) = true := by
  decide +kernel

private theorem node4114 : checkNode (4114 : NodeIndex) = true := by
  decide +kernel

private theorem node4115 : checkNode (4115 : NodeIndex) = true := by
  decide +kernel

private theorem node4116 : checkNode (4116 : NodeIndex) = true := by
  decide +kernel

private theorem node4117 : checkNode (4117 : NodeIndex) = true := by
  decide +kernel

private theorem node4118 : checkNode (4118 : NodeIndex) = true := by
  decide +kernel

private theorem node4119 : checkNode (4119 : NodeIndex) = true := by
  decide +kernel

private theorem node4120 : checkNode (4120 : NodeIndex) = true := by
  decide +kernel

private theorem node4121 : checkNode (4121 : NodeIndex) = true := by
  decide +kernel

private theorem node4122 : checkNode (4122 : NodeIndex) = true := by
  decide +kernel

private theorem node4123 : checkNode (4123 : NodeIndex) = true := by
  decide +kernel

private theorem node4124 : checkNode (4124 : NodeIndex) = true := by
  decide +kernel

private theorem node4125 : checkNode (4125 : NodeIndex) = true := by
  decide +kernel

private theorem node4126 : checkNode (4126 : NodeIndex) = true := by
  decide +kernel

private theorem node4127 : checkNode (4127 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock128 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4096 + i.val)) = true := by
  fin_cases i
  · exact node4096
  · exact node4097
  · exact node4098
  · exact node4099
  · exact node4100
  · exact node4101
  · exact node4102
  · exact node4103
  · exact node4104
  · exact node4105
  · exact node4106
  · exact node4107
  · exact node4108
  · exact node4109
  · exact node4110
  · exact node4111
  · exact node4112
  · exact node4113
  · exact node4114
  · exact node4115
  · exact node4116
  · exact node4117
  · exact node4118
  · exact node4119
  · exact node4120
  · exact node4121
  · exact node4122
  · exact node4123
  · exact node4124
  · exact node4125
  · exact node4126
  · exact node4127

end Brent.Paper2.JetCertificate
