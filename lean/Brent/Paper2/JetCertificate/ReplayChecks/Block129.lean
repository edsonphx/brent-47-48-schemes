import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4128,4160). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4128 : checkNode (4128 : NodeIndex) = true := by
  decide +kernel

private theorem node4129 : checkNode (4129 : NodeIndex) = true := by
  decide +kernel

private theorem node4130 : checkNode (4130 : NodeIndex) = true := by
  decide +kernel

private theorem node4131 : checkNode (4131 : NodeIndex) = true := by
  decide +kernel

private theorem node4132 : checkNode (4132 : NodeIndex) = true := by
  decide +kernel

private theorem node4133 : checkNode (4133 : NodeIndex) = true := by
  decide +kernel

private theorem node4134 : checkNode (4134 : NodeIndex) = true := by
  decide +kernel

private theorem node4135 : checkNode (4135 : NodeIndex) = true := by
  decide +kernel

private theorem node4136 : checkNode (4136 : NodeIndex) = true := by
  decide +kernel

private theorem node4137 : checkNode (4137 : NodeIndex) = true := by
  decide +kernel

private theorem node4138 : checkNode (4138 : NodeIndex) = true := by
  decide +kernel

private theorem node4139 : checkNode (4139 : NodeIndex) = true := by
  decide +kernel

private theorem node4140 : checkNode (4140 : NodeIndex) = true := by
  decide +kernel

private theorem node4141 : checkNode (4141 : NodeIndex) = true := by
  decide +kernel

private theorem node4142 : checkNode (4142 : NodeIndex) = true := by
  decide +kernel

private theorem node4143 : checkNode (4143 : NodeIndex) = true := by
  decide +kernel

private theorem node4144 : checkNode (4144 : NodeIndex) = true := by
  decide +kernel

private theorem node4145 : checkNode (4145 : NodeIndex) = true := by
  decide +kernel

private theorem node4146 : checkNode (4146 : NodeIndex) = true := by
  decide +kernel

private theorem node4147 : checkNode (4147 : NodeIndex) = true := by
  decide +kernel

private theorem node4148 : checkNode (4148 : NodeIndex) = true := by
  decide +kernel

private theorem node4149 : checkNode (4149 : NodeIndex) = true := by
  decide +kernel

private theorem node4150 : checkNode (4150 : NodeIndex) = true := by
  decide +kernel

private theorem node4151 : checkNode (4151 : NodeIndex) = true := by
  decide +kernel

private theorem node4152 : checkNode (4152 : NodeIndex) = true := by
  decide +kernel

private theorem node4153 : checkNode (4153 : NodeIndex) = true := by
  decide +kernel

private theorem node4154 : checkNode (4154 : NodeIndex) = true := by
  decide +kernel

private theorem node4155 : checkNode (4155 : NodeIndex) = true := by
  decide +kernel

private theorem node4156 : checkNode (4156 : NodeIndex) = true := by
  decide +kernel

private theorem node4157 : checkNode (4157 : NodeIndex) = true := by
  decide +kernel

private theorem node4158 : checkNode (4158 : NodeIndex) = true := by
  decide +kernel

private theorem node4159 : checkNode (4159 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock129 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4128 + i.val)) = true := by
  fin_cases i
  · exact node4128
  · exact node4129
  · exact node4130
  · exact node4131
  · exact node4132
  · exact node4133
  · exact node4134
  · exact node4135
  · exact node4136
  · exact node4137
  · exact node4138
  · exact node4139
  · exact node4140
  · exact node4141
  · exact node4142
  · exact node4143
  · exact node4144
  · exact node4145
  · exact node4146
  · exact node4147
  · exact node4148
  · exact node4149
  · exact node4150
  · exact node4151
  · exact node4152
  · exact node4153
  · exact node4154
  · exact node4155
  · exact node4156
  · exact node4157
  · exact node4158
  · exact node4159

end Brent.Paper2.JetCertificate
