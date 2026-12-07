import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [128,160). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0128 : checkNode (128 : NodeIndex) = true := by
  decide +kernel

private theorem node0129 : checkNode (129 : NodeIndex) = true := by
  decide +kernel

private theorem node0130 : checkNode (130 : NodeIndex) = true := by
  decide +kernel

private theorem node0131 : checkNode (131 : NodeIndex) = true := by
  decide +kernel

private theorem node0132 : checkNode (132 : NodeIndex) = true := by
  decide +kernel

private theorem node0133 : checkNode (133 : NodeIndex) = true := by
  decide +kernel

private theorem node0134 : checkNode (134 : NodeIndex) = true := by
  decide +kernel

private theorem node0135 : checkNode (135 : NodeIndex) = true := by
  decide +kernel

private theorem node0136 : checkNode (136 : NodeIndex) = true := by
  decide +kernel

private theorem node0137 : checkNode (137 : NodeIndex) = true := by
  decide +kernel

private theorem node0138 : checkNode (138 : NodeIndex) = true := by
  decide +kernel

private theorem node0139 : checkNode (139 : NodeIndex) = true := by
  decide +kernel

private theorem node0140 : checkNode (140 : NodeIndex) = true := by
  decide +kernel

private theorem node0141 : checkNode (141 : NodeIndex) = true := by
  decide +kernel

private theorem node0142 : checkNode (142 : NodeIndex) = true := by
  decide +kernel

private theorem node0143 : checkNode (143 : NodeIndex) = true := by
  decide +kernel

private theorem node0144 : checkNode (144 : NodeIndex) = true := by
  decide +kernel

private theorem node0145 : checkNode (145 : NodeIndex) = true := by
  decide +kernel

private theorem node0146 : checkNode (146 : NodeIndex) = true := by
  decide +kernel

private theorem node0147 : checkNode (147 : NodeIndex) = true := by
  decide +kernel

private theorem node0148 : checkNode (148 : NodeIndex) = true := by
  decide +kernel

private theorem node0149 : checkNode (149 : NodeIndex) = true := by
  decide +kernel

private theorem node0150 : checkNode (150 : NodeIndex) = true := by
  decide +kernel

private theorem node0151 : checkNode (151 : NodeIndex) = true := by
  decide +kernel

private theorem node0152 : checkNode (152 : NodeIndex) = true := by
  decide +kernel

private theorem node0153 : checkNode (153 : NodeIndex) = true := by
  decide +kernel

private theorem node0154 : checkNode (154 : NodeIndex) = true := by
  decide +kernel

private theorem node0155 : checkNode (155 : NodeIndex) = true := by
  decide +kernel

private theorem node0156 : checkNode (156 : NodeIndex) = true := by
  decide +kernel

private theorem node0157 : checkNode (157 : NodeIndex) = true := by
  decide +kernel

private theorem node0158 : checkNode (158 : NodeIndex) = true := by
  decide +kernel

private theorem node0159 : checkNode (159 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock004 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (128 + i.val)) = true := by
  fin_cases i
  · exact node0128
  · exact node0129
  · exact node0130
  · exact node0131
  · exact node0132
  · exact node0133
  · exact node0134
  · exact node0135
  · exact node0136
  · exact node0137
  · exact node0138
  · exact node0139
  · exact node0140
  · exact node0141
  · exact node0142
  · exact node0143
  · exact node0144
  · exact node0145
  · exact node0146
  · exact node0147
  · exact node0148
  · exact node0149
  · exact node0150
  · exact node0151
  · exact node0152
  · exact node0153
  · exact node0154
  · exact node0155
  · exact node0156
  · exact node0157
  · exact node0158
  · exact node0159

end Brent.Paper2.JetCertificate
