import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [160,192). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0160 : checkNode (160 : NodeIndex) = true := by
  decide +kernel

private theorem node0161 : checkNode (161 : NodeIndex) = true := by
  decide +kernel

private theorem node0162 : checkNode (162 : NodeIndex) = true := by
  decide +kernel

private theorem node0163 : checkNode (163 : NodeIndex) = true := by
  decide +kernel

private theorem node0164 : checkNode (164 : NodeIndex) = true := by
  decide +kernel

private theorem node0165 : checkNode (165 : NodeIndex) = true := by
  decide +kernel

private theorem node0166 : checkNode (166 : NodeIndex) = true := by
  decide +kernel

private theorem node0167 : checkNode (167 : NodeIndex) = true := by
  decide +kernel

private theorem node0168 : checkNode (168 : NodeIndex) = true := by
  decide +kernel

private theorem node0169 : checkNode (169 : NodeIndex) = true := by
  decide +kernel

private theorem node0170 : checkNode (170 : NodeIndex) = true := by
  decide +kernel

private theorem node0171 : checkNode (171 : NodeIndex) = true := by
  decide +kernel

private theorem node0172 : checkNode (172 : NodeIndex) = true := by
  decide +kernel

private theorem node0173 : checkNode (173 : NodeIndex) = true := by
  decide +kernel

private theorem node0174 : checkNode (174 : NodeIndex) = true := by
  decide +kernel

private theorem node0175 : checkNode (175 : NodeIndex) = true := by
  decide +kernel

private theorem node0176 : checkNode (176 : NodeIndex) = true := by
  decide +kernel

private theorem node0177 : checkNode (177 : NodeIndex) = true := by
  decide +kernel

private theorem node0178 : checkNode (178 : NodeIndex) = true := by
  decide +kernel

private theorem node0179 : checkNode (179 : NodeIndex) = true := by
  decide +kernel

private theorem node0180 : checkNode (180 : NodeIndex) = true := by
  decide +kernel

private theorem node0181 : checkNode (181 : NodeIndex) = true := by
  decide +kernel

private theorem node0182 : checkNode (182 : NodeIndex) = true := by
  decide +kernel

private theorem node0183 : checkNode (183 : NodeIndex) = true := by
  decide +kernel

private theorem node0184 : checkNode (184 : NodeIndex) = true := by
  decide +kernel

private theorem node0185 : checkNode (185 : NodeIndex) = true := by
  decide +kernel

private theorem node0186 : checkNode (186 : NodeIndex) = true := by
  decide +kernel

private theorem node0187 : checkNode (187 : NodeIndex) = true := by
  decide +kernel

private theorem node0188 : checkNode (188 : NodeIndex) = true := by
  decide +kernel

private theorem node0189 : checkNode (189 : NodeIndex) = true := by
  decide +kernel

private theorem node0190 : checkNode (190 : NodeIndex) = true := by
  decide +kernel

private theorem node0191 : checkNode (191 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock005 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (160 + i.val)) = true := by
  fin_cases i
  · exact node0160
  · exact node0161
  · exact node0162
  · exact node0163
  · exact node0164
  · exact node0165
  · exact node0166
  · exact node0167
  · exact node0168
  · exact node0169
  · exact node0170
  · exact node0171
  · exact node0172
  · exact node0173
  · exact node0174
  · exact node0175
  · exact node0176
  · exact node0177
  · exact node0178
  · exact node0179
  · exact node0180
  · exact node0181
  · exact node0182
  · exact node0183
  · exact node0184
  · exact node0185
  · exact node0186
  · exact node0187
  · exact node0188
  · exact node0189
  · exact node0190
  · exact node0191

end Brent.Paper2.JetCertificate
