import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4160,4192). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4160 : checkNode (4160 : NodeIndex) = true := by
  decide +kernel

private theorem node4161 : checkNode (4161 : NodeIndex) = true := by
  decide +kernel

private theorem node4162 : checkNode (4162 : NodeIndex) = true := by
  decide +kernel

private theorem node4163 : checkNode (4163 : NodeIndex) = true := by
  decide +kernel

private theorem node4164 : checkNode (4164 : NodeIndex) = true := by
  decide +kernel

private theorem node4165 : checkNode (4165 : NodeIndex) = true := by
  decide +kernel

private theorem node4166 : checkNode (4166 : NodeIndex) = true := by
  decide +kernel

private theorem node4167 : checkNode (4167 : NodeIndex) = true := by
  decide +kernel

private theorem node4168 : checkNode (4168 : NodeIndex) = true := by
  decide +kernel

private theorem node4169 : checkNode (4169 : NodeIndex) = true := by
  decide +kernel

private theorem node4170 : checkNode (4170 : NodeIndex) = true := by
  decide +kernel

private theorem node4171 : checkNode (4171 : NodeIndex) = true := by
  decide +kernel

private theorem node4172 : checkNode (4172 : NodeIndex) = true := by
  decide +kernel

private theorem node4173 : checkNode (4173 : NodeIndex) = true := by
  decide +kernel

private theorem node4174 : checkNode (4174 : NodeIndex) = true := by
  decide +kernel

private theorem node4175 : checkNode (4175 : NodeIndex) = true := by
  decide +kernel

private theorem node4176 : checkNode (4176 : NodeIndex) = true := by
  decide +kernel

private theorem node4177 : checkNode (4177 : NodeIndex) = true := by
  decide +kernel

private theorem node4178 : checkNode (4178 : NodeIndex) = true := by
  decide +kernel

private theorem node4179 : checkNode (4179 : NodeIndex) = true := by
  decide +kernel

private theorem node4180 : checkNode (4180 : NodeIndex) = true := by
  decide +kernel

private theorem node4181 : checkNode (4181 : NodeIndex) = true := by
  decide +kernel

private theorem node4182 : checkNode (4182 : NodeIndex) = true := by
  decide +kernel

private theorem node4183 : checkNode (4183 : NodeIndex) = true := by
  decide +kernel

private theorem node4184 : checkNode (4184 : NodeIndex) = true := by
  decide +kernel

private theorem node4185 : checkNode (4185 : NodeIndex) = true := by
  decide +kernel

private theorem node4186 : checkNode (4186 : NodeIndex) = true := by
  decide +kernel

private theorem node4187 : checkNode (4187 : NodeIndex) = true := by
  decide +kernel

private theorem node4188 : checkNode (4188 : NodeIndex) = true := by
  decide +kernel

private theorem node4189 : checkNode (4189 : NodeIndex) = true := by
  decide +kernel

private theorem node4190 : checkNode (4190 : NodeIndex) = true := by
  decide +kernel

private theorem node4191 : checkNode (4191 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock130 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4160 + i.val)) = true := by
  fin_cases i
  · exact node4160
  · exact node4161
  · exact node4162
  · exact node4163
  · exact node4164
  · exact node4165
  · exact node4166
  · exact node4167
  · exact node4168
  · exact node4169
  · exact node4170
  · exact node4171
  · exact node4172
  · exact node4173
  · exact node4174
  · exact node4175
  · exact node4176
  · exact node4177
  · exact node4178
  · exact node4179
  · exact node4180
  · exact node4181
  · exact node4182
  · exact node4183
  · exact node4184
  · exact node4185
  · exact node4186
  · exact node4187
  · exact node4188
  · exact node4189
  · exact node4190
  · exact node4191

end Brent.Paper2.JetCertificate
