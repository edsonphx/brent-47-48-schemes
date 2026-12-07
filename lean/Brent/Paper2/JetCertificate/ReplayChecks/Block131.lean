import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4192,4224). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4192 : checkNode (4192 : NodeIndex) = true := by
  decide +kernel

private theorem node4193 : checkNode (4193 : NodeIndex) = true := by
  decide +kernel

private theorem node4194 : checkNode (4194 : NodeIndex) = true := by
  decide +kernel

private theorem node4195 : checkNode (4195 : NodeIndex) = true := by
  decide +kernel

private theorem node4196 : checkNode (4196 : NodeIndex) = true := by
  decide +kernel

private theorem node4197 : checkNode (4197 : NodeIndex) = true := by
  decide +kernel

private theorem node4198 : checkNode (4198 : NodeIndex) = true := by
  decide +kernel

private theorem node4199 : checkNode (4199 : NodeIndex) = true := by
  decide +kernel

private theorem node4200 : checkNode (4200 : NodeIndex) = true := by
  decide +kernel

private theorem node4201 : checkNode (4201 : NodeIndex) = true := by
  decide +kernel

private theorem node4202 : checkNode (4202 : NodeIndex) = true := by
  decide +kernel

private theorem node4203 : checkNode (4203 : NodeIndex) = true := by
  decide +kernel

private theorem node4204 : checkNode (4204 : NodeIndex) = true := by
  decide +kernel

private theorem node4205 : checkNode (4205 : NodeIndex) = true := by
  decide +kernel

private theorem node4206 : checkNode (4206 : NodeIndex) = true := by
  decide +kernel

private theorem node4207 : checkNode (4207 : NodeIndex) = true := by
  decide +kernel

private theorem node4208 : checkNode (4208 : NodeIndex) = true := by
  decide +kernel

private theorem node4209 : checkNode (4209 : NodeIndex) = true := by
  decide +kernel

private theorem node4210 : checkNode (4210 : NodeIndex) = true := by
  decide +kernel

private theorem node4211 : checkNode (4211 : NodeIndex) = true := by
  decide +kernel

private theorem node4212 : checkNode (4212 : NodeIndex) = true := by
  decide +kernel

private theorem node4213 : checkNode (4213 : NodeIndex) = true := by
  decide +kernel

private theorem node4214 : checkNode (4214 : NodeIndex) = true := by
  decide +kernel

private theorem node4215 : checkNode (4215 : NodeIndex) = true := by
  decide +kernel

private theorem node4216 : checkNode (4216 : NodeIndex) = true := by
  decide +kernel

private theorem node4217 : checkNode (4217 : NodeIndex) = true := by
  decide +kernel

private theorem node4218 : checkNode (4218 : NodeIndex) = true := by
  decide +kernel

private theorem node4219 : checkNode (4219 : NodeIndex) = true := by
  decide +kernel

private theorem node4220 : checkNode (4220 : NodeIndex) = true := by
  decide +kernel

private theorem node4221 : checkNode (4221 : NodeIndex) = true := by
  decide +kernel

private theorem node4222 : checkNode (4222 : NodeIndex) = true := by
  decide +kernel

private theorem node4223 : checkNode (4223 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock131 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4192 + i.val)) = true := by
  fin_cases i
  · exact node4192
  · exact node4193
  · exact node4194
  · exact node4195
  · exact node4196
  · exact node4197
  · exact node4198
  · exact node4199
  · exact node4200
  · exact node4201
  · exact node4202
  · exact node4203
  · exact node4204
  · exact node4205
  · exact node4206
  · exact node4207
  · exact node4208
  · exact node4209
  · exact node4210
  · exact node4211
  · exact node4212
  · exact node4213
  · exact node4214
  · exact node4215
  · exact node4216
  · exact node4217
  · exact node4218
  · exact node4219
  · exact node4220
  · exact node4221
  · exact node4222
  · exact node4223

end Brent.Paper2.JetCertificate
