import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4224,4256). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4224 : checkNode (4224 : NodeIndex) = true := by
  decide +kernel

private theorem node4225 : checkNode (4225 : NodeIndex) = true := by
  decide +kernel

private theorem node4226 : checkNode (4226 : NodeIndex) = true := by
  decide +kernel

private theorem node4227 : checkNode (4227 : NodeIndex) = true := by
  decide +kernel

private theorem node4228 : checkNode (4228 : NodeIndex) = true := by
  decide +kernel

private theorem node4229 : checkNode (4229 : NodeIndex) = true := by
  decide +kernel

private theorem node4230 : checkNode (4230 : NodeIndex) = true := by
  decide +kernel

private theorem node4231 : checkNode (4231 : NodeIndex) = true := by
  decide +kernel

private theorem node4232 : checkNode (4232 : NodeIndex) = true := by
  decide +kernel

private theorem node4233 : checkNode (4233 : NodeIndex) = true := by
  decide +kernel

private theorem node4234 : checkNode (4234 : NodeIndex) = true := by
  decide +kernel

private theorem node4235 : checkNode (4235 : NodeIndex) = true := by
  decide +kernel

private theorem node4236 : checkNode (4236 : NodeIndex) = true := by
  decide +kernel

private theorem node4237 : checkNode (4237 : NodeIndex) = true := by
  decide +kernel

private theorem node4238 : checkNode (4238 : NodeIndex) = true := by
  decide +kernel

private theorem node4239 : checkNode (4239 : NodeIndex) = true := by
  decide +kernel

private theorem node4240 : checkNode (4240 : NodeIndex) = true := by
  decide +kernel

private theorem node4241 : checkNode (4241 : NodeIndex) = true := by
  decide +kernel

private theorem node4242 : checkNode (4242 : NodeIndex) = true := by
  decide +kernel

private theorem node4243 : checkNode (4243 : NodeIndex) = true := by
  decide +kernel

private theorem node4244 : checkNode (4244 : NodeIndex) = true := by
  decide +kernel

private theorem node4245 : checkNode (4245 : NodeIndex) = true := by
  decide +kernel

private theorem node4246 : checkNode (4246 : NodeIndex) = true := by
  decide +kernel

private theorem node4247 : checkNode (4247 : NodeIndex) = true := by
  decide +kernel

private theorem node4248 : checkNode (4248 : NodeIndex) = true := by
  decide +kernel

private theorem node4249 : checkNode (4249 : NodeIndex) = true := by
  decide +kernel

private theorem node4250 : checkNode (4250 : NodeIndex) = true := by
  decide +kernel

private theorem node4251 : checkNode (4251 : NodeIndex) = true := by
  decide +kernel

private theorem node4252 : checkNode (4252 : NodeIndex) = true := by
  decide +kernel

private theorem node4253 : checkNode (4253 : NodeIndex) = true := by
  decide +kernel

private theorem node4254 : checkNode (4254 : NodeIndex) = true := by
  decide +kernel

private theorem node4255 : checkNode (4255 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock132 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4224 + i.val)) = true := by
  fin_cases i
  · exact node4224
  · exact node4225
  · exact node4226
  · exact node4227
  · exact node4228
  · exact node4229
  · exact node4230
  · exact node4231
  · exact node4232
  · exact node4233
  · exact node4234
  · exact node4235
  · exact node4236
  · exact node4237
  · exact node4238
  · exact node4239
  · exact node4240
  · exact node4241
  · exact node4242
  · exact node4243
  · exact node4244
  · exact node4245
  · exact node4246
  · exact node4247
  · exact node4248
  · exact node4249
  · exact node4250
  · exact node4251
  · exact node4252
  · exact node4253
  · exact node4254
  · exact node4255

end Brent.Paper2.JetCertificate
