import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4256,4288). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4256 : checkNode (4256 : NodeIndex) = true := by
  decide +kernel

private theorem node4257 : checkNode (4257 : NodeIndex) = true := by
  decide +kernel

private theorem node4258 : checkNode (4258 : NodeIndex) = true := by
  decide +kernel

private theorem node4259 : checkNode (4259 : NodeIndex) = true := by
  decide +kernel

private theorem node4260 : checkNode (4260 : NodeIndex) = true := by
  decide +kernel

private theorem node4261 : checkNode (4261 : NodeIndex) = true := by
  decide +kernel

private theorem node4262 : checkNode (4262 : NodeIndex) = true := by
  decide +kernel

private theorem node4263 : checkNode (4263 : NodeIndex) = true := by
  decide +kernel

private theorem node4264 : checkNode (4264 : NodeIndex) = true := by
  decide +kernel

private theorem node4265 : checkNode (4265 : NodeIndex) = true := by
  decide +kernel

private theorem node4266 : checkNode (4266 : NodeIndex) = true := by
  decide +kernel

private theorem node4267 : checkNode (4267 : NodeIndex) = true := by
  decide +kernel

private theorem node4268 : checkNode (4268 : NodeIndex) = true := by
  decide +kernel

private theorem node4269 : checkNode (4269 : NodeIndex) = true := by
  decide +kernel

private theorem node4270 : checkNode (4270 : NodeIndex) = true := by
  decide +kernel

private theorem node4271 : checkNode (4271 : NodeIndex) = true := by
  decide +kernel

private theorem node4272 : checkNode (4272 : NodeIndex) = true := by
  decide +kernel

private theorem node4273 : checkNode (4273 : NodeIndex) = true := by
  decide +kernel

private theorem node4274 : checkNode (4274 : NodeIndex) = true := by
  decide +kernel

private theorem node4275 : checkNode (4275 : NodeIndex) = true := by
  decide +kernel

private theorem node4276 : checkNode (4276 : NodeIndex) = true := by
  decide +kernel

private theorem node4277 : checkNode (4277 : NodeIndex) = true := by
  decide +kernel

private theorem node4278 : checkNode (4278 : NodeIndex) = true := by
  decide +kernel

private theorem node4279 : checkNode (4279 : NodeIndex) = true := by
  decide +kernel

private theorem node4280 : checkNode (4280 : NodeIndex) = true := by
  decide +kernel

private theorem node4281 : checkNode (4281 : NodeIndex) = true := by
  decide +kernel

private theorem node4282 : checkNode (4282 : NodeIndex) = true := by
  decide +kernel

private theorem node4283 : checkNode (4283 : NodeIndex) = true := by
  decide +kernel

private theorem node4284 : checkNode (4284 : NodeIndex) = true := by
  decide +kernel

private theorem node4285 : checkNode (4285 : NodeIndex) = true := by
  decide +kernel

private theorem node4286 : checkNode (4286 : NodeIndex) = true := by
  decide +kernel

private theorem node4287 : checkNode (4287 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock133 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4256 + i.val)) = true := by
  fin_cases i
  · exact node4256
  · exact node4257
  · exact node4258
  · exact node4259
  · exact node4260
  · exact node4261
  · exact node4262
  · exact node4263
  · exact node4264
  · exact node4265
  · exact node4266
  · exact node4267
  · exact node4268
  · exact node4269
  · exact node4270
  · exact node4271
  · exact node4272
  · exact node4273
  · exact node4274
  · exact node4275
  · exact node4276
  · exact node4277
  · exact node4278
  · exact node4279
  · exact node4280
  · exact node4281
  · exact node4282
  · exact node4283
  · exact node4284
  · exact node4285
  · exact node4286
  · exact node4287

end Brent.Paper2.JetCertificate
