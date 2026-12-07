import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4288,4320). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4288 : checkNode (4288 : NodeIndex) = true := by
  decide +kernel

private theorem node4289 : checkNode (4289 : NodeIndex) = true := by
  decide +kernel

private theorem node4290 : checkNode (4290 : NodeIndex) = true := by
  decide +kernel

private theorem node4291 : checkNode (4291 : NodeIndex) = true := by
  decide +kernel

private theorem node4292 : checkNode (4292 : NodeIndex) = true := by
  decide +kernel

private theorem node4293 : checkNode (4293 : NodeIndex) = true := by
  decide +kernel

private theorem node4294 : checkNode (4294 : NodeIndex) = true := by
  decide +kernel

private theorem node4295 : checkNode (4295 : NodeIndex) = true := by
  decide +kernel

private theorem node4296 : checkNode (4296 : NodeIndex) = true := by
  decide +kernel

private theorem node4297 : checkNode (4297 : NodeIndex) = true := by
  decide +kernel

private theorem node4298 : checkNode (4298 : NodeIndex) = true := by
  decide +kernel

private theorem node4299 : checkNode (4299 : NodeIndex) = true := by
  decide +kernel

private theorem node4300 : checkNode (4300 : NodeIndex) = true := by
  decide +kernel

private theorem node4301 : checkNode (4301 : NodeIndex) = true := by
  decide +kernel

private theorem node4302 : checkNode (4302 : NodeIndex) = true := by
  decide +kernel

private theorem node4303 : checkNode (4303 : NodeIndex) = true := by
  decide +kernel

private theorem node4304 : checkNode (4304 : NodeIndex) = true := by
  decide +kernel

private theorem node4305 : checkNode (4305 : NodeIndex) = true := by
  decide +kernel

private theorem node4306 : checkNode (4306 : NodeIndex) = true := by
  decide +kernel

private theorem node4307 : checkNode (4307 : NodeIndex) = true := by
  decide +kernel

private theorem node4308 : checkNode (4308 : NodeIndex) = true := by
  decide +kernel

private theorem node4309 : checkNode (4309 : NodeIndex) = true := by
  decide +kernel

private theorem node4310 : checkNode (4310 : NodeIndex) = true := by
  decide +kernel

private theorem node4311 : checkNode (4311 : NodeIndex) = true := by
  decide +kernel

private theorem node4312 : checkNode (4312 : NodeIndex) = true := by
  decide +kernel

private theorem node4313 : checkNode (4313 : NodeIndex) = true := by
  decide +kernel

private theorem node4314 : checkNode (4314 : NodeIndex) = true := by
  decide +kernel

private theorem node4315 : checkNode (4315 : NodeIndex) = true := by
  decide +kernel

private theorem node4316 : checkNode (4316 : NodeIndex) = true := by
  decide +kernel

private theorem node4317 : checkNode (4317 : NodeIndex) = true := by
  decide +kernel

private theorem node4318 : checkNode (4318 : NodeIndex) = true := by
  decide +kernel

private theorem node4319 : checkNode (4319 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock134 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4288 + i.val)) = true := by
  fin_cases i
  · exact node4288
  · exact node4289
  · exact node4290
  · exact node4291
  · exact node4292
  · exact node4293
  · exact node4294
  · exact node4295
  · exact node4296
  · exact node4297
  · exact node4298
  · exact node4299
  · exact node4300
  · exact node4301
  · exact node4302
  · exact node4303
  · exact node4304
  · exact node4305
  · exact node4306
  · exact node4307
  · exact node4308
  · exact node4309
  · exact node4310
  · exact node4311
  · exact node4312
  · exact node4313
  · exact node4314
  · exact node4315
  · exact node4316
  · exact node4317
  · exact node4318
  · exact node4319

end Brent.Paper2.JetCertificate
