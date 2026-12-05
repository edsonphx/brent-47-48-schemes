import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4320,4352). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4320 : checkNode (4320 : NodeIndex) = true := by
  decide +kernel

private theorem node4321 : checkNode (4321 : NodeIndex) = true := by
  decide +kernel

private theorem node4322 : checkNode (4322 : NodeIndex) = true := by
  decide +kernel

private theorem node4323 : checkNode (4323 : NodeIndex) = true := by
  decide +kernel

private theorem node4324 : checkNode (4324 : NodeIndex) = true := by
  decide +kernel

private theorem node4325 : checkNode (4325 : NodeIndex) = true := by
  decide +kernel

private theorem node4326 : checkNode (4326 : NodeIndex) = true := by
  decide +kernel

private theorem node4327 : checkNode (4327 : NodeIndex) = true := by
  decide +kernel

private theorem node4328 : checkNode (4328 : NodeIndex) = true := by
  decide +kernel

private theorem node4329 : checkNode (4329 : NodeIndex) = true := by
  decide +kernel

private theorem node4330 : checkNode (4330 : NodeIndex) = true := by
  decide +kernel

private theorem node4331 : checkNode (4331 : NodeIndex) = true := by
  decide +kernel

private theorem node4332 : checkNode (4332 : NodeIndex) = true := by
  decide +kernel

private theorem node4333 : checkNode (4333 : NodeIndex) = true := by
  decide +kernel

private theorem node4334 : checkNode (4334 : NodeIndex) = true := by
  decide +kernel

private theorem node4335 : checkNode (4335 : NodeIndex) = true := by
  decide +kernel

private theorem node4336 : checkNode (4336 : NodeIndex) = true := by
  decide +kernel

private theorem node4337 : checkNode (4337 : NodeIndex) = true := by
  decide +kernel

private theorem node4338 : checkNode (4338 : NodeIndex) = true := by
  decide +kernel

private theorem node4339 : checkNode (4339 : NodeIndex) = true := by
  decide +kernel

private theorem node4340 : checkNode (4340 : NodeIndex) = true := by
  decide +kernel

private theorem node4341 : checkNode (4341 : NodeIndex) = true := by
  decide +kernel

private theorem node4342 : checkNode (4342 : NodeIndex) = true := by
  decide +kernel

private theorem node4343 : checkNode (4343 : NodeIndex) = true := by
  decide +kernel

private theorem node4344 : checkNode (4344 : NodeIndex) = true := by
  decide +kernel

private theorem node4345 : checkNode (4345 : NodeIndex) = true := by
  decide +kernel

private theorem node4346 : checkNode (4346 : NodeIndex) = true := by
  decide +kernel

private theorem node4347 : checkNode (4347 : NodeIndex) = true := by
  decide +kernel

private theorem node4348 : checkNode (4348 : NodeIndex) = true := by
  decide +kernel

private theorem node4349 : checkNode (4349 : NodeIndex) = true := by
  decide +kernel

private theorem node4350 : checkNode (4350 : NodeIndex) = true := by
  decide +kernel

private theorem node4351 : checkNode (4351 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock135 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4320 + i.val)) = true := by
  fin_cases i
  · exact node4320
  · exact node4321
  · exact node4322
  · exact node4323
  · exact node4324
  · exact node4325
  · exact node4326
  · exact node4327
  · exact node4328
  · exact node4329
  · exact node4330
  · exact node4331
  · exact node4332
  · exact node4333
  · exact node4334
  · exact node4335
  · exact node4336
  · exact node4337
  · exact node4338
  · exact node4339
  · exact node4340
  · exact node4341
  · exact node4342
  · exact node4343
  · exact node4344
  · exact node4345
  · exact node4346
  · exact node4347
  · exact node4348
  · exact node4349
  · exact node4350
  · exact node4351

end Brent.Paper2.JetCertificate
