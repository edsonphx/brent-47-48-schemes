import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4352,4384). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4352 : checkNode (4352 : NodeIndex) = true := by
  decide +kernel

private theorem node4353 : checkNode (4353 : NodeIndex) = true := by
  decide +kernel

private theorem node4354 : checkNode (4354 : NodeIndex) = true := by
  decide +kernel

private theorem node4355 : checkNode (4355 : NodeIndex) = true := by
  decide +kernel

private theorem node4356 : checkNode (4356 : NodeIndex) = true := by
  decide +kernel

private theorem node4357 : checkNode (4357 : NodeIndex) = true := by
  decide +kernel

private theorem node4358 : checkNode (4358 : NodeIndex) = true := by
  decide +kernel

private theorem node4359 : checkNode (4359 : NodeIndex) = true := by
  decide +kernel

private theorem node4360 : checkNode (4360 : NodeIndex) = true := by
  decide +kernel

private theorem node4361 : checkNode (4361 : NodeIndex) = true := by
  decide +kernel

private theorem node4362 : checkNode (4362 : NodeIndex) = true := by
  decide +kernel

private theorem node4363 : checkNode (4363 : NodeIndex) = true := by
  decide +kernel

private theorem node4364 : checkNode (4364 : NodeIndex) = true := by
  decide +kernel

private theorem node4365 : checkNode (4365 : NodeIndex) = true := by
  decide +kernel

private theorem node4366 : checkNode (4366 : NodeIndex) = true := by
  decide +kernel

private theorem node4367 : checkNode (4367 : NodeIndex) = true := by
  decide +kernel

private theorem node4368 : checkNode (4368 : NodeIndex) = true := by
  decide +kernel

private theorem node4369 : checkNode (4369 : NodeIndex) = true := by
  decide +kernel

private theorem node4370 : checkNode (4370 : NodeIndex) = true := by
  decide +kernel

private theorem node4371 : checkNode (4371 : NodeIndex) = true := by
  decide +kernel

private theorem node4372 : checkNode (4372 : NodeIndex) = true := by
  decide +kernel

private theorem node4373 : checkNode (4373 : NodeIndex) = true := by
  decide +kernel

private theorem node4374 : checkNode (4374 : NodeIndex) = true := by
  decide +kernel

private theorem node4375 : checkNode (4375 : NodeIndex) = true := by
  decide +kernel

private theorem node4376 : checkNode (4376 : NodeIndex) = true := by
  decide +kernel

private theorem node4377 : checkNode (4377 : NodeIndex) = true := by
  decide +kernel

private theorem node4378 : checkNode (4378 : NodeIndex) = true := by
  decide +kernel

private theorem node4379 : checkNode (4379 : NodeIndex) = true := by
  decide +kernel

private theorem node4380 : checkNode (4380 : NodeIndex) = true := by
  decide +kernel

private theorem node4381 : checkNode (4381 : NodeIndex) = true := by
  decide +kernel

private theorem node4382 : checkNode (4382 : NodeIndex) = true := by
  decide +kernel

private theorem node4383 : checkNode (4383 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock136 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4352 + i.val)) = true := by
  fin_cases i
  · exact node4352
  · exact node4353
  · exact node4354
  · exact node4355
  · exact node4356
  · exact node4357
  · exact node4358
  · exact node4359
  · exact node4360
  · exact node4361
  · exact node4362
  · exact node4363
  · exact node4364
  · exact node4365
  · exact node4366
  · exact node4367
  · exact node4368
  · exact node4369
  · exact node4370
  · exact node4371
  · exact node4372
  · exact node4373
  · exact node4374
  · exact node4375
  · exact node4376
  · exact node4377
  · exact node4378
  · exact node4379
  · exact node4380
  · exact node4381
  · exact node4382
  · exact node4383

end Brent.Paper2.JetCertificate
