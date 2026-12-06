import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4384,4416). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4384 : checkNode (4384 : NodeIndex) = true := by
  decide +kernel

private theorem node4385 : checkNode (4385 : NodeIndex) = true := by
  decide +kernel

private theorem node4386 : checkNode (4386 : NodeIndex) = true := by
  decide +kernel

private theorem node4387 : checkNode (4387 : NodeIndex) = true := by
  decide +kernel

private theorem node4388 : checkNode (4388 : NodeIndex) = true := by
  decide +kernel

private theorem node4389 : checkNode (4389 : NodeIndex) = true := by
  decide +kernel

private theorem node4390 : checkNode (4390 : NodeIndex) = true := by
  decide +kernel

private theorem node4391 : checkNode (4391 : NodeIndex) = true := by
  decide +kernel

private theorem node4392 : checkNode (4392 : NodeIndex) = true := by
  decide +kernel

private theorem node4393 : checkNode (4393 : NodeIndex) = true := by
  decide +kernel

private theorem node4394 : checkNode (4394 : NodeIndex) = true := by
  decide +kernel

private theorem node4395 : checkNode (4395 : NodeIndex) = true := by
  decide +kernel

private theorem node4396 : checkNode (4396 : NodeIndex) = true := by
  decide +kernel

private theorem node4397 : checkNode (4397 : NodeIndex) = true := by
  decide +kernel

private theorem node4398 : checkNode (4398 : NodeIndex) = true := by
  decide +kernel

private theorem node4399 : checkNode (4399 : NodeIndex) = true := by
  decide +kernel

private theorem node4400 : checkNode (4400 : NodeIndex) = true := by
  decide +kernel

private theorem node4401 : checkNode (4401 : NodeIndex) = true := by
  decide +kernel

private theorem node4402 : checkNode (4402 : NodeIndex) = true := by
  decide +kernel

private theorem node4403 : checkNode (4403 : NodeIndex) = true := by
  decide +kernel

private theorem node4404 : checkNode (4404 : NodeIndex) = true := by
  decide +kernel

private theorem node4405 : checkNode (4405 : NodeIndex) = true := by
  decide +kernel

private theorem node4406 : checkNode (4406 : NodeIndex) = true := by
  decide +kernel

private theorem node4407 : checkNode (4407 : NodeIndex) = true := by
  decide +kernel

private theorem node4408 : checkNode (4408 : NodeIndex) = true := by
  decide +kernel

private theorem node4409 : checkNode (4409 : NodeIndex) = true := by
  decide +kernel

private theorem node4410 : checkNode (4410 : NodeIndex) = true := by
  decide +kernel

private theorem node4411 : checkNode (4411 : NodeIndex) = true := by
  decide +kernel

private theorem node4412 : checkNode (4412 : NodeIndex) = true := by
  decide +kernel

private theorem node4413 : checkNode (4413 : NodeIndex) = true := by
  decide +kernel

private theorem node4414 : checkNode (4414 : NodeIndex) = true := by
  decide +kernel

private theorem node4415 : checkNode (4415 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock137 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4384 + i.val)) = true := by
  fin_cases i
  · exact node4384
  · exact node4385
  · exact node4386
  · exact node4387
  · exact node4388
  · exact node4389
  · exact node4390
  · exact node4391
  · exact node4392
  · exact node4393
  · exact node4394
  · exact node4395
  · exact node4396
  · exact node4397
  · exact node4398
  · exact node4399
  · exact node4400
  · exact node4401
  · exact node4402
  · exact node4403
  · exact node4404
  · exact node4405
  · exact node4406
  · exact node4407
  · exact node4408
  · exact node4409
  · exact node4410
  · exact node4411
  · exact node4412
  · exact node4413
  · exact node4414
  · exact node4415

end Brent.Paper2.JetCertificate
