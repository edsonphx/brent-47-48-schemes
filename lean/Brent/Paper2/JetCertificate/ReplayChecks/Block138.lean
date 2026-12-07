import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4416,4448). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4416 : checkNode (4416 : NodeIndex) = true := by
  decide +kernel

private theorem node4417 : checkNode (4417 : NodeIndex) = true := by
  decide +kernel

private theorem node4418 : checkNode (4418 : NodeIndex) = true := by
  decide +kernel

private theorem node4419 : checkNode (4419 : NodeIndex) = true := by
  decide +kernel

private theorem node4420 : checkNode (4420 : NodeIndex) = true := by
  decide +kernel

private theorem node4421 : checkNode (4421 : NodeIndex) = true := by
  decide +kernel

private theorem node4422 : checkNode (4422 : NodeIndex) = true := by
  decide +kernel

private theorem node4423 : checkNode (4423 : NodeIndex) = true := by
  decide +kernel

private theorem node4424 : checkNode (4424 : NodeIndex) = true := by
  decide +kernel

private theorem node4425 : checkNode (4425 : NodeIndex) = true := by
  decide +kernel

private theorem node4426 : checkNode (4426 : NodeIndex) = true := by
  decide +kernel

private theorem node4427 : checkNode (4427 : NodeIndex) = true := by
  decide +kernel

private theorem node4428 : checkNode (4428 : NodeIndex) = true := by
  decide +kernel

private theorem node4429 : checkNode (4429 : NodeIndex) = true := by
  decide +kernel

private theorem node4430 : checkNode (4430 : NodeIndex) = true := by
  decide +kernel

private theorem node4431 : checkNode (4431 : NodeIndex) = true := by
  decide +kernel

private theorem node4432 : checkNode (4432 : NodeIndex) = true := by
  decide +kernel

private theorem node4433 : checkNode (4433 : NodeIndex) = true := by
  decide +kernel

private theorem node4434 : checkNode (4434 : NodeIndex) = true := by
  decide +kernel

private theorem node4435 : checkNode (4435 : NodeIndex) = true := by
  decide +kernel

private theorem node4436 : checkNode (4436 : NodeIndex) = true := by
  decide +kernel

private theorem node4437 : checkNode (4437 : NodeIndex) = true := by
  decide +kernel

private theorem node4438 : checkNode (4438 : NodeIndex) = true := by
  decide +kernel

private theorem node4439 : checkNode (4439 : NodeIndex) = true := by
  decide +kernel

private theorem node4440 : checkNode (4440 : NodeIndex) = true := by
  decide +kernel

private theorem node4441 : checkNode (4441 : NodeIndex) = true := by
  decide +kernel

private theorem node4442 : checkNode (4442 : NodeIndex) = true := by
  decide +kernel

private theorem node4443 : checkNode (4443 : NodeIndex) = true := by
  decide +kernel

private theorem node4444 : checkNode (4444 : NodeIndex) = true := by
  decide +kernel

private theorem node4445 : checkNode (4445 : NodeIndex) = true := by
  decide +kernel

private theorem node4446 : checkNode (4446 : NodeIndex) = true := by
  decide +kernel

private theorem node4447 : checkNode (4447 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock138 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4416 + i.val)) = true := by
  fin_cases i
  · exact node4416
  · exact node4417
  · exact node4418
  · exact node4419
  · exact node4420
  · exact node4421
  · exact node4422
  · exact node4423
  · exact node4424
  · exact node4425
  · exact node4426
  · exact node4427
  · exact node4428
  · exact node4429
  · exact node4430
  · exact node4431
  · exact node4432
  · exact node4433
  · exact node4434
  · exact node4435
  · exact node4436
  · exact node4437
  · exact node4438
  · exact node4439
  · exact node4440
  · exact node4441
  · exact node4442
  · exact node4443
  · exact node4444
  · exact node4445
  · exact node4446
  · exact node4447

end Brent.Paper2.JetCertificate
