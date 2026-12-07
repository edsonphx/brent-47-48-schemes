import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4480,4512). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4480 : checkNode (4480 : NodeIndex) = true := by
  decide +kernel

private theorem node4481 : checkNode (4481 : NodeIndex) = true := by
  decide +kernel

private theorem node4482 : checkNode (4482 : NodeIndex) = true := by
  decide +kernel

private theorem node4483 : checkNode (4483 : NodeIndex) = true := by
  decide +kernel

private theorem node4484 : checkNode (4484 : NodeIndex) = true := by
  decide +kernel

private theorem node4485 : checkNode (4485 : NodeIndex) = true := by
  decide +kernel

private theorem node4486 : checkNode (4486 : NodeIndex) = true := by
  decide +kernel

private theorem node4487 : checkNode (4487 : NodeIndex) = true := by
  decide +kernel

private theorem node4488 : checkNode (4488 : NodeIndex) = true := by
  decide +kernel

private theorem node4489 : checkNode (4489 : NodeIndex) = true := by
  decide +kernel

private theorem node4490 : checkNode (4490 : NodeIndex) = true := by
  decide +kernel

private theorem node4491 : checkNode (4491 : NodeIndex) = true := by
  decide +kernel

private theorem node4492 : checkNode (4492 : NodeIndex) = true := by
  decide +kernel

private theorem node4493 : checkNode (4493 : NodeIndex) = true := by
  decide +kernel

private theorem node4494 : checkNode (4494 : NodeIndex) = true := by
  decide +kernel

private theorem node4495 : checkNode (4495 : NodeIndex) = true := by
  decide +kernel

private theorem node4496 : checkNode (4496 : NodeIndex) = true := by
  decide +kernel

private theorem node4497 : checkNode (4497 : NodeIndex) = true := by
  decide +kernel

private theorem node4498 : checkNode (4498 : NodeIndex) = true := by
  decide +kernel

private theorem node4499 : checkNode (4499 : NodeIndex) = true := by
  decide +kernel

private theorem node4500 : checkNode (4500 : NodeIndex) = true := by
  decide +kernel

private theorem node4501 : checkNode (4501 : NodeIndex) = true := by
  decide +kernel

private theorem node4502 : checkNode (4502 : NodeIndex) = true := by
  decide +kernel

private theorem node4503 : checkNode (4503 : NodeIndex) = true := by
  decide +kernel

private theorem node4504 : checkNode (4504 : NodeIndex) = true := by
  decide +kernel

private theorem node4505 : checkNode (4505 : NodeIndex) = true := by
  decide +kernel

private theorem node4506 : checkNode (4506 : NodeIndex) = true := by
  decide +kernel

private theorem node4507 : checkNode (4507 : NodeIndex) = true := by
  decide +kernel

private theorem node4508 : checkNode (4508 : NodeIndex) = true := by
  decide +kernel

private theorem node4509 : checkNode (4509 : NodeIndex) = true := by
  decide +kernel

private theorem node4510 : checkNode (4510 : NodeIndex) = true := by
  decide +kernel

private theorem node4511 : checkNode (4511 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock140 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4480 + i.val)) = true := by
  fin_cases i
  · exact node4480
  · exact node4481
  · exact node4482
  · exact node4483
  · exact node4484
  · exact node4485
  · exact node4486
  · exact node4487
  · exact node4488
  · exact node4489
  · exact node4490
  · exact node4491
  · exact node4492
  · exact node4493
  · exact node4494
  · exact node4495
  · exact node4496
  · exact node4497
  · exact node4498
  · exact node4499
  · exact node4500
  · exact node4501
  · exact node4502
  · exact node4503
  · exact node4504
  · exact node4505
  · exact node4506
  · exact node4507
  · exact node4508
  · exact node4509
  · exact node4510
  · exact node4511

end Brent.Paper2.JetCertificate
