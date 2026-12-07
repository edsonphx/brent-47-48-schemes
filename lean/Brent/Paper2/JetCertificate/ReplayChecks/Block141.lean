import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4512,4544). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4512 : checkNode (4512 : NodeIndex) = true := by
  decide +kernel

private theorem node4513 : checkNode (4513 : NodeIndex) = true := by
  decide +kernel

private theorem node4514 : checkNode (4514 : NodeIndex) = true := by
  decide +kernel

private theorem node4515 : checkNode (4515 : NodeIndex) = true := by
  decide +kernel

private theorem node4516 : checkNode (4516 : NodeIndex) = true := by
  decide +kernel

private theorem node4517 : checkNode (4517 : NodeIndex) = true := by
  decide +kernel

private theorem node4518 : checkNode (4518 : NodeIndex) = true := by
  decide +kernel

private theorem node4519 : checkNode (4519 : NodeIndex) = true := by
  decide +kernel

private theorem node4520 : checkNode (4520 : NodeIndex) = true := by
  decide +kernel

private theorem node4521 : checkNode (4521 : NodeIndex) = true := by
  decide +kernel

private theorem node4522 : checkNode (4522 : NodeIndex) = true := by
  decide +kernel

private theorem node4523 : checkNode (4523 : NodeIndex) = true := by
  decide +kernel

private theorem node4524 : checkNode (4524 : NodeIndex) = true := by
  decide +kernel

private theorem node4525 : checkNode (4525 : NodeIndex) = true := by
  decide +kernel

private theorem node4526 : checkNode (4526 : NodeIndex) = true := by
  decide +kernel

private theorem node4527 : checkNode (4527 : NodeIndex) = true := by
  decide +kernel

private theorem node4528 : checkNode (4528 : NodeIndex) = true := by
  decide +kernel

private theorem node4529 : checkNode (4529 : NodeIndex) = true := by
  decide +kernel

private theorem node4530 : checkNode (4530 : NodeIndex) = true := by
  decide +kernel

private theorem node4531 : checkNode (4531 : NodeIndex) = true := by
  decide +kernel

private theorem node4532 : checkNode (4532 : NodeIndex) = true := by
  decide +kernel

private theorem node4533 : checkNode (4533 : NodeIndex) = true := by
  decide +kernel

private theorem node4534 : checkNode (4534 : NodeIndex) = true := by
  decide +kernel

private theorem node4535 : checkNode (4535 : NodeIndex) = true := by
  decide +kernel

private theorem node4536 : checkNode (4536 : NodeIndex) = true := by
  decide +kernel

private theorem node4537 : checkNode (4537 : NodeIndex) = true := by
  decide +kernel

private theorem node4538 : checkNode (4538 : NodeIndex) = true := by
  decide +kernel

private theorem node4539 : checkNode (4539 : NodeIndex) = true := by
  decide +kernel

private theorem node4540 : checkNode (4540 : NodeIndex) = true := by
  decide +kernel

private theorem node4541 : checkNode (4541 : NodeIndex) = true := by
  decide +kernel

private theorem node4542 : checkNode (4542 : NodeIndex) = true := by
  decide +kernel

private theorem node4543 : checkNode (4543 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock141 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4512 + i.val)) = true := by
  fin_cases i
  · exact node4512
  · exact node4513
  · exact node4514
  · exact node4515
  · exact node4516
  · exact node4517
  · exact node4518
  · exact node4519
  · exact node4520
  · exact node4521
  · exact node4522
  · exact node4523
  · exact node4524
  · exact node4525
  · exact node4526
  · exact node4527
  · exact node4528
  · exact node4529
  · exact node4530
  · exact node4531
  · exact node4532
  · exact node4533
  · exact node4534
  · exact node4535
  · exact node4536
  · exact node4537
  · exact node4538
  · exact node4539
  · exact node4540
  · exact node4541
  · exact node4542
  · exact node4543

end Brent.Paper2.JetCertificate
