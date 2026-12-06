import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3488,3520). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3488 : checkNode (3488 : NodeIndex) = true := by
  decide +kernel

private theorem node3489 : checkNode (3489 : NodeIndex) = true := by
  decide +kernel

private theorem node3490 : checkNode (3490 : NodeIndex) = true := by
  decide +kernel

private theorem node3491 : checkNode (3491 : NodeIndex) = true := by
  decide +kernel

private theorem node3492 : checkNode (3492 : NodeIndex) = true := by
  decide +kernel

private theorem node3493 : checkNode (3493 : NodeIndex) = true := by
  decide +kernel

private theorem node3494 : checkNode (3494 : NodeIndex) = true := by
  decide +kernel

private theorem node3495 : checkNode (3495 : NodeIndex) = true := by
  decide +kernel

private theorem node3496 : checkNode (3496 : NodeIndex) = true := by
  decide +kernel

private theorem node3497 : checkNode (3497 : NodeIndex) = true := by
  decide +kernel

private theorem node3498 : checkNode (3498 : NodeIndex) = true := by
  decide +kernel

private theorem node3499 : checkNode (3499 : NodeIndex) = true := by
  decide +kernel

private theorem node3500 : checkNode (3500 : NodeIndex) = true := by
  decide +kernel

private theorem node3501 : checkNode (3501 : NodeIndex) = true := by
  decide +kernel

private theorem node3502 : checkNode (3502 : NodeIndex) = true := by
  decide +kernel

private theorem node3503 : checkNode (3503 : NodeIndex) = true := by
  decide +kernel

private theorem node3504 : checkNode (3504 : NodeIndex) = true := by
  decide +kernel

private theorem node3505 : checkNode (3505 : NodeIndex) = true := by
  decide +kernel

private theorem node3506 : checkNode (3506 : NodeIndex) = true := by
  decide +kernel

private theorem node3507 : checkNode (3507 : NodeIndex) = true := by
  decide +kernel

private theorem node3508 : checkNode (3508 : NodeIndex) = true := by
  decide +kernel

private theorem node3509 : checkNode (3509 : NodeIndex) = true := by
  decide +kernel

private theorem node3510 : checkNode (3510 : NodeIndex) = true := by
  decide +kernel

private theorem node3511 : checkNode (3511 : NodeIndex) = true := by
  decide +kernel

private theorem node3512 : checkNode (3512 : NodeIndex) = true := by
  decide +kernel

private theorem node3513 : checkNode (3513 : NodeIndex) = true := by
  decide +kernel

private theorem node3514 : checkNode (3514 : NodeIndex) = true := by
  decide +kernel

private theorem node3515 : checkNode (3515 : NodeIndex) = true := by
  decide +kernel

private theorem node3516 : checkNode (3516 : NodeIndex) = true := by
  decide +kernel

private theorem node3517 : checkNode (3517 : NodeIndex) = true := by
  decide +kernel

private theorem node3518 : checkNode (3518 : NodeIndex) = true := by
  decide +kernel

private theorem node3519 : checkNode (3519 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock109 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3488 + i.val)) = true := by
  fin_cases i
  · exact node3488
  · exact node3489
  · exact node3490
  · exact node3491
  · exact node3492
  · exact node3493
  · exact node3494
  · exact node3495
  · exact node3496
  · exact node3497
  · exact node3498
  · exact node3499
  · exact node3500
  · exact node3501
  · exact node3502
  · exact node3503
  · exact node3504
  · exact node3505
  · exact node3506
  · exact node3507
  · exact node3508
  · exact node3509
  · exact node3510
  · exact node3511
  · exact node3512
  · exact node3513
  · exact node3514
  · exact node3515
  · exact node3516
  · exact node3517
  · exact node3518
  · exact node3519

end Brent.Paper2.JetCertificate
