import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [480,512). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0480 : checkNode (480 : NodeIndex) = true := by
  decide +kernel

private theorem node0481 : checkNode (481 : NodeIndex) = true := by
  decide +kernel

private theorem node0482 : checkNode (482 : NodeIndex) = true := by
  decide +kernel

private theorem node0483 : checkNode (483 : NodeIndex) = true := by
  decide +kernel

private theorem node0484 : checkNode (484 : NodeIndex) = true := by
  decide +kernel

private theorem node0485 : checkNode (485 : NodeIndex) = true := by
  decide +kernel

private theorem node0486 : checkNode (486 : NodeIndex) = true := by
  decide +kernel

private theorem node0487 : checkNode (487 : NodeIndex) = true := by
  decide +kernel

private theorem node0488 : checkNode (488 : NodeIndex) = true := by
  decide +kernel

private theorem node0489 : checkNode (489 : NodeIndex) = true := by
  decide +kernel

private theorem node0490 : checkNode (490 : NodeIndex) = true := by
  decide +kernel

private theorem node0491 : checkNode (491 : NodeIndex) = true := by
  decide +kernel

private theorem node0492 : checkNode (492 : NodeIndex) = true := by
  decide +kernel

private theorem node0493 : checkNode (493 : NodeIndex) = true := by
  decide +kernel

private theorem node0494 : checkNode (494 : NodeIndex) = true := by
  decide +kernel

private theorem node0495 : checkNode (495 : NodeIndex) = true := by
  decide +kernel

private theorem node0496 : checkNode (496 : NodeIndex) = true := by
  decide +kernel

private theorem node0497 : checkNode (497 : NodeIndex) = true := by
  decide +kernel

private theorem node0498 : checkNode (498 : NodeIndex) = true := by
  decide +kernel

private theorem node0499 : checkNode (499 : NodeIndex) = true := by
  decide +kernel

private theorem node0500 : checkNode (500 : NodeIndex) = true := by
  decide +kernel

private theorem node0501 : checkNode (501 : NodeIndex) = true := by
  decide +kernel

private theorem node0502 : checkNode (502 : NodeIndex) = true := by
  decide +kernel

private theorem node0503 : checkNode (503 : NodeIndex) = true := by
  decide +kernel

private theorem node0504 : checkNode (504 : NodeIndex) = true := by
  decide +kernel

private theorem node0505 : checkNode (505 : NodeIndex) = true := by
  decide +kernel

private theorem node0506 : checkNode (506 : NodeIndex) = true := by
  decide +kernel

private theorem node0507 : checkNode (507 : NodeIndex) = true := by
  decide +kernel

private theorem node0508 : checkNode (508 : NodeIndex) = true := by
  decide +kernel

private theorem node0509 : checkNode (509 : NodeIndex) = true := by
  decide +kernel

private theorem node0510 : checkNode (510 : NodeIndex) = true := by
  decide +kernel

private theorem node0511 : checkNode (511 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock015 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (480 + i.val)) = true := by
  fin_cases i
  · exact node0480
  · exact node0481
  · exact node0482
  · exact node0483
  · exact node0484
  · exact node0485
  · exact node0486
  · exact node0487
  · exact node0488
  · exact node0489
  · exact node0490
  · exact node0491
  · exact node0492
  · exact node0493
  · exact node0494
  · exact node0495
  · exact node0496
  · exact node0497
  · exact node0498
  · exact node0499
  · exact node0500
  · exact node0501
  · exact node0502
  · exact node0503
  · exact node0504
  · exact node0505
  · exact node0506
  · exact node0507
  · exact node0508
  · exact node0509
  · exact node0510
  · exact node0511

end Brent.Paper2.JetCertificate
