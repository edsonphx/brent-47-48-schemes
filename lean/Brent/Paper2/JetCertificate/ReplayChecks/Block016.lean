import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [512,544). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0512 : checkNode (512 : NodeIndex) = true := by
  decide +kernel

private theorem node0513 : checkNode (513 : NodeIndex) = true := by
  decide +kernel

private theorem node0514 : checkNode (514 : NodeIndex) = true := by
  decide +kernel

private theorem node0515 : checkNode (515 : NodeIndex) = true := by
  decide +kernel

private theorem node0516 : checkNode (516 : NodeIndex) = true := by
  decide +kernel

private theorem node0517 : checkNode (517 : NodeIndex) = true := by
  decide +kernel

private theorem node0518 : checkNode (518 : NodeIndex) = true := by
  decide +kernel

private theorem node0519 : checkNode (519 : NodeIndex) = true := by
  decide +kernel

private theorem node0520 : checkNode (520 : NodeIndex) = true := by
  decide +kernel

private theorem node0521 : checkNode (521 : NodeIndex) = true := by
  decide +kernel

private theorem node0522 : checkNode (522 : NodeIndex) = true := by
  decide +kernel

private theorem node0523 : checkNode (523 : NodeIndex) = true := by
  decide +kernel

private theorem node0524 : checkNode (524 : NodeIndex) = true := by
  decide +kernel

private theorem node0525 : checkNode (525 : NodeIndex) = true := by
  decide +kernel

private theorem node0526 : checkNode (526 : NodeIndex) = true := by
  decide +kernel

private theorem node0527 : checkNode (527 : NodeIndex) = true := by
  decide +kernel

private theorem node0528 : checkNode (528 : NodeIndex) = true := by
  decide +kernel

private theorem node0529 : checkNode (529 : NodeIndex) = true := by
  decide +kernel

private theorem node0530 : checkNode (530 : NodeIndex) = true := by
  decide +kernel

private theorem node0531 : checkNode (531 : NodeIndex) = true := by
  decide +kernel

private theorem node0532 : checkNode (532 : NodeIndex) = true := by
  decide +kernel

private theorem node0533 : checkNode (533 : NodeIndex) = true := by
  decide +kernel

private theorem node0534 : checkNode (534 : NodeIndex) = true := by
  decide +kernel

private theorem node0535 : checkNode (535 : NodeIndex) = true := by
  decide +kernel

private theorem node0536 : checkNode (536 : NodeIndex) = true := by
  decide +kernel

private theorem node0537 : checkNode (537 : NodeIndex) = true := by
  decide +kernel

private theorem node0538 : checkNode (538 : NodeIndex) = true := by
  decide +kernel

private theorem node0539 : checkNode (539 : NodeIndex) = true := by
  decide +kernel

private theorem node0540 : checkNode (540 : NodeIndex) = true := by
  decide +kernel

private theorem node0541 : checkNode (541 : NodeIndex) = true := by
  decide +kernel

private theorem node0542 : checkNode (542 : NodeIndex) = true := by
  decide +kernel

private theorem node0543 : checkNode (543 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock016 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (512 + i.val)) = true := by
  fin_cases i
  · exact node0512
  · exact node0513
  · exact node0514
  · exact node0515
  · exact node0516
  · exact node0517
  · exact node0518
  · exact node0519
  · exact node0520
  · exact node0521
  · exact node0522
  · exact node0523
  · exact node0524
  · exact node0525
  · exact node0526
  · exact node0527
  · exact node0528
  · exact node0529
  · exact node0530
  · exact node0531
  · exact node0532
  · exact node0533
  · exact node0534
  · exact node0535
  · exact node0536
  · exact node0537
  · exact node0538
  · exact node0539
  · exact node0540
  · exact node0541
  · exact node0542
  · exact node0543

end Brent.Paper2.JetCertificate
