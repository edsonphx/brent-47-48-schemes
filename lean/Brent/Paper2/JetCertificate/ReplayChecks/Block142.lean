import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4544,4576). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4544 : checkNode (4544 : NodeIndex) = true := by
  decide +kernel

private theorem node4545 : checkNode (4545 : NodeIndex) = true := by
  decide +kernel

private theorem node4546 : checkNode (4546 : NodeIndex) = true := by
  decide +kernel

private theorem node4547 : checkNode (4547 : NodeIndex) = true := by
  decide +kernel

private theorem node4548 : checkNode (4548 : NodeIndex) = true := by
  decide +kernel

private theorem node4549 : checkNode (4549 : NodeIndex) = true := by
  decide +kernel

private theorem node4550 : checkNode (4550 : NodeIndex) = true := by
  decide +kernel

private theorem node4551 : checkNode (4551 : NodeIndex) = true := by
  decide +kernel

private theorem node4552 : checkNode (4552 : NodeIndex) = true := by
  decide +kernel

private theorem node4553 : checkNode (4553 : NodeIndex) = true := by
  decide +kernel

private theorem node4554 : checkNode (4554 : NodeIndex) = true := by
  decide +kernel

private theorem node4555 : checkNode (4555 : NodeIndex) = true := by
  decide +kernel

private theorem node4556 : checkNode (4556 : NodeIndex) = true := by
  decide +kernel

private theorem node4557 : checkNode (4557 : NodeIndex) = true := by
  decide +kernel

private theorem node4558 : checkNode (4558 : NodeIndex) = true := by
  decide +kernel

private theorem node4559 : checkNode (4559 : NodeIndex) = true := by
  decide +kernel

private theorem node4560 : checkNode (4560 : NodeIndex) = true := by
  decide +kernel

private theorem node4561 : checkNode (4561 : NodeIndex) = true := by
  decide +kernel

private theorem node4562 : checkNode (4562 : NodeIndex) = true := by
  decide +kernel

private theorem node4563 : checkNode (4563 : NodeIndex) = true := by
  decide +kernel

private theorem node4564 : checkNode (4564 : NodeIndex) = true := by
  decide +kernel

private theorem node4565 : checkNode (4565 : NodeIndex) = true := by
  decide +kernel

private theorem node4566 : checkNode (4566 : NodeIndex) = true := by
  decide +kernel

private theorem node4567 : checkNode (4567 : NodeIndex) = true := by
  decide +kernel

private theorem node4568 : checkNode (4568 : NodeIndex) = true := by
  decide +kernel

private theorem node4569 : checkNode (4569 : NodeIndex) = true := by
  decide +kernel

private theorem node4570 : checkNode (4570 : NodeIndex) = true := by
  decide +kernel

private theorem node4571 : checkNode (4571 : NodeIndex) = true := by
  decide +kernel

private theorem node4572 : checkNode (4572 : NodeIndex) = true := by
  decide +kernel

private theorem node4573 : checkNode (4573 : NodeIndex) = true := by
  decide +kernel

private theorem node4574 : checkNode (4574 : NodeIndex) = true := by
  decide +kernel

private theorem node4575 : checkNode (4575 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock142 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4544 + i.val)) = true := by
  fin_cases i
  · exact node4544
  · exact node4545
  · exact node4546
  · exact node4547
  · exact node4548
  · exact node4549
  · exact node4550
  · exact node4551
  · exact node4552
  · exact node4553
  · exact node4554
  · exact node4555
  · exact node4556
  · exact node4557
  · exact node4558
  · exact node4559
  · exact node4560
  · exact node4561
  · exact node4562
  · exact node4563
  · exact node4564
  · exact node4565
  · exact node4566
  · exact node4567
  · exact node4568
  · exact node4569
  · exact node4570
  · exact node4571
  · exact node4572
  · exact node4573
  · exact node4574
  · exact node4575

end Brent.Paper2.JetCertificate
