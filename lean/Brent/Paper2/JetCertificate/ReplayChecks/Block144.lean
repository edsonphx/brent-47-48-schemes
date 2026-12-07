import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4608,4640). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4608 : checkNode (4608 : NodeIndex) = true := by
  decide +kernel

private theorem node4609 : checkNode (4609 : NodeIndex) = true := by
  decide +kernel

private theorem node4610 : checkNode (4610 : NodeIndex) = true := by
  decide +kernel

private theorem node4611 : checkNode (4611 : NodeIndex) = true := by
  decide +kernel

private theorem node4612 : checkNode (4612 : NodeIndex) = true := by
  decide +kernel

private theorem node4613 : checkNode (4613 : NodeIndex) = true := by
  decide +kernel

private theorem node4614 : checkNode (4614 : NodeIndex) = true := by
  decide +kernel

private theorem node4615 : checkNode (4615 : NodeIndex) = true := by
  decide +kernel

private theorem node4616 : checkNode (4616 : NodeIndex) = true := by
  decide +kernel

private theorem node4617 : checkNode (4617 : NodeIndex) = true := by
  decide +kernel

private theorem node4618 : checkNode (4618 : NodeIndex) = true := by
  decide +kernel

private theorem node4619 : checkNode (4619 : NodeIndex) = true := by
  decide +kernel

private theorem node4620 : checkNode (4620 : NodeIndex) = true := by
  decide +kernel

private theorem node4621 : checkNode (4621 : NodeIndex) = true := by
  decide +kernel

private theorem node4622 : checkNode (4622 : NodeIndex) = true := by
  decide +kernel

private theorem node4623 : checkNode (4623 : NodeIndex) = true := by
  decide +kernel

private theorem node4624 : checkNode (4624 : NodeIndex) = true := by
  decide +kernel

private theorem node4625 : checkNode (4625 : NodeIndex) = true := by
  decide +kernel

private theorem node4626 : checkNode (4626 : NodeIndex) = true := by
  decide +kernel

private theorem node4627 : checkNode (4627 : NodeIndex) = true := by
  decide +kernel

private theorem node4628 : checkNode (4628 : NodeIndex) = true := by
  decide +kernel

private theorem node4629 : checkNode (4629 : NodeIndex) = true := by
  decide +kernel

private theorem node4630 : checkNode (4630 : NodeIndex) = true := by
  decide +kernel

private theorem node4631 : checkNode (4631 : NodeIndex) = true := by
  decide +kernel

private theorem node4632 : checkNode (4632 : NodeIndex) = true := by
  decide +kernel

private theorem node4633 : checkNode (4633 : NodeIndex) = true := by
  decide +kernel

private theorem node4634 : checkNode (4634 : NodeIndex) = true := by
  decide +kernel

private theorem node4635 : checkNode (4635 : NodeIndex) = true := by
  decide +kernel

private theorem node4636 : checkNode (4636 : NodeIndex) = true := by
  decide +kernel

private theorem node4637 : checkNode (4637 : NodeIndex) = true := by
  decide +kernel

private theorem node4638 : checkNode (4638 : NodeIndex) = true := by
  decide +kernel

private theorem node4639 : checkNode (4639 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock144 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4608 + i.val)) = true := by
  fin_cases i
  · exact node4608
  · exact node4609
  · exact node4610
  · exact node4611
  · exact node4612
  · exact node4613
  · exact node4614
  · exact node4615
  · exact node4616
  · exact node4617
  · exact node4618
  · exact node4619
  · exact node4620
  · exact node4621
  · exact node4622
  · exact node4623
  · exact node4624
  · exact node4625
  · exact node4626
  · exact node4627
  · exact node4628
  · exact node4629
  · exact node4630
  · exact node4631
  · exact node4632
  · exact node4633
  · exact node4634
  · exact node4635
  · exact node4636
  · exact node4637
  · exact node4638
  · exact node4639

end Brent.Paper2.JetCertificate
