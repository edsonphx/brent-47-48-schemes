import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [608,640). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0608 : checkNode (608 : NodeIndex) = true := by
  decide +kernel

private theorem node0609 : checkNode (609 : NodeIndex) = true := by
  decide +kernel

private theorem node0610 : checkNode (610 : NodeIndex) = true := by
  decide +kernel

private theorem node0611 : checkNode (611 : NodeIndex) = true := by
  decide +kernel

private theorem node0612 : checkNode (612 : NodeIndex) = true := by
  decide +kernel

private theorem node0613 : checkNode (613 : NodeIndex) = true := by
  decide +kernel

private theorem node0614 : checkNode (614 : NodeIndex) = true := by
  decide +kernel

private theorem node0615 : checkNode (615 : NodeIndex) = true := by
  decide +kernel

private theorem node0616 : checkNode (616 : NodeIndex) = true := by
  decide +kernel

private theorem node0617 : checkNode (617 : NodeIndex) = true := by
  decide +kernel

private theorem node0618 : checkNode (618 : NodeIndex) = true := by
  decide +kernel

private theorem node0619 : checkNode (619 : NodeIndex) = true := by
  decide +kernel

private theorem node0620 : checkNode (620 : NodeIndex) = true := by
  decide +kernel

private theorem node0621 : checkNode (621 : NodeIndex) = true := by
  decide +kernel

private theorem node0622 : checkNode (622 : NodeIndex) = true := by
  decide +kernel

private theorem node0623 : checkNode (623 : NodeIndex) = true := by
  decide +kernel

private theorem node0624 : checkNode (624 : NodeIndex) = true := by
  decide +kernel

private theorem node0625 : checkNode (625 : NodeIndex) = true := by
  decide +kernel

private theorem node0626 : checkNode (626 : NodeIndex) = true := by
  decide +kernel

private theorem node0627 : checkNode (627 : NodeIndex) = true := by
  decide +kernel

private theorem node0628 : checkNode (628 : NodeIndex) = true := by
  decide +kernel

private theorem node0629 : checkNode (629 : NodeIndex) = true := by
  decide +kernel

private theorem node0630 : checkNode (630 : NodeIndex) = true := by
  decide +kernel

private theorem node0631 : checkNode (631 : NodeIndex) = true := by
  decide +kernel

private theorem node0632 : checkNode (632 : NodeIndex) = true := by
  decide +kernel

private theorem node0633 : checkNode (633 : NodeIndex) = true := by
  decide +kernel

private theorem node0634 : checkNode (634 : NodeIndex) = true := by
  decide +kernel

private theorem node0635 : checkNode (635 : NodeIndex) = true := by
  decide +kernel

private theorem node0636 : checkNode (636 : NodeIndex) = true := by
  decide +kernel

private theorem node0637 : checkNode (637 : NodeIndex) = true := by
  decide +kernel

private theorem node0638 : checkNode (638 : NodeIndex) = true := by
  decide +kernel

private theorem node0639 : checkNode (639 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock019 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (608 + i.val)) = true := by
  fin_cases i
  · exact node0608
  · exact node0609
  · exact node0610
  · exact node0611
  · exact node0612
  · exact node0613
  · exact node0614
  · exact node0615
  · exact node0616
  · exact node0617
  · exact node0618
  · exact node0619
  · exact node0620
  · exact node0621
  · exact node0622
  · exact node0623
  · exact node0624
  · exact node0625
  · exact node0626
  · exact node0627
  · exact node0628
  · exact node0629
  · exact node0630
  · exact node0631
  · exact node0632
  · exact node0633
  · exact node0634
  · exact node0635
  · exact node0636
  · exact node0637
  · exact node0638
  · exact node0639

end Brent.Paper2.JetCertificate
