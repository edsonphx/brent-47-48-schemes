import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4672,4704). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4672 : checkNode (4672 : NodeIndex) = true := by
  decide +kernel

private theorem node4673 : checkNode (4673 : NodeIndex) = true := by
  decide +kernel

private theorem node4674 : checkNode (4674 : NodeIndex) = true := by
  decide +kernel

private theorem node4675 : checkNode (4675 : NodeIndex) = true := by
  decide +kernel

private theorem node4676 : checkNode (4676 : NodeIndex) = true := by
  decide +kernel

private theorem node4677 : checkNode (4677 : NodeIndex) = true := by
  decide +kernel

private theorem node4678 : checkNode (4678 : NodeIndex) = true := by
  decide +kernel

private theorem node4679 : checkNode (4679 : NodeIndex) = true := by
  decide +kernel

private theorem node4680 : checkNode (4680 : NodeIndex) = true := by
  decide +kernel

private theorem node4681 : checkNode (4681 : NodeIndex) = true := by
  decide +kernel

private theorem node4682 : checkNode (4682 : NodeIndex) = true := by
  decide +kernel

private theorem node4683 : checkNode (4683 : NodeIndex) = true := by
  decide +kernel

private theorem node4684 : checkNode (4684 : NodeIndex) = true := by
  decide +kernel

private theorem node4685 : checkNode (4685 : NodeIndex) = true := by
  decide +kernel

private theorem node4686 : checkNode (4686 : NodeIndex) = true := by
  decide +kernel

private theorem node4687 : checkNode (4687 : NodeIndex) = true := by
  decide +kernel

private theorem node4688 : checkNode (4688 : NodeIndex) = true := by
  decide +kernel

private theorem node4689 : checkNode (4689 : NodeIndex) = true := by
  decide +kernel

private theorem node4690 : checkNode (4690 : NodeIndex) = true := by
  decide +kernel

private theorem node4691 : checkNode (4691 : NodeIndex) = true := by
  decide +kernel

private theorem node4692 : checkNode (4692 : NodeIndex) = true := by
  decide +kernel

private theorem node4693 : checkNode (4693 : NodeIndex) = true := by
  decide +kernel

private theorem node4694 : checkNode (4694 : NodeIndex) = true := by
  decide +kernel

private theorem node4695 : checkNode (4695 : NodeIndex) = true := by
  decide +kernel

private theorem node4696 : checkNode (4696 : NodeIndex) = true := by
  decide +kernel

private theorem node4697 : checkNode (4697 : NodeIndex) = true := by
  decide +kernel

private theorem node4698 : checkNode (4698 : NodeIndex) = true := by
  decide +kernel

private theorem node4699 : checkNode (4699 : NodeIndex) = true := by
  decide +kernel

private theorem node4700 : checkNode (4700 : NodeIndex) = true := by
  decide +kernel

private theorem node4701 : checkNode (4701 : NodeIndex) = true := by
  decide +kernel

private theorem node4702 : checkNode (4702 : NodeIndex) = true := by
  decide +kernel

private theorem node4703 : checkNode (4703 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock146 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4672 + i.val)) = true := by
  fin_cases i
  · exact node4672
  · exact node4673
  · exact node4674
  · exact node4675
  · exact node4676
  · exact node4677
  · exact node4678
  · exact node4679
  · exact node4680
  · exact node4681
  · exact node4682
  · exact node4683
  · exact node4684
  · exact node4685
  · exact node4686
  · exact node4687
  · exact node4688
  · exact node4689
  · exact node4690
  · exact node4691
  · exact node4692
  · exact node4693
  · exact node4694
  · exact node4695
  · exact node4696
  · exact node4697
  · exact node4698
  · exact node4699
  · exact node4700
  · exact node4701
  · exact node4702
  · exact node4703

end Brent.Paper2.JetCertificate
