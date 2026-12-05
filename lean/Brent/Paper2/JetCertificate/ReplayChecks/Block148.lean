import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4736,4768). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4736 : checkNode (4736 : NodeIndex) = true := by
  decide +kernel

private theorem node4737 : checkNode (4737 : NodeIndex) = true := by
  decide +kernel

private theorem node4738 : checkNode (4738 : NodeIndex) = true := by
  decide +kernel

private theorem node4739 : checkNode (4739 : NodeIndex) = true := by
  decide +kernel

private theorem node4740 : checkNode (4740 : NodeIndex) = true := by
  decide +kernel

private theorem node4741 : checkNode (4741 : NodeIndex) = true := by
  decide +kernel

private theorem node4742 : checkNode (4742 : NodeIndex) = true := by
  decide +kernel

private theorem node4743 : checkNode (4743 : NodeIndex) = true := by
  decide +kernel

private theorem node4744 : checkNode (4744 : NodeIndex) = true := by
  decide +kernel

private theorem node4745 : checkNode (4745 : NodeIndex) = true := by
  decide +kernel

private theorem node4746 : checkNode (4746 : NodeIndex) = true := by
  decide +kernel

private theorem node4747 : checkNode (4747 : NodeIndex) = true := by
  decide +kernel

private theorem node4748 : checkNode (4748 : NodeIndex) = true := by
  decide +kernel

private theorem node4749 : checkNode (4749 : NodeIndex) = true := by
  decide +kernel

private theorem node4750 : checkNode (4750 : NodeIndex) = true := by
  decide +kernel

private theorem node4751 : checkNode (4751 : NodeIndex) = true := by
  decide +kernel

private theorem node4752 : checkNode (4752 : NodeIndex) = true := by
  decide +kernel

private theorem node4753 : checkNode (4753 : NodeIndex) = true := by
  decide +kernel

private theorem node4754 : checkNode (4754 : NodeIndex) = true := by
  decide +kernel

private theorem node4755 : checkNode (4755 : NodeIndex) = true := by
  decide +kernel

private theorem node4756 : checkNode (4756 : NodeIndex) = true := by
  decide +kernel

private theorem node4757 : checkNode (4757 : NodeIndex) = true := by
  decide +kernel

private theorem node4758 : checkNode (4758 : NodeIndex) = true := by
  decide +kernel

private theorem node4759 : checkNode (4759 : NodeIndex) = true := by
  decide +kernel

private theorem node4760 : checkNode (4760 : NodeIndex) = true := by
  decide +kernel

private theorem node4761 : checkNode (4761 : NodeIndex) = true := by
  decide +kernel

private theorem node4762 : checkNode (4762 : NodeIndex) = true := by
  decide +kernel

private theorem node4763 : checkNode (4763 : NodeIndex) = true := by
  decide +kernel

private theorem node4764 : checkNode (4764 : NodeIndex) = true := by
  decide +kernel

private theorem node4765 : checkNode (4765 : NodeIndex) = true := by
  decide +kernel

private theorem node4766 : checkNode (4766 : NodeIndex) = true := by
  decide +kernel

private theorem node4767 : checkNode (4767 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock148 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4736 + i.val)) = true := by
  fin_cases i
  · exact node4736
  · exact node4737
  · exact node4738
  · exact node4739
  · exact node4740
  · exact node4741
  · exact node4742
  · exact node4743
  · exact node4744
  · exact node4745
  · exact node4746
  · exact node4747
  · exact node4748
  · exact node4749
  · exact node4750
  · exact node4751
  · exact node4752
  · exact node4753
  · exact node4754
  · exact node4755
  · exact node4756
  · exact node4757
  · exact node4758
  · exact node4759
  · exact node4760
  · exact node4761
  · exact node4762
  · exact node4763
  · exact node4764
  · exact node4765
  · exact node4766
  · exact node4767

end Brent.Paper2.JetCertificate
