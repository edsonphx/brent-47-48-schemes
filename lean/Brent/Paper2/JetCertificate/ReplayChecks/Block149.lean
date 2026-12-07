import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4768,4800). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4768 : checkNode (4768 : NodeIndex) = true := by
  decide +kernel

private theorem node4769 : checkNode (4769 : NodeIndex) = true := by
  decide +kernel

private theorem node4770 : checkNode (4770 : NodeIndex) = true := by
  decide +kernel

private theorem node4771 : checkNode (4771 : NodeIndex) = true := by
  decide +kernel

private theorem node4772 : checkNode (4772 : NodeIndex) = true := by
  decide +kernel

private theorem node4773 : checkNode (4773 : NodeIndex) = true := by
  decide +kernel

private theorem node4774 : checkNode (4774 : NodeIndex) = true := by
  decide +kernel

private theorem node4775 : checkNode (4775 : NodeIndex) = true := by
  decide +kernel

private theorem node4776 : checkNode (4776 : NodeIndex) = true := by
  decide +kernel

private theorem node4777 : checkNode (4777 : NodeIndex) = true := by
  decide +kernel

private theorem node4778 : checkNode (4778 : NodeIndex) = true := by
  decide +kernel

private theorem node4779 : checkNode (4779 : NodeIndex) = true := by
  decide +kernel

private theorem node4780 : checkNode (4780 : NodeIndex) = true := by
  decide +kernel

private theorem node4781 : checkNode (4781 : NodeIndex) = true := by
  decide +kernel

private theorem node4782 : checkNode (4782 : NodeIndex) = true := by
  decide +kernel

private theorem node4783 : checkNode (4783 : NodeIndex) = true := by
  decide +kernel

private theorem node4784 : checkNode (4784 : NodeIndex) = true := by
  decide +kernel

private theorem node4785 : checkNode (4785 : NodeIndex) = true := by
  decide +kernel

private theorem node4786 : checkNode (4786 : NodeIndex) = true := by
  decide +kernel

private theorem node4787 : checkNode (4787 : NodeIndex) = true := by
  decide +kernel

private theorem node4788 : checkNode (4788 : NodeIndex) = true := by
  decide +kernel

private theorem node4789 : checkNode (4789 : NodeIndex) = true := by
  decide +kernel

private theorem node4790 : checkNode (4790 : NodeIndex) = true := by
  decide +kernel

private theorem node4791 : checkNode (4791 : NodeIndex) = true := by
  decide +kernel

private theorem node4792 : checkNode (4792 : NodeIndex) = true := by
  decide +kernel

private theorem node4793 : checkNode (4793 : NodeIndex) = true := by
  decide +kernel

private theorem node4794 : checkNode (4794 : NodeIndex) = true := by
  decide +kernel

private theorem node4795 : checkNode (4795 : NodeIndex) = true := by
  decide +kernel

private theorem node4796 : checkNode (4796 : NodeIndex) = true := by
  decide +kernel

private theorem node4797 : checkNode (4797 : NodeIndex) = true := by
  decide +kernel

private theorem node4798 : checkNode (4798 : NodeIndex) = true := by
  decide +kernel

private theorem node4799 : checkNode (4799 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock149 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4768 + i.val)) = true := by
  fin_cases i
  · exact node4768
  · exact node4769
  · exact node4770
  · exact node4771
  · exact node4772
  · exact node4773
  · exact node4774
  · exact node4775
  · exact node4776
  · exact node4777
  · exact node4778
  · exact node4779
  · exact node4780
  · exact node4781
  · exact node4782
  · exact node4783
  · exact node4784
  · exact node4785
  · exact node4786
  · exact node4787
  · exact node4788
  · exact node4789
  · exact node4790
  · exact node4791
  · exact node4792
  · exact node4793
  · exact node4794
  · exact node4795
  · exact node4796
  · exact node4797
  · exact node4798
  · exact node4799

end Brent.Paper2.JetCertificate
