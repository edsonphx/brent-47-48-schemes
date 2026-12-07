import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4800,4832). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4800 : checkNode (4800 : NodeIndex) = true := by
  decide +kernel

private theorem node4801 : checkNode (4801 : NodeIndex) = true := by
  decide +kernel

private theorem node4802 : checkNode (4802 : NodeIndex) = true := by
  decide +kernel

private theorem node4803 : checkNode (4803 : NodeIndex) = true := by
  decide +kernel

private theorem node4804 : checkNode (4804 : NodeIndex) = true := by
  decide +kernel

private theorem node4805 : checkNode (4805 : NodeIndex) = true := by
  decide +kernel

private theorem node4806 : checkNode (4806 : NodeIndex) = true := by
  decide +kernel

private theorem node4807 : checkNode (4807 : NodeIndex) = true := by
  decide +kernel

private theorem node4808 : checkNode (4808 : NodeIndex) = true := by
  decide +kernel

private theorem node4809 : checkNode (4809 : NodeIndex) = true := by
  decide +kernel

private theorem node4810 : checkNode (4810 : NodeIndex) = true := by
  decide +kernel

private theorem node4811 : checkNode (4811 : NodeIndex) = true := by
  decide +kernel

private theorem node4812 : checkNode (4812 : NodeIndex) = true := by
  decide +kernel

private theorem node4813 : checkNode (4813 : NodeIndex) = true := by
  decide +kernel

private theorem node4814 : checkNode (4814 : NodeIndex) = true := by
  decide +kernel

private theorem node4815 : checkNode (4815 : NodeIndex) = true := by
  decide +kernel

private theorem node4816 : checkNode (4816 : NodeIndex) = true := by
  decide +kernel

private theorem node4817 : checkNode (4817 : NodeIndex) = true := by
  decide +kernel

private theorem node4818 : checkNode (4818 : NodeIndex) = true := by
  decide +kernel

private theorem node4819 : checkNode (4819 : NodeIndex) = true := by
  decide +kernel

private theorem node4820 : checkNode (4820 : NodeIndex) = true := by
  decide +kernel

private theorem node4821 : checkNode (4821 : NodeIndex) = true := by
  decide +kernel

private theorem node4822 : checkNode (4822 : NodeIndex) = true := by
  decide +kernel

private theorem node4823 : checkNode (4823 : NodeIndex) = true := by
  decide +kernel

private theorem node4824 : checkNode (4824 : NodeIndex) = true := by
  decide +kernel

private theorem node4825 : checkNode (4825 : NodeIndex) = true := by
  decide +kernel

private theorem node4826 : checkNode (4826 : NodeIndex) = true := by
  decide +kernel

private theorem node4827 : checkNode (4827 : NodeIndex) = true := by
  decide +kernel

private theorem node4828 : checkNode (4828 : NodeIndex) = true := by
  decide +kernel

private theorem node4829 : checkNode (4829 : NodeIndex) = true := by
  decide +kernel

private theorem node4830 : checkNode (4830 : NodeIndex) = true := by
  decide +kernel

private theorem node4831 : checkNode (4831 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock150 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4800 + i.val)) = true := by
  fin_cases i
  · exact node4800
  · exact node4801
  · exact node4802
  · exact node4803
  · exact node4804
  · exact node4805
  · exact node4806
  · exact node4807
  · exact node4808
  · exact node4809
  · exact node4810
  · exact node4811
  · exact node4812
  · exact node4813
  · exact node4814
  · exact node4815
  · exact node4816
  · exact node4817
  · exact node4818
  · exact node4819
  · exact node4820
  · exact node4821
  · exact node4822
  · exact node4823
  · exact node4824
  · exact node4825
  · exact node4826
  · exact node4827
  · exact node4828
  · exact node4829
  · exact node4830
  · exact node4831

end Brent.Paper2.JetCertificate
