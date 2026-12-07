import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4832,4864). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4832 : checkNode (4832 : NodeIndex) = true := by
  decide +kernel

private theorem node4833 : checkNode (4833 : NodeIndex) = true := by
  decide +kernel

private theorem node4834 : checkNode (4834 : NodeIndex) = true := by
  decide +kernel

private theorem node4835 : checkNode (4835 : NodeIndex) = true := by
  decide +kernel

private theorem node4836 : checkNode (4836 : NodeIndex) = true := by
  decide +kernel

private theorem node4837 : checkNode (4837 : NodeIndex) = true := by
  decide +kernel

private theorem node4838 : checkNode (4838 : NodeIndex) = true := by
  decide +kernel

private theorem node4839 : checkNode (4839 : NodeIndex) = true := by
  decide +kernel

private theorem node4840 : checkNode (4840 : NodeIndex) = true := by
  decide +kernel

private theorem node4841 : checkNode (4841 : NodeIndex) = true := by
  decide +kernel

private theorem node4842 : checkNode (4842 : NodeIndex) = true := by
  decide +kernel

private theorem node4843 : checkNode (4843 : NodeIndex) = true := by
  decide +kernel

private theorem node4844 : checkNode (4844 : NodeIndex) = true := by
  decide +kernel

private theorem node4845 : checkNode (4845 : NodeIndex) = true := by
  decide +kernel

private theorem node4846 : checkNode (4846 : NodeIndex) = true := by
  decide +kernel

private theorem node4847 : checkNode (4847 : NodeIndex) = true := by
  decide +kernel

private theorem node4848 : checkNode (4848 : NodeIndex) = true := by
  decide +kernel

private theorem node4849 : checkNode (4849 : NodeIndex) = true := by
  decide +kernel

private theorem node4850 : checkNode (4850 : NodeIndex) = true := by
  decide +kernel

private theorem node4851 : checkNode (4851 : NodeIndex) = true := by
  decide +kernel

private theorem node4852 : checkNode (4852 : NodeIndex) = true := by
  decide +kernel

private theorem node4853 : checkNode (4853 : NodeIndex) = true := by
  decide +kernel

private theorem node4854 : checkNode (4854 : NodeIndex) = true := by
  decide +kernel

private theorem node4855 : checkNode (4855 : NodeIndex) = true := by
  decide +kernel

private theorem node4856 : checkNode (4856 : NodeIndex) = true := by
  decide +kernel

private theorem node4857 : checkNode (4857 : NodeIndex) = true := by
  decide +kernel

private theorem node4858 : checkNode (4858 : NodeIndex) = true := by
  decide +kernel

private theorem node4859 : checkNode (4859 : NodeIndex) = true := by
  decide +kernel

private theorem node4860 : checkNode (4860 : NodeIndex) = true := by
  decide +kernel

private theorem node4861 : checkNode (4861 : NodeIndex) = true := by
  decide +kernel

private theorem node4862 : checkNode (4862 : NodeIndex) = true := by
  decide +kernel

private theorem node4863 : checkNode (4863 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock151 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4832 + i.val)) = true := by
  fin_cases i
  · exact node4832
  · exact node4833
  · exact node4834
  · exact node4835
  · exact node4836
  · exact node4837
  · exact node4838
  · exact node4839
  · exact node4840
  · exact node4841
  · exact node4842
  · exact node4843
  · exact node4844
  · exact node4845
  · exact node4846
  · exact node4847
  · exact node4848
  · exact node4849
  · exact node4850
  · exact node4851
  · exact node4852
  · exact node4853
  · exact node4854
  · exact node4855
  · exact node4856
  · exact node4857
  · exact node4858
  · exact node4859
  · exact node4860
  · exact node4861
  · exact node4862
  · exact node4863

end Brent.Paper2.JetCertificate
