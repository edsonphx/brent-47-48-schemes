import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [832,864). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0832 : checkNode (832 : NodeIndex) = true := by
  decide +kernel

private theorem node0833 : checkNode (833 : NodeIndex) = true := by
  decide +kernel

private theorem node0834 : checkNode (834 : NodeIndex) = true := by
  decide +kernel

private theorem node0835 : checkNode (835 : NodeIndex) = true := by
  decide +kernel

private theorem node0836 : checkNode (836 : NodeIndex) = true := by
  decide +kernel

private theorem node0837 : checkNode (837 : NodeIndex) = true := by
  decide +kernel

private theorem node0838 : checkNode (838 : NodeIndex) = true := by
  decide +kernel

private theorem node0839 : checkNode (839 : NodeIndex) = true := by
  decide +kernel

private theorem node0840 : checkNode (840 : NodeIndex) = true := by
  decide +kernel

private theorem node0841 : checkNode (841 : NodeIndex) = true := by
  decide +kernel

private theorem node0842 : checkNode (842 : NodeIndex) = true := by
  decide +kernel

private theorem node0843 : checkNode (843 : NodeIndex) = true := by
  decide +kernel

private theorem node0844 : checkNode (844 : NodeIndex) = true := by
  decide +kernel

private theorem node0845 : checkNode (845 : NodeIndex) = true := by
  decide +kernel

private theorem node0846 : checkNode (846 : NodeIndex) = true := by
  decide +kernel

private theorem node0847 : checkNode (847 : NodeIndex) = true := by
  decide +kernel

private theorem node0848 : checkNode (848 : NodeIndex) = true := by
  decide +kernel

private theorem node0849 : checkNode (849 : NodeIndex) = true := by
  decide +kernel

private theorem node0850 : checkNode (850 : NodeIndex) = true := by
  decide +kernel

private theorem node0851 : checkNode (851 : NodeIndex) = true := by
  decide +kernel

private theorem node0852 : checkNode (852 : NodeIndex) = true := by
  decide +kernel

private theorem node0853 : checkNode (853 : NodeIndex) = true := by
  decide +kernel

private theorem node0854 : checkNode (854 : NodeIndex) = true := by
  decide +kernel

private theorem node0855 : checkNode (855 : NodeIndex) = true := by
  decide +kernel

private theorem node0856 : checkNode (856 : NodeIndex) = true := by
  decide +kernel

private theorem node0857 : checkNode (857 : NodeIndex) = true := by
  decide +kernel

private theorem node0858 : checkNode (858 : NodeIndex) = true := by
  decide +kernel

private theorem node0859 : checkNode (859 : NodeIndex) = true := by
  decide +kernel

private theorem node0860 : checkNode (860 : NodeIndex) = true := by
  decide +kernel

private theorem node0861 : checkNode (861 : NodeIndex) = true := by
  decide +kernel

private theorem node0862 : checkNode (862 : NodeIndex) = true := by
  decide +kernel

private theorem node0863 : checkNode (863 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock026 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (832 + i.val)) = true := by
  fin_cases i
  · exact node0832
  · exact node0833
  · exact node0834
  · exact node0835
  · exact node0836
  · exact node0837
  · exact node0838
  · exact node0839
  · exact node0840
  · exact node0841
  · exact node0842
  · exact node0843
  · exact node0844
  · exact node0845
  · exact node0846
  · exact node0847
  · exact node0848
  · exact node0849
  · exact node0850
  · exact node0851
  · exact node0852
  · exact node0853
  · exact node0854
  · exact node0855
  · exact node0856
  · exact node0857
  · exact node0858
  · exact node0859
  · exact node0860
  · exact node0861
  · exact node0862
  · exact node0863

end Brent.Paper2.JetCertificate
