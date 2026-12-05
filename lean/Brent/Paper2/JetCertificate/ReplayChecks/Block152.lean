import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4864,4896). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4864 : checkNode (4864 : NodeIndex) = true := by
  decide +kernel

private theorem node4865 : checkNode (4865 : NodeIndex) = true := by
  decide +kernel

private theorem node4866 : checkNode (4866 : NodeIndex) = true := by
  decide +kernel

private theorem node4867 : checkNode (4867 : NodeIndex) = true := by
  decide +kernel

private theorem node4868 : checkNode (4868 : NodeIndex) = true := by
  decide +kernel

private theorem node4869 : checkNode (4869 : NodeIndex) = true := by
  decide +kernel

private theorem node4870 : checkNode (4870 : NodeIndex) = true := by
  decide +kernel

private theorem node4871 : checkNode (4871 : NodeIndex) = true := by
  decide +kernel

private theorem node4872 : checkNode (4872 : NodeIndex) = true := by
  decide +kernel

private theorem node4873 : checkNode (4873 : NodeIndex) = true := by
  decide +kernel

private theorem node4874 : checkNode (4874 : NodeIndex) = true := by
  decide +kernel

private theorem node4875 : checkNode (4875 : NodeIndex) = true := by
  decide +kernel

private theorem node4876 : checkNode (4876 : NodeIndex) = true := by
  decide +kernel

private theorem node4877 : checkNode (4877 : NodeIndex) = true := by
  decide +kernel

private theorem node4878 : checkNode (4878 : NodeIndex) = true := by
  decide +kernel

private theorem node4879 : checkNode (4879 : NodeIndex) = true := by
  decide +kernel

private theorem node4880 : checkNode (4880 : NodeIndex) = true := by
  decide +kernel

private theorem node4881 : checkNode (4881 : NodeIndex) = true := by
  decide +kernel

private theorem node4882 : checkNode (4882 : NodeIndex) = true := by
  decide +kernel

private theorem node4883 : checkNode (4883 : NodeIndex) = true := by
  decide +kernel

private theorem node4884 : checkNode (4884 : NodeIndex) = true := by
  decide +kernel

private theorem node4885 : checkNode (4885 : NodeIndex) = true := by
  decide +kernel

private theorem node4886 : checkNode (4886 : NodeIndex) = true := by
  decide +kernel

private theorem node4887 : checkNode (4887 : NodeIndex) = true := by
  decide +kernel

private theorem node4888 : checkNode (4888 : NodeIndex) = true := by
  decide +kernel

private theorem node4889 : checkNode (4889 : NodeIndex) = true := by
  decide +kernel

private theorem node4890 : checkNode (4890 : NodeIndex) = true := by
  decide +kernel

private theorem node4891 : checkNode (4891 : NodeIndex) = true := by
  decide +kernel

private theorem node4892 : checkNode (4892 : NodeIndex) = true := by
  decide +kernel

private theorem node4893 : checkNode (4893 : NodeIndex) = true := by
  decide +kernel

private theorem node4894 : checkNode (4894 : NodeIndex) = true := by
  decide +kernel

private theorem node4895 : checkNode (4895 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock152 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4864 + i.val)) = true := by
  fin_cases i
  · exact node4864
  · exact node4865
  · exact node4866
  · exact node4867
  · exact node4868
  · exact node4869
  · exact node4870
  · exact node4871
  · exact node4872
  · exact node4873
  · exact node4874
  · exact node4875
  · exact node4876
  · exact node4877
  · exact node4878
  · exact node4879
  · exact node4880
  · exact node4881
  · exact node4882
  · exact node4883
  · exact node4884
  · exact node4885
  · exact node4886
  · exact node4887
  · exact node4888
  · exact node4889
  · exact node4890
  · exact node4891
  · exact node4892
  · exact node4893
  · exact node4894
  · exact node4895

end Brent.Paper2.JetCertificate
