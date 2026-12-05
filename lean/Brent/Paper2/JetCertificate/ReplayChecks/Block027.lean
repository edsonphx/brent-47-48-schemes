import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [864,896). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0864 : checkNode (864 : NodeIndex) = true := by
  decide +kernel

private theorem node0865 : checkNode (865 : NodeIndex) = true := by
  decide +kernel

private theorem node0866 : checkNode (866 : NodeIndex) = true := by
  decide +kernel

private theorem node0867 : checkNode (867 : NodeIndex) = true := by
  decide +kernel

private theorem node0868 : checkNode (868 : NodeIndex) = true := by
  decide +kernel

private theorem node0869 : checkNode (869 : NodeIndex) = true := by
  decide +kernel

private theorem node0870 : checkNode (870 : NodeIndex) = true := by
  decide +kernel

private theorem node0871 : checkNode (871 : NodeIndex) = true := by
  decide +kernel

private theorem node0872 : checkNode (872 : NodeIndex) = true := by
  decide +kernel

private theorem node0873 : checkNode (873 : NodeIndex) = true := by
  decide +kernel

private theorem node0874 : checkNode (874 : NodeIndex) = true := by
  decide +kernel

private theorem node0875 : checkNode (875 : NodeIndex) = true := by
  decide +kernel

private theorem node0876 : checkNode (876 : NodeIndex) = true := by
  decide +kernel

private theorem node0877 : checkNode (877 : NodeIndex) = true := by
  decide +kernel

private theorem node0878 : checkNode (878 : NodeIndex) = true := by
  decide +kernel

private theorem node0879 : checkNode (879 : NodeIndex) = true := by
  decide +kernel

private theorem node0880 : checkNode (880 : NodeIndex) = true := by
  decide +kernel

private theorem node0881 : checkNode (881 : NodeIndex) = true := by
  decide +kernel

private theorem node0882 : checkNode (882 : NodeIndex) = true := by
  decide +kernel

private theorem node0883 : checkNode (883 : NodeIndex) = true := by
  decide +kernel

private theorem node0884 : checkNode (884 : NodeIndex) = true := by
  decide +kernel

private theorem node0885 : checkNode (885 : NodeIndex) = true := by
  decide +kernel

private theorem node0886 : checkNode (886 : NodeIndex) = true := by
  decide +kernel

private theorem node0887 : checkNode (887 : NodeIndex) = true := by
  decide +kernel

private theorem node0888 : checkNode (888 : NodeIndex) = true := by
  decide +kernel

private theorem node0889 : checkNode (889 : NodeIndex) = true := by
  decide +kernel

private theorem node0890 : checkNode (890 : NodeIndex) = true := by
  decide +kernel

private theorem node0891 : checkNode (891 : NodeIndex) = true := by
  decide +kernel

private theorem node0892 : checkNode (892 : NodeIndex) = true := by
  decide +kernel

private theorem node0893 : checkNode (893 : NodeIndex) = true := by
  decide +kernel

private theorem node0894 : checkNode (894 : NodeIndex) = true := by
  decide +kernel

private theorem node0895 : checkNode (895 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock027 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (864 + i.val)) = true := by
  fin_cases i
  · exact node0864
  · exact node0865
  · exact node0866
  · exact node0867
  · exact node0868
  · exact node0869
  · exact node0870
  · exact node0871
  · exact node0872
  · exact node0873
  · exact node0874
  · exact node0875
  · exact node0876
  · exact node0877
  · exact node0878
  · exact node0879
  · exact node0880
  · exact node0881
  · exact node0882
  · exact node0883
  · exact node0884
  · exact node0885
  · exact node0886
  · exact node0887
  · exact node0888
  · exact node0889
  · exact node0890
  · exact node0891
  · exact node0892
  · exact node0893
  · exact node0894
  · exact node0895

end Brent.Paper2.JetCertificate
