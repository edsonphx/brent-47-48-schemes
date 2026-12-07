import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [896,928). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0896 : checkNode (896 : NodeIndex) = true := by
  decide +kernel

private theorem node0897 : checkNode (897 : NodeIndex) = true := by
  decide +kernel

private theorem node0898 : checkNode (898 : NodeIndex) = true := by
  decide +kernel

private theorem node0899 : checkNode (899 : NodeIndex) = true := by
  decide +kernel

private theorem node0900 : checkNode (900 : NodeIndex) = true := by
  decide +kernel

private theorem node0901 : checkNode (901 : NodeIndex) = true := by
  decide +kernel

private theorem node0902 : checkNode (902 : NodeIndex) = true := by
  decide +kernel

private theorem node0903 : checkNode (903 : NodeIndex) = true := by
  decide +kernel

private theorem node0904 : checkNode (904 : NodeIndex) = true := by
  decide +kernel

private theorem node0905 : checkNode (905 : NodeIndex) = true := by
  decide +kernel

private theorem node0906 : checkNode (906 : NodeIndex) = true := by
  decide +kernel

private theorem node0907 : checkNode (907 : NodeIndex) = true := by
  decide +kernel

private theorem node0908 : checkNode (908 : NodeIndex) = true := by
  decide +kernel

private theorem node0909 : checkNode (909 : NodeIndex) = true := by
  decide +kernel

private theorem node0910 : checkNode (910 : NodeIndex) = true := by
  decide +kernel

private theorem node0911 : checkNode (911 : NodeIndex) = true := by
  decide +kernel

private theorem node0912 : checkNode (912 : NodeIndex) = true := by
  decide +kernel

private theorem node0913 : checkNode (913 : NodeIndex) = true := by
  decide +kernel

private theorem node0914 : checkNode (914 : NodeIndex) = true := by
  decide +kernel

private theorem node0915 : checkNode (915 : NodeIndex) = true := by
  decide +kernel

private theorem node0916 : checkNode (916 : NodeIndex) = true := by
  decide +kernel

private theorem node0917 : checkNode (917 : NodeIndex) = true := by
  decide +kernel

private theorem node0918 : checkNode (918 : NodeIndex) = true := by
  decide +kernel

private theorem node0919 : checkNode (919 : NodeIndex) = true := by
  decide +kernel

private theorem node0920 : checkNode (920 : NodeIndex) = true := by
  decide +kernel

private theorem node0921 : checkNode (921 : NodeIndex) = true := by
  decide +kernel

private theorem node0922 : checkNode (922 : NodeIndex) = true := by
  decide +kernel

private theorem node0923 : checkNode (923 : NodeIndex) = true := by
  decide +kernel

private theorem node0924 : checkNode (924 : NodeIndex) = true := by
  decide +kernel

private theorem node0925 : checkNode (925 : NodeIndex) = true := by
  decide +kernel

private theorem node0926 : checkNode (926 : NodeIndex) = true := by
  decide +kernel

private theorem node0927 : checkNode (927 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock028 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (896 + i.val)) = true := by
  fin_cases i
  · exact node0896
  · exact node0897
  · exact node0898
  · exact node0899
  · exact node0900
  · exact node0901
  · exact node0902
  · exact node0903
  · exact node0904
  · exact node0905
  · exact node0906
  · exact node0907
  · exact node0908
  · exact node0909
  · exact node0910
  · exact node0911
  · exact node0912
  · exact node0913
  · exact node0914
  · exact node0915
  · exact node0916
  · exact node0917
  · exact node0918
  · exact node0919
  · exact node0920
  · exact node0921
  · exact node0922
  · exact node0923
  · exact node0924
  · exact node0925
  · exact node0926
  · exact node0927

end Brent.Paper2.JetCertificate
