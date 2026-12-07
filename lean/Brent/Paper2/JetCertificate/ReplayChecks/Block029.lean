import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [928,960). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0928 : checkNode (928 : NodeIndex) = true := by
  decide +kernel

private theorem node0929 : checkNode (929 : NodeIndex) = true := by
  decide +kernel

private theorem node0930 : checkNode (930 : NodeIndex) = true := by
  decide +kernel

private theorem node0931 : checkNode (931 : NodeIndex) = true := by
  decide +kernel

private theorem node0932 : checkNode (932 : NodeIndex) = true := by
  decide +kernel

private theorem node0933 : checkNode (933 : NodeIndex) = true := by
  decide +kernel

private theorem node0934 : checkNode (934 : NodeIndex) = true := by
  decide +kernel

private theorem node0935 : checkNode (935 : NodeIndex) = true := by
  decide +kernel

private theorem node0936 : checkNode (936 : NodeIndex) = true := by
  decide +kernel

private theorem node0937 : checkNode (937 : NodeIndex) = true := by
  decide +kernel

private theorem node0938 : checkNode (938 : NodeIndex) = true := by
  decide +kernel

private theorem node0939 : checkNode (939 : NodeIndex) = true := by
  decide +kernel

private theorem node0940 : checkNode (940 : NodeIndex) = true := by
  decide +kernel

private theorem node0941 : checkNode (941 : NodeIndex) = true := by
  decide +kernel

private theorem node0942 : checkNode (942 : NodeIndex) = true := by
  decide +kernel

private theorem node0943 : checkNode (943 : NodeIndex) = true := by
  decide +kernel

private theorem node0944 : checkNode (944 : NodeIndex) = true := by
  decide +kernel

private theorem node0945 : checkNode (945 : NodeIndex) = true := by
  decide +kernel

private theorem node0946 : checkNode (946 : NodeIndex) = true := by
  decide +kernel

private theorem node0947 : checkNode (947 : NodeIndex) = true := by
  decide +kernel

private theorem node0948 : checkNode (948 : NodeIndex) = true := by
  decide +kernel

private theorem node0949 : checkNode (949 : NodeIndex) = true := by
  decide +kernel

private theorem node0950 : checkNode (950 : NodeIndex) = true := by
  decide +kernel

private theorem node0951 : checkNode (951 : NodeIndex) = true := by
  decide +kernel

private theorem node0952 : checkNode (952 : NodeIndex) = true := by
  decide +kernel

private theorem node0953 : checkNode (953 : NodeIndex) = true := by
  decide +kernel

private theorem node0954 : checkNode (954 : NodeIndex) = true := by
  decide +kernel

private theorem node0955 : checkNode (955 : NodeIndex) = true := by
  decide +kernel

private theorem node0956 : checkNode (956 : NodeIndex) = true := by
  decide +kernel

private theorem node0957 : checkNode (957 : NodeIndex) = true := by
  decide +kernel

private theorem node0958 : checkNode (958 : NodeIndex) = true := by
  decide +kernel

private theorem node0959 : checkNode (959 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock029 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (928 + i.val)) = true := by
  fin_cases i
  · exact node0928
  · exact node0929
  · exact node0930
  · exact node0931
  · exact node0932
  · exact node0933
  · exact node0934
  · exact node0935
  · exact node0936
  · exact node0937
  · exact node0938
  · exact node0939
  · exact node0940
  · exact node0941
  · exact node0942
  · exact node0943
  · exact node0944
  · exact node0945
  · exact node0946
  · exact node0947
  · exact node0948
  · exact node0949
  · exact node0950
  · exact node0951
  · exact node0952
  · exact node0953
  · exact node0954
  · exact node0955
  · exact node0956
  · exact node0957
  · exact node0958
  · exact node0959

end Brent.Paper2.JetCertificate
