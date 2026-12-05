import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2976,3008). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2976 : checkNode (2976 : NodeIndex) = true := by
  decide +kernel

private theorem node2977 : checkNode (2977 : NodeIndex) = true := by
  decide +kernel

private theorem node2978 : checkNode (2978 : NodeIndex) = true := by
  decide +kernel

private theorem node2979 : checkNode (2979 : NodeIndex) = true := by
  decide +kernel

private theorem node2980 : checkNode (2980 : NodeIndex) = true := by
  decide +kernel

private theorem node2981 : checkNode (2981 : NodeIndex) = true := by
  decide +kernel

private theorem node2982 : checkNode (2982 : NodeIndex) = true := by
  decide +kernel

private theorem node2983 : checkNode (2983 : NodeIndex) = true := by
  decide +kernel

private theorem node2984 : checkNode (2984 : NodeIndex) = true := by
  decide +kernel

private theorem node2985 : checkNode (2985 : NodeIndex) = true := by
  decide +kernel

private theorem node2986 : checkNode (2986 : NodeIndex) = true := by
  decide +kernel

private theorem node2987 : checkNode (2987 : NodeIndex) = true := by
  decide +kernel

private theorem node2988 : checkNode (2988 : NodeIndex) = true := by
  decide +kernel

private theorem node2989 : checkNode (2989 : NodeIndex) = true := by
  decide +kernel

private theorem node2990 : checkNode (2990 : NodeIndex) = true := by
  decide +kernel

private theorem node2991 : checkNode (2991 : NodeIndex) = true := by
  decide +kernel

private theorem node2992 : checkNode (2992 : NodeIndex) = true := by
  decide +kernel

private theorem node2993 : checkNode (2993 : NodeIndex) = true := by
  decide +kernel

private theorem node2994 : checkNode (2994 : NodeIndex) = true := by
  decide +kernel

private theorem node2995 : checkNode (2995 : NodeIndex) = true := by
  decide +kernel

private theorem node2996 : checkNode (2996 : NodeIndex) = true := by
  decide +kernel

private theorem node2997 : checkNode (2997 : NodeIndex) = true := by
  decide +kernel

private theorem node2998 : checkNode (2998 : NodeIndex) = true := by
  decide +kernel

private theorem node2999 : checkNode (2999 : NodeIndex) = true := by
  decide +kernel

private theorem node3000 : checkNode (3000 : NodeIndex) = true := by
  decide +kernel

private theorem node3001 : checkNode (3001 : NodeIndex) = true := by
  decide +kernel

private theorem node3002 : checkNode (3002 : NodeIndex) = true := by
  decide +kernel

private theorem node3003 : checkNode (3003 : NodeIndex) = true := by
  decide +kernel

private theorem node3004 : checkNode (3004 : NodeIndex) = true := by
  decide +kernel

private theorem node3005 : checkNode (3005 : NodeIndex) = true := by
  decide +kernel

private theorem node3006 : checkNode (3006 : NodeIndex) = true := by
  decide +kernel

private theorem node3007 : checkNode (3007 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock093 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2976 + i.val)) = true := by
  fin_cases i
  · exact node2976
  · exact node2977
  · exact node2978
  · exact node2979
  · exact node2980
  · exact node2981
  · exact node2982
  · exact node2983
  · exact node2984
  · exact node2985
  · exact node2986
  · exact node2987
  · exact node2988
  · exact node2989
  · exact node2990
  · exact node2991
  · exact node2992
  · exact node2993
  · exact node2994
  · exact node2995
  · exact node2996
  · exact node2997
  · exact node2998
  · exact node2999
  · exact node3000
  · exact node3001
  · exact node3002
  · exact node3003
  · exact node3004
  · exact node3005
  · exact node3006
  · exact node3007

end Brent.Paper2.JetCertificate
