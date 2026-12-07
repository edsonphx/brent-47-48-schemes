import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3040,3072). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3040 : checkNode (3040 : NodeIndex) = true := by
  decide +kernel

private theorem node3041 : checkNode (3041 : NodeIndex) = true := by
  decide +kernel

private theorem node3042 : checkNode (3042 : NodeIndex) = true := by
  decide +kernel

private theorem node3043 : checkNode (3043 : NodeIndex) = true := by
  decide +kernel

private theorem node3044 : checkNode (3044 : NodeIndex) = true := by
  decide +kernel

private theorem node3045 : checkNode (3045 : NodeIndex) = true := by
  decide +kernel

private theorem node3046 : checkNode (3046 : NodeIndex) = true := by
  decide +kernel

private theorem node3047 : checkNode (3047 : NodeIndex) = true := by
  decide +kernel

private theorem node3048 : checkNode (3048 : NodeIndex) = true := by
  decide +kernel

private theorem node3049 : checkNode (3049 : NodeIndex) = true := by
  decide +kernel

private theorem node3050 : checkNode (3050 : NodeIndex) = true := by
  decide +kernel

private theorem node3051 : checkNode (3051 : NodeIndex) = true := by
  decide +kernel

private theorem node3052 : checkNode (3052 : NodeIndex) = true := by
  decide +kernel

private theorem node3053 : checkNode (3053 : NodeIndex) = true := by
  decide +kernel

private theorem node3054 : checkNode (3054 : NodeIndex) = true := by
  decide +kernel

private theorem node3055 : checkNode (3055 : NodeIndex) = true := by
  decide +kernel

private theorem node3056 : checkNode (3056 : NodeIndex) = true := by
  decide +kernel

private theorem node3057 : checkNode (3057 : NodeIndex) = true := by
  decide +kernel

private theorem node3058 : checkNode (3058 : NodeIndex) = true := by
  decide +kernel

private theorem node3059 : checkNode (3059 : NodeIndex) = true := by
  decide +kernel

private theorem node3060 : checkNode (3060 : NodeIndex) = true := by
  decide +kernel

private theorem node3061 : checkNode (3061 : NodeIndex) = true := by
  decide +kernel

private theorem node3062 : checkNode (3062 : NodeIndex) = true := by
  decide +kernel

private theorem node3063 : checkNode (3063 : NodeIndex) = true := by
  decide +kernel

private theorem node3064 : checkNode (3064 : NodeIndex) = true := by
  decide +kernel

private theorem node3065 : checkNode (3065 : NodeIndex) = true := by
  decide +kernel

private theorem node3066 : checkNode (3066 : NodeIndex) = true := by
  decide +kernel

private theorem node3067 : checkNode (3067 : NodeIndex) = true := by
  decide +kernel

private theorem node3068 : checkNode (3068 : NodeIndex) = true := by
  decide +kernel

private theorem node3069 : checkNode (3069 : NodeIndex) = true := by
  decide +kernel

private theorem node3070 : checkNode (3070 : NodeIndex) = true := by
  decide +kernel

private theorem node3071 : checkNode (3071 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock095 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3040 + i.val)) = true := by
  fin_cases i
  · exact node3040
  · exact node3041
  · exact node3042
  · exact node3043
  · exact node3044
  · exact node3045
  · exact node3046
  · exact node3047
  · exact node3048
  · exact node3049
  · exact node3050
  · exact node3051
  · exact node3052
  · exact node3053
  · exact node3054
  · exact node3055
  · exact node3056
  · exact node3057
  · exact node3058
  · exact node3059
  · exact node3060
  · exact node3061
  · exact node3062
  · exact node3063
  · exact node3064
  · exact node3065
  · exact node3066
  · exact node3067
  · exact node3068
  · exact node3069
  · exact node3070
  · exact node3071

end Brent.Paper2.JetCertificate
