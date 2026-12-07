import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3008,3040). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3008 : checkNode (3008 : NodeIndex) = true := by
  decide +kernel

private theorem node3009 : checkNode (3009 : NodeIndex) = true := by
  decide +kernel

private theorem node3010 : checkNode (3010 : NodeIndex) = true := by
  decide +kernel

private theorem node3011 : checkNode (3011 : NodeIndex) = true := by
  decide +kernel

private theorem node3012 : checkNode (3012 : NodeIndex) = true := by
  decide +kernel

private theorem node3013 : checkNode (3013 : NodeIndex) = true := by
  decide +kernel

private theorem node3014 : checkNode (3014 : NodeIndex) = true := by
  decide +kernel

private theorem node3015 : checkNode (3015 : NodeIndex) = true := by
  decide +kernel

private theorem node3016 : checkNode (3016 : NodeIndex) = true := by
  decide +kernel

private theorem node3017 : checkNode (3017 : NodeIndex) = true := by
  decide +kernel

private theorem node3018 : checkNode (3018 : NodeIndex) = true := by
  decide +kernel

private theorem node3019 : checkNode (3019 : NodeIndex) = true := by
  decide +kernel

private theorem node3020 : checkNode (3020 : NodeIndex) = true := by
  decide +kernel

private theorem node3021 : checkNode (3021 : NodeIndex) = true := by
  decide +kernel

private theorem node3022 : checkNode (3022 : NodeIndex) = true := by
  decide +kernel

private theorem node3023 : checkNode (3023 : NodeIndex) = true := by
  decide +kernel

private theorem node3024 : checkNode (3024 : NodeIndex) = true := by
  decide +kernel

private theorem node3025 : checkNode (3025 : NodeIndex) = true := by
  decide +kernel

private theorem node3026 : checkNode (3026 : NodeIndex) = true := by
  decide +kernel

private theorem node3027 : checkNode (3027 : NodeIndex) = true := by
  decide +kernel

private theorem node3028 : checkNode (3028 : NodeIndex) = true := by
  decide +kernel

private theorem node3029 : checkNode (3029 : NodeIndex) = true := by
  decide +kernel

private theorem node3030 : checkNode (3030 : NodeIndex) = true := by
  decide +kernel

private theorem node3031 : checkNode (3031 : NodeIndex) = true := by
  decide +kernel

private theorem node3032 : checkNode (3032 : NodeIndex) = true := by
  decide +kernel

private theorem node3033 : checkNode (3033 : NodeIndex) = true := by
  decide +kernel

private theorem node3034 : checkNode (3034 : NodeIndex) = true := by
  decide +kernel

private theorem node3035 : checkNode (3035 : NodeIndex) = true := by
  decide +kernel

private theorem node3036 : checkNode (3036 : NodeIndex) = true := by
  decide +kernel

private theorem node3037 : checkNode (3037 : NodeIndex) = true := by
  decide +kernel

private theorem node3038 : checkNode (3038 : NodeIndex) = true := by
  decide +kernel

private theorem node3039 : checkNode (3039 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock094 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3008 + i.val)) = true := by
  fin_cases i
  · exact node3008
  · exact node3009
  · exact node3010
  · exact node3011
  · exact node3012
  · exact node3013
  · exact node3014
  · exact node3015
  · exact node3016
  · exact node3017
  · exact node3018
  · exact node3019
  · exact node3020
  · exact node3021
  · exact node3022
  · exact node3023
  · exact node3024
  · exact node3025
  · exact node3026
  · exact node3027
  · exact node3028
  · exact node3029
  · exact node3030
  · exact node3031
  · exact node3032
  · exact node3033
  · exact node3034
  · exact node3035
  · exact node3036
  · exact node3037
  · exact node3038
  · exact node3039

end Brent.Paper2.JetCertificate
