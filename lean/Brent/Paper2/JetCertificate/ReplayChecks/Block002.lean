import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [64,96). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0064 : checkNode (64 : NodeIndex) = true := by
  decide +kernel

private theorem node0065 : checkNode (65 : NodeIndex) = true := by
  decide +kernel

private theorem node0066 : checkNode (66 : NodeIndex) = true := by
  decide +kernel

private theorem node0067 : checkNode (67 : NodeIndex) = true := by
  decide +kernel

private theorem node0068 : checkNode (68 : NodeIndex) = true := by
  decide +kernel

private theorem node0069 : checkNode (69 : NodeIndex) = true := by
  decide +kernel

private theorem node0070 : checkNode (70 : NodeIndex) = true := by
  decide +kernel

private theorem node0071 : checkNode (71 : NodeIndex) = true := by
  decide +kernel

private theorem node0072 : checkNode (72 : NodeIndex) = true := by
  decide +kernel

private theorem node0073 : checkNode (73 : NodeIndex) = true := by
  decide +kernel

private theorem node0074 : checkNode (74 : NodeIndex) = true := by
  decide +kernel

private theorem node0075 : checkNode (75 : NodeIndex) = true := by
  decide +kernel

private theorem node0076 : checkNode (76 : NodeIndex) = true := by
  decide +kernel

private theorem node0077 : checkNode (77 : NodeIndex) = true := by
  decide +kernel

private theorem node0078 : checkNode (78 : NodeIndex) = true := by
  decide +kernel

private theorem node0079 : checkNode (79 : NodeIndex) = true := by
  decide +kernel

private theorem node0080 : checkNode (80 : NodeIndex) = true := by
  decide +kernel

private theorem node0081 : checkNode (81 : NodeIndex) = true := by
  decide +kernel

private theorem node0082 : checkNode (82 : NodeIndex) = true := by
  decide +kernel

private theorem node0083 : checkNode (83 : NodeIndex) = true := by
  decide +kernel

private theorem node0084 : checkNode (84 : NodeIndex) = true := by
  decide +kernel

private theorem node0085 : checkNode (85 : NodeIndex) = true := by
  decide +kernel

private theorem node0086 : checkNode (86 : NodeIndex) = true := by
  decide +kernel

private theorem node0087 : checkNode (87 : NodeIndex) = true := by
  decide +kernel

private theorem node0088 : checkNode (88 : NodeIndex) = true := by
  decide +kernel

private theorem node0089 : checkNode (89 : NodeIndex) = true := by
  decide +kernel

private theorem node0090 : checkNode (90 : NodeIndex) = true := by
  decide +kernel

private theorem node0091 : checkNode (91 : NodeIndex) = true := by
  decide +kernel

private theorem node0092 : checkNode (92 : NodeIndex) = true := by
  decide +kernel

private theorem node0093 : checkNode (93 : NodeIndex) = true := by
  decide +kernel

private theorem node0094 : checkNode (94 : NodeIndex) = true := by
  decide +kernel

private theorem node0095 : checkNode (95 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock002 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (64 + i.val)) = true := by
  fin_cases i
  · exact node0064
  · exact node0065
  · exact node0066
  · exact node0067
  · exact node0068
  · exact node0069
  · exact node0070
  · exact node0071
  · exact node0072
  · exact node0073
  · exact node0074
  · exact node0075
  · exact node0076
  · exact node0077
  · exact node0078
  · exact node0079
  · exact node0080
  · exact node0081
  · exact node0082
  · exact node0083
  · exact node0084
  · exact node0085
  · exact node0086
  · exact node0087
  · exact node0088
  · exact node0089
  · exact node0090
  · exact node0091
  · exact node0092
  · exact node0093
  · exact node0094
  · exact node0095

end Brent.Paper2.JetCertificate
