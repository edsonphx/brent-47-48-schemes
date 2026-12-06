import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4064,4096). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4064 : checkNode (4064 : NodeIndex) = true := by
  decide +kernel

private theorem node4065 : checkNode (4065 : NodeIndex) = true := by
  decide +kernel

private theorem node4066 : checkNode (4066 : NodeIndex) = true := by
  decide +kernel

private theorem node4067 : checkNode (4067 : NodeIndex) = true := by
  decide +kernel

private theorem node4068 : checkNode (4068 : NodeIndex) = true := by
  decide +kernel

private theorem node4069 : checkNode (4069 : NodeIndex) = true := by
  decide +kernel

private theorem node4070 : checkNode (4070 : NodeIndex) = true := by
  decide +kernel

private theorem node4071 : checkNode (4071 : NodeIndex) = true := by
  decide +kernel

private theorem node4072 : checkNode (4072 : NodeIndex) = true := by
  decide +kernel

private theorem node4073 : checkNode (4073 : NodeIndex) = true := by
  decide +kernel

private theorem node4074 : checkNode (4074 : NodeIndex) = true := by
  decide +kernel

private theorem node4075 : checkNode (4075 : NodeIndex) = true := by
  decide +kernel

private theorem node4076 : checkNode (4076 : NodeIndex) = true := by
  decide +kernel

private theorem node4077 : checkNode (4077 : NodeIndex) = true := by
  decide +kernel

private theorem node4078 : checkNode (4078 : NodeIndex) = true := by
  decide +kernel

private theorem node4079 : checkNode (4079 : NodeIndex) = true := by
  decide +kernel

private theorem node4080 : checkNode (4080 : NodeIndex) = true := by
  decide +kernel

private theorem node4081 : checkNode (4081 : NodeIndex) = true := by
  decide +kernel

private theorem node4082 : checkNode (4082 : NodeIndex) = true := by
  decide +kernel

private theorem node4083 : checkNode (4083 : NodeIndex) = true := by
  decide +kernel

private theorem node4084 : checkNode (4084 : NodeIndex) = true := by
  decide +kernel

private theorem node4085 : checkNode (4085 : NodeIndex) = true := by
  decide +kernel

private theorem node4086 : checkNode (4086 : NodeIndex) = true := by
  decide +kernel

private theorem node4087 : checkNode (4087 : NodeIndex) = true := by
  decide +kernel

private theorem node4088 : checkNode (4088 : NodeIndex) = true := by
  decide +kernel

private theorem node4089 : checkNode (4089 : NodeIndex) = true := by
  decide +kernel

private theorem node4090 : checkNode (4090 : NodeIndex) = true := by
  decide +kernel

private theorem node4091 : checkNode (4091 : NodeIndex) = true := by
  decide +kernel

private theorem node4092 : checkNode (4092 : NodeIndex) = true := by
  decide +kernel

private theorem node4093 : checkNode (4093 : NodeIndex) = true := by
  decide +kernel

private theorem node4094 : checkNode (4094 : NodeIndex) = true := by
  decide +kernel

private theorem node4095 : checkNode (4095 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock127 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4064 + i.val)) = true := by
  fin_cases i
  · exact node4064
  · exact node4065
  · exact node4066
  · exact node4067
  · exact node4068
  · exact node4069
  · exact node4070
  · exact node4071
  · exact node4072
  · exact node4073
  · exact node4074
  · exact node4075
  · exact node4076
  · exact node4077
  · exact node4078
  · exact node4079
  · exact node4080
  · exact node4081
  · exact node4082
  · exact node4083
  · exact node4084
  · exact node4085
  · exact node4086
  · exact node4087
  · exact node4088
  · exact node4089
  · exact node4090
  · exact node4091
  · exact node4092
  · exact node4093
  · exact node4094
  · exact node4095

end Brent.Paper2.JetCertificate
