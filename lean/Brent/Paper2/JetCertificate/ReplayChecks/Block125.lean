import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4000,4032). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4000 : checkNode (4000 : NodeIndex) = true := by
  decide +kernel

private theorem node4001 : checkNode (4001 : NodeIndex) = true := by
  decide +kernel

private theorem node4002 : checkNode (4002 : NodeIndex) = true := by
  decide +kernel

private theorem node4003 : checkNode (4003 : NodeIndex) = true := by
  decide +kernel

private theorem node4004 : checkNode (4004 : NodeIndex) = true := by
  decide +kernel

private theorem node4005 : checkNode (4005 : NodeIndex) = true := by
  decide +kernel

private theorem node4006 : checkNode (4006 : NodeIndex) = true := by
  decide +kernel

private theorem node4007 : checkNode (4007 : NodeIndex) = true := by
  decide +kernel

private theorem node4008 : checkNode (4008 : NodeIndex) = true := by
  decide +kernel

private theorem node4009 : checkNode (4009 : NodeIndex) = true := by
  decide +kernel

private theorem node4010 : checkNode (4010 : NodeIndex) = true := by
  decide +kernel

private theorem node4011 : checkNode (4011 : NodeIndex) = true := by
  decide +kernel

private theorem node4012 : checkNode (4012 : NodeIndex) = true := by
  decide +kernel

private theorem node4013 : checkNode (4013 : NodeIndex) = true := by
  decide +kernel

private theorem node4014 : checkNode (4014 : NodeIndex) = true := by
  decide +kernel

private theorem node4015 : checkNode (4015 : NodeIndex) = true := by
  decide +kernel

private theorem node4016 : checkNode (4016 : NodeIndex) = true := by
  decide +kernel

private theorem node4017 : checkNode (4017 : NodeIndex) = true := by
  decide +kernel

private theorem node4018 : checkNode (4018 : NodeIndex) = true := by
  decide +kernel

private theorem node4019 : checkNode (4019 : NodeIndex) = true := by
  decide +kernel

private theorem node4020 : checkNode (4020 : NodeIndex) = true := by
  decide +kernel

private theorem node4021 : checkNode (4021 : NodeIndex) = true := by
  decide +kernel

private theorem node4022 : checkNode (4022 : NodeIndex) = true := by
  decide +kernel

private theorem node4023 : checkNode (4023 : NodeIndex) = true := by
  decide +kernel

private theorem node4024 : checkNode (4024 : NodeIndex) = true := by
  decide +kernel

private theorem node4025 : checkNode (4025 : NodeIndex) = true := by
  decide +kernel

private theorem node4026 : checkNode (4026 : NodeIndex) = true := by
  decide +kernel

private theorem node4027 : checkNode (4027 : NodeIndex) = true := by
  decide +kernel

private theorem node4028 : checkNode (4028 : NodeIndex) = true := by
  decide +kernel

private theorem node4029 : checkNode (4029 : NodeIndex) = true := by
  decide +kernel

private theorem node4030 : checkNode (4030 : NodeIndex) = true := by
  decide +kernel

private theorem node4031 : checkNode (4031 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock125 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4000 + i.val)) = true := by
  fin_cases i
  · exact node4000
  · exact node4001
  · exact node4002
  · exact node4003
  · exact node4004
  · exact node4005
  · exact node4006
  · exact node4007
  · exact node4008
  · exact node4009
  · exact node4010
  · exact node4011
  · exact node4012
  · exact node4013
  · exact node4014
  · exact node4015
  · exact node4016
  · exact node4017
  · exact node4018
  · exact node4019
  · exact node4020
  · exact node4021
  · exact node4022
  · exact node4023
  · exact node4024
  · exact node4025
  · exact node4026
  · exact node4027
  · exact node4028
  · exact node4029
  · exact node4030
  · exact node4031

end Brent.Paper2.JetCertificate
